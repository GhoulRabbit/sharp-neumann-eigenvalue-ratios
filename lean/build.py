"""Offline single-worker build of the requested Lean entry and its transitive imports.
Rebuilds or checks hashes of source, olean, and direct Lean output. No downloads.
"""
from pathlib import Path
import json, re, argparse, datetime, os, subprocess
from verify import root, run, digest, math, lean
def modules(entry):
    order=[]; deps={}
    def visit(m):
        assert re.fullmatch('[A-Za-z][A-Za-z0-9_]*',m)
        if m in order:return
        assert m not in deps, f'cycle at {m}'
        source=(root/(m+'.lean')).read_text(encoding='utf8')
        imports=re.findall(r'^import\s+([\w.]+)',source,re.M)
        deps[m]=[i for i in imports if not i.startswith("Mathlib.")]
        for dep in deps[m]:visit(dep)
        order.append(m)
    visit(entry)
    return order,deps
def upstream():
    for nm,base in [('ExtraLine','Basic'),('ExtraIntegration','IntegrationByParts')]:
        src=math/'Mathlib/Analysis/Calculus/LineDeriv'/(base+'.lean')
        body=src.read_text(encoding='utf8')
        if base!='Basic':
            assert body.count('import Mathlib.Analysis.Calculus.LineDeriv.Basic\n')==1
            body=body.replace('import Mathlib.Analysis.Calculus.LineDeriv.Basic\n','import ExtraLine\n')
        assert (root/(nm+'.lean')).read_text(encoding='utf8')==body
    for nm,src in [["ExtraPeak","MeasureTheory.Integral.PeakFunction"],["ExtraInversion","Analysis.Fourier.Inversion"],["ExtraDeriv","Analysis.Fourier.FourierTransformDeriv"]]:
        body=(math/'Mathlib'/(src.replace('.','/')+'.lean')).read_text(encoding='utf8')
        if nm=='ExtraInversion':
            body=body.replace('import Mathlib.MeasureTheory.Integral.PeakFunction\n','import ExtraPeak\n')
        if nm=='ExtraDeriv':
            body=body.replace('import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts\n','import ExtraIntegration\n')
            lines=body.splitlines(keepends=True)
            body=''.join(lines[:334]+lines[421:511]+lines[523:524]+lines[663:671]+lines[698:704]+lines[828:829])
        assert (root/(nm+'.lean')).read_text(encoding='utf8')==body
def inspect(m,deps):
    record=json.loads((root/(m+'.json')).read_text(encoding='utf8'))
    assert record["cmd"]==['-j','1','-DwarningAsError=true','-o',m+'.olean',m+'.lean']
    for field,suffix in [('source','.lean'),('object','.olean'),('log','.log')]:
        assert record[field]==digest(root/(m+suffix)), (m,field)
    for dep in deps[m]:
        assert (root/(dep+'.olean')).stat().st_mtime_ns<=(root/(m+'.olean')).stat().st_mtime_ns,(m,dep)
    return record
def main():
    p=argparse.ArgumentParser()
    p.add_argument("entry",nargs="?",default="Audit")
    p.add_argument("--verify-existing",action="store_true")
    args=p.parse_args()
    order,deps=modules(args.entry)
    upstream()
    info=[]
    if not args.verify_existing:
        for m in order:run(m)
    for m in order:info.append(inspect(m,deps))
    flags=subprocess.CREATE_NO_WINDOW if os.name=="nt" else 0
    version=subprocess.check_output([str(lean),"--version"],cwd=root,creationflags=flags).decode().strip()
    print(version)
    assert '4.19.0' in version
    print(args.entry,len(info),'modules',sum(1 for m in order for line in (root/(m+'.lean')).read_text(encoding='utf8').splitlines() if line.startswith('#print axioms ')),'axiom checks')
    summary=dict(entry=args.entry,version=version,dependencies=deps,verified=datetime.datetime.now().astimezone().isoformat(),records=info)
    (root/('manifest-'+args.entry+'.json')).write_text(json.dumps(summary,indent=2),encoding='utf8')
if __name__=='__main__':main()

