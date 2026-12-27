"""Single-worker, offline Lean 4.19 build for the Henrot estimates."""
from pathlib import Path
import json,sys,os,re,subprocess,time,hashlib,datetime
if not __debug__:
    raise SystemExit("Run verification with Python assertions enabled.")
root=Path(__file__).resolve().parent
if not (os.environ.get("LEAN151_LEAN") and os.environ.get("LEAN151_MATHLIB")):
    raise SystemExit("Set LEAN151_LEAN and LEAN151_MATHLIB to your installed Lean executable and mathlib source root.")
lean=Path(os.environ["LEAN151_LEAN"]).expanduser().absolute()
math=Path(os.environ["LEAN151_MATHLIB"]).expanduser().absolute()
assert lean.is_file() and (math/"Mathlib").is_dir()
deps=[m/'.lake/build/lib/lean' for m in [math,*sorted((math/'.lake/packages').iterdir())]]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[root,*deps])),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS='1')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(name):
 assert name.isidentifier(),name
 start=time.monotonic()
 src=root/(name+'.lean');obj=src.with_suffix('.olean')
 log=src.with_suffix('.log');txt=src.read_text('utf8')
 assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|set_option\s+debug\.skipKernelTC)\b',txt)
 args=['-j','1','-DwarningAsError=true','-o',obj.name,src.name]
 flags=subprocess.CREATE_NO_WINDOW|subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=="nt" else 0
 p=subprocess.run([str(lean),*args],capture_output=True,cwd=root,env=env,creationflags=flags)
 s=(p.stdout+p.stderr).decode('utf8','replace').replace('\r','')
 log.write_text(s,'utf8',newline='\n')
 print(name, p.returncode,round(time.monotonic()-start,2),flush=True)
 if p.returncode or 'error:' in s or 'warning:' in s:
  print(s[:6000],flush=True); sys.exit(1)
 for a in re.findall(r'^#print axioms (\S+)',txt,re.M):
  m=re.search(re.escape("'"+a+"' depends on axioms: ")+r'\[([^]]*)\]',s)
  if not m or not set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'}:
   print(s[:1400]);raise AssertionError(a)
 src.with_suffix('.json').write_text(json.dumps(dict(module=name,cmd=args,seconds=round(time.monotonic()-start,3),timestamp=datetime.datetime.now().astimezone().isoformat(),source=digest(src),object=digest(obj),log=digest(log)),indent=2),'utf8')
if __name__=='__main__':
 sys.stdout.reconfigure(encoding='utf8')
 for n in sys.argv[1:]:run(n)

