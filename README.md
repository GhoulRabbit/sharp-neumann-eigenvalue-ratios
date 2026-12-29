# Sharp Neumann eigenvalue ratios in every dimension

Zirun Nie · Qiuzhen College, Tsinghua University · Version 3.0, 27 December 2026

[Read the PDF](paper.pdf) · [TeX source](paper.tex) · [Lean statements](lean/README.md) · [Theorem signature and axiom report (Lean 4.19.0)](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/blob/b1477a088227ad802d1f5543287a1d7a6bffa74f/lean/Audit.log) · [Original checksums](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/blob/b1477a088227ad802d1f5543287a1d7a6bffa74f/SHA256SUMS)

Henrot’s conjecture holds in every dimension. Lean verifies the sharp variational inequality on all bounded convex domains for every positive index.

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/b1477a088227ad802d1f5543287a1d7a6bffa74f). The manuscript remains at version 3.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## The sharp constant

[AIM Conjecture 3.2](https://web.archive.org/web/20250213013407/https://aimpl.org/shapesurface/3/) asks for a bound valid at all indices. [Tang and Zhang](https://arxiv.org/abs/2607.05388) obtained the cases k = 2 and 3. Here the bound holds for every k ≥ 1 with the same optimal constant attained on an interval. The trial functions depend on the fraction of the total Dirichlet energy below a given level. This choice makes the energy of their derivatives a one-dimensional integral with uniform weight.

## Formal proof in version 3

[Henrot.checked](lean/Audit.lean) includes positivity of μ₁, the zero mode, the ordering and existence of the variational levels, μₖ ≤ k² μ₁ and the corresponding ratio bound. The proof works directly with H¹ functions and spaces of dimension k+1 modulo equality almost everywhere. The [audit (Lean 4.19.0)](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/blob/b1477a088227ad802d1f5543287a1d7a6bffa74f/lean/Audit.log) gives the theorem and axioms. Across 63 modules, 337 distinct declarations have axiom reports. The [instructions](lean/README.md) describe the dependencies and how to build the proof from source. Section 9 of the paper explains the argument. The identification with the spectrum of the self-adjoint operator is external to the formalization.

[First edition](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v1.0) · [Second edition](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v2.0) · [Verification notes](VERIFICATION.md) · [Exact calculations](checks.py) · [Output](results.txt) · [Numerical checks](numerics.txt)

Compile paper.tex with XeLaTeX until references stabilize, using Times New Roman and TeX Gyre Termes Math. The Acknowledgment describes my research choices and the contributions of Astra, an AI assistant from OpenAI.

## Problem and version links

[Henrot, AIM Conjecture 3.2](https://web.archive.org/web/20250213013407/https://aimpl.org/shapesurface/3/) · [Paper page](https://ghoulrabbit.github.io/sharp-neumann-eigenvalue-ratios/) · [Version 3.0](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v3.0) · [Citation](CITATION.cff)

Is the k-th positive Neumann eigenvalue of a bounded convex domain at most k² times the first positive eigenvalue? Yes. Equality for k ≥ 2 characterizes intervals and products (0,L) × Σ with first positive transverse eigenvalue at least k²π²/L². The comparison extends to compact RCD(0,∞) spaces. The stability estimate is uniform in dimension and index. Along an unbounded subsequence of asymptotically sharp ratios the space must itself be a uniform interval. The proof of the Euclidean upper bound uses the H¹ min–max definition in Lean. Equality, the RCD extension and stability have analytic proofs in the paper.

任意维数的有界凸域上，第 k 个正 Neumann 特征值是否至多为第一个的 k² 倍？答案为是。Lean 从 H¹ 极小极大定义证明 μₖ≤k²μ₁、μ₁＞0 和相应比值界，适用于每个正整数 k。取等分类、紧 RCD(0,∞) 空间的推广、稳定性与刚性由正文给出纸笔证明。

Zirun Nie. Sharp Neumann eigenvalue ratios in every dimension. Preprint, version 3.0, 27 December 2026. https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v3.0
