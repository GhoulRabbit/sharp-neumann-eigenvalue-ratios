# Sharp Neumann eigenvalue ratios in every dimension

Zirun Nie · Qiuzhen College, Tsinghua University · Version 1.0, 27 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Checksums](SHA256SUMS)

We prove Henrot’s conjecture for all indices and all dimensions, including the equality cases on convex domains. The bound extends to compact RCD(0,∞) spaces.

[Verification](VERIFICATION.md) includes eleven symbolic identities and additional numerical checks. The spectral and geometric arguments are proved in the paper.

## Verification

Compile paper.tex with XeLaTeX until the references stabilize. The fonts are Times New Roman and TeX Gyre Termes Math. The paper gives mathematical proofs. This version does not include a Lean formalization.

The [verification notes](VERIFICATION.md) give instructions for the [exact calculations](checks.py), [outputs](results.txt) and [numerical examples](numerics.txt).

## Problem and version links

[Henrot, AIM Conjecture 3.2](https://web.archive.org/web/20250213013407/https://aimpl.org/shapesurface/3/) · [Paper page](https://ghoulrabbit.github.io/sharp-neumann-eigenvalue-ratios/) · [Version 1.0](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v1.0) · [Citation](CITATION.cff)

Is the k-th positive Neumann eigenvalue of a bounded convex domain at most k² times the first positive eigenvalue? For k ≥ 2 equality holds exactly for intervals and products (0,L) × Σ with first positive transverse eigenvalue at least k²π²/L². Tang and Zhang proved the inequalities for k = 2,3. The same factor k² holds on compact RCD(0,∞) spaces, including the settings of Liu’s 641k² bound. The proof compares the squared gradient integral at a level with the interval profile at the same cumulative energy.

任意维有界凸域上按重数排列的正诺伊曼特征值满足 μₖ≤k²μ₁。k≥2 时，等号恰在区间和横向首正特征值至少为 k²π²/L² 的直积 (0,L)×Σ 上成立。上界还推广到紧 RCD(0,∞) 空间，在 Liu 的比较范围内把系数 641 降到最优的 1。

Zirun Nie. Sharp Neumann eigenvalue ratios in every dimension. Preprint, version 1.0, 27 December 2026. https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v1.0
