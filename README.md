# Sharp Neumann eigenvalue ratios in every dimension

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0, 27 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Checksums](SHA256SUMS)

We prove Henrot’s conjecture in every dimension, characterize equality and extend the sharp ratio to compact RCD(0,∞) spaces. Near equality has dimension-independent stability uniform in the index.

[Verification](VERIFICATION.md) includes sixteen groups of algebraic checks and separate numerical tests. The last two sections give uniform stability, high-index concentration and interval rigidity. The spectral and geometric arguments are proved in the paper.

## Verification

Compile paper.tex with XeLaTeX until the references stabilize. The fonts are Times New Roman and TeX Gyre Termes Math. The paper gives mathematical proofs. This version does not include a Lean formalization.

The [verification notes](VERIFICATION.md) give instructions for the [exact calculations](checks.py), [outputs](results.txt) and [numerical examples](numerics.txt).

## Problem and version links

[Henrot, AIM Conjecture 3.2](https://web.archive.org/web/20250213013407/https://aimpl.org/shapesurface/3/) · [Paper page](https://ghoulrabbit.github.io/sharp-neumann-eigenvalue-ratios/) · [Version 2.0](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v2.0) · [First edition](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v1.0) · [Citation](CITATION.cff)

Is the k-th positive Neumann eigenvalue of a bounded convex domain at most k² times the first positive eigenvalue? For k ≥ 2 equality on a bounded convex domain characterizes intervals and products (0,L) × Σ with first positive transverse eigenvalue at least k²π²/L². Tang and Zhang proved the inequalities at indices two and three. On compact RCD(0,∞) spaces the coefficient in Liu’s setting improves from 641 to one. A relative deficit δ controls a normalized first eigenfunction and its gradient length with L² error O(δ^{1/10}) in a common interval coordinate. The constant is independent of k and of dimension. If μₖ/(k²μ₁) tends to one along an unbounded sequence, the space is a uniform interval.

任意维有界凸域满足 μₖ≤k²μ₁，k≥2 的等号恰在区间或横向首正特征值至少为 k²π²/L² 的直积 (0,L)×Σ 取得。紧 RCD(0,∞) 空间也满足这个最优上界。任一 k≥2 取等时，前 k 个特征值依次是从 0 到 k−1 各整数平方乘以 μ₁，且都是单重的。接近等号时的估计与维数和指标无关。若沿无界子列 μₖ/(k²μ₁) 趋于 1，整个空间必为均匀区间。

Zirun Nie. Sharp Neumann eigenvalue ratios in every dimension. Preprint, version 2.0, 27 December 2026. https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v2.0
