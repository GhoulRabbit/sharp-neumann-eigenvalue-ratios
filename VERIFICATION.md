# Verification record

**Sharp Neumann eigenvalue ratios in every dimension**, version 1.0, 27 December 2026

## Claims and literature

* [AIM, Conjecture 3.2](https://aimpl.org/shapesurface/3/) and its [13 February 2025 archive](https://web.archive.org/web/20250213013407/https://aimpl.org/shapesurface/3/) attribute to A. Henrot both the factor four for the first two positive Neumann eigenvalues of convex domains and the full factor \(k^2\) for the ratio of the \(k\)-th positive eigenvalue to the first.
* [Tang and Zhang, Theorems 1.2 and 1.3 and Remark 1.4](https://arxiv.org/pdf/2607.05388#page=2) settle \(k=2,3\). Their polynomial trial spaces are replaced here by functions of the fraction of energy below a level. Theorem 1.1 proves the inequality for every index and gives the complete equality classification for bounded Euclidean convex domains.
* [Liu](https://arxiv.org/abs/1405.2213v3) obtained the dimension-independent bound \(641 k^2\) on closed weighted manifolds of nonnegative Bakry–Émery Ricci curvature, with an extension to compact finite-dimensional Alexandrov spaces of nonnegative curvature. Theorems 1.2 and 6.1 give coefficient one on smooth weighted manifolds with empty or convex boundary and on all nontrivial compact RCD spaces with lower bound zero. The rigidity assertion in Theorem 1.1 is specific to convex Euclidean domains.
* [De Ponti, Mondino and Semola, Proposition 2.4](https://arxiv.org/pdf/2008.12358#page=8) supplies the heat semigroup bound in the compact setting. [Savaré, Corollary 3.5](https://arxiv.org/pdf/1304.0643#page=15) supplies the gradient estimate with exponent \(1/2\). The proof in Section 6 uses both inputs in its weak gradient argument.
* Public literature and GitHub searches on 27 December 2026 (Beijing time) covered the original problem attribution and number, the Tang–Zhang preprint, higher ratios on convex domains, and dimension-independent bounds under nonnegative curvature. Repository searches covered names, descriptions and README terms. The searches did not locate an equivalent proof of the all-index inequality. The scope is limited by index and repository coverage.

## Mathematical checks

1. The characteristic system is solved backwards from the level under consideration. The two off-diagonal entries of the linearized system are strictly positive. The initial height derivative is positive and the initial angle derivative is nonnegative. As initial height tends to zero the initial angle must tend to \(-\pi/2\). The explicit terminal formula proves that the trajectories cover all positive heights on every slice.
2. In the field computation \(z=|\nabla v|\) and \(H=\nabla^2v(e,e)\). Differentiation uses \(z\phi_v+(v-2zt)\phi_z=1\) with \(t=\tan\phi\). The coefficient of the final square is \(-zA\phi_z\le0\). The other two squares control \((H+v)^2/2\). The boundary sign follows from \(\partial_\nu z=-\mathrm{II}(\nabla v,\nabla v)/z\).
3. Both initial angles use the same small-height modifier applied to \(B\). This cancels the two normal derivative terms separately at each height and preserves a nonnegative remaining flux. The remaining multiplier increases from zero to one. The cutoff in the interior gradient is removed first, keeping the initial data fixed.
4. Hölder on each level gives \(p^3\le r q^2\), leading to \(D=p^3/r\le\Phi^2\). Under the energy coordinate \(y\), the trial space has \(k\) independent derivatives. Including constants gives dimension \(k+1\) with the zero eigenvalue counted at index zero. Only the highest sine mode can saturate the top comparison eigenvalue. For \(k\ge2\) that quotient by the first sine is nonconstant on every open interval.
5. The positive remainder is retained in a fixed interior box before passing to the convex-domain limit. Uniform interior \(C^2\) convergence, positivity of the local level density, and the compact angular range give a strict spectral loss if the limiting Hessian fails the rank-one identity. The weak Neumann equation then forces both endpoints of every longitudinal fiber into the discrete set of extrema of the sinusoid. A transverse eigenvalue exactly at the upper threshold preserves equality.
6. On a metric measure space the Sobolev inequality for \(z\) follows directly from the heat gradient estimate. The signs are fixed by testing it with \(-\eta\chi G\ge0\). The pushforward of \(z^2m\) has a density even when the pushforward of \(m\) has a singular part. At a prescribed level the two-sided traces use one-sided Lebesgue differentiation of fixed pushforward measures. Taking rational initial parameters and countably many cutoffs gives a common full-measure set. The distributional adjoint on the entire real line includes jumps at endpoints.

## Reproduction

Run `python checks.py` with assertions enabled. The script uses a sparse polynomial ring over the rational numbers and formal differentiation. It checks eleven identities, including the field divergence after substitution of the characteristic equation, the coefficient cancellation, the interval tangent relation and the characteristic solution. The output is in `results.txt`. These identities are exact. The analytic comparison, integration, regularity, compactness and limiting arguments are proved in the manuscript.

Run `python checks.py --numerics` for optional numerical tests. The output in `numerics.txt` used Python 3.12.14 and mpmath 1.4.1 at 45 decimal digits. The round sphere test uses radius \(\sqrt2\) and the height \(u=\sqrt3\cos\alpha\), with normalized area. The interval test takes \(a^2+b^2=1\), length \(\pi/a\) and measure \(e^{2bs}\,\mathrm ds\). Its first positive mode is
\[
 -\sqrt{2a^3/\pi}\, e^{-bs}
           \big(\cos(as)+(b/a)\sin(as)\big).
\]
Here the first positive eigenvalue is one, the level ratio \(q/\Phi\) is exactly \(a\), and the higher positive eigenvalues are \(b^2+j^2a^2\). The mixed-mode quadrature tests the interval quadratic form through degree ten.

Compile `paper.tex` twice with XeLaTeX, Times New Roman and TeX Gyre Termes Math. The reference build produced 14 A4 pages, with no unresolved labels. No proof assistant was used.
