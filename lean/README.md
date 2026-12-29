# Sharp Neumann eigenvalue ratios in every dimension

Lean 4.37.1 verifies the Euclidean upper bound of Theorem 1.1 in [version 3.0](../paper.pdf), also stated in the [second edition](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/v2.0). The theorem applies in every positive dimension, for every nonempty bounded open convex set Ω in ℝⁿ and every positive integer k. The values are the Neumann variational eigenvalues, with multiplicities and the zero mode at index zero.

## Verified result

[Euclidean.lean](Euclidean.lean) proves Henrot.henrot with exactly those hypotheses. [Complete.lean](Complete.lean) also verifies the ratio form and the nondegeneracy of the variational definition.

    neumann Ω k ≤ (k : ℝ)^2 * neumann Ω 1
    neumann Ω k / neumann Ω 1 ≤ (k : ℝ)^2

The final declaration Henrot.checked in [Audit.lean](Audit.lean) displays all hypotheses, verifies both estimates, proves finrank ℝ (Parameters k) = k+1, proves that the set defining the infimum is nonempty, and checks

    neumann Ω 0 = 0
    0 < neumann Ω 1
    Monotone (neumann Ω).

Henrot.separates also verifies injectivity after passage to almost-everywhere classes. [Audit.log (Lean 4.19.0)](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/blob/b1477a088227ad802d1f5543287a1d7a6bffa74f/lean/Audit.log) shows the definitions, the inferred theorem signature and the axiom report. No boundary regularity, spectral comparison, smooth minimizer or eigenfunction is among the hypotheses.

The proof takes the Courant–Fischer formula on H¹ as the definition. Identifying those values with a separately constructed self-adjoint Laplacian spectrum is outside this development. The equality classification in Theorem 1.1, the weighted manifold and RCD results, pointwise surface-integral comparison, stability and rigidity in the article are also outside its scope.

## Proof structure

For a nonempty bounded strict sublevel U = {F < 1} of a smooth convex function F, Henrot.first_mode produces a globally smooth first eigenfunction. Henrot.henrot_eigen in [Henrot.lean](Henrot.lean) works for any smooth normalized weak eigenfunction of positive eigenvalue c on U and bounds neumann U k by k² c. Henrot.trial_from_eigen constructs the trial spaces with representatives of class C¹. An exhaustion then passes to the original convex domain. The proof replaces comparison at every individual level by an almost-everywhere estimate from thin volume slabs.

## Definitions and proof map

The base space is Fin n → ℝ with product Lebesgue measure. All Euclidean quadratic forms use explicit sums of coordinate squares. Its product topology is sufficient for differentiation and compactness. In [ModesAndTrials.lean](ModesAndTrials.lean), IsH1 uses L² functions and L² coordinate derivatives satisfying distributional integration by parts against compactly supported smooth tests. The space Parameters k is ℝ × (Fin k → ℝ). A linear map from this space into H¹ representatives is required to have positive squared mass at every nonzero parameter. This enforces dimension k+1 modulo almost-everywhere equality. The infimum of admissible nonnegative quadratic-form bounds defines neumann Ω k, with the constant mode at index zero.

1. [ModesAndTrials.lean](ModesAndTrials.lean) contains the change of coordinate, the endpoint estimates, the weak integrated adjoint argument and the k trigonometric modes. Profile.compare is the one-dimensional comparison.
2. [CharacteristicField.lean](CharacteristicField.lean) constructs the characteristic flow, proves coverage and ordering up to the cut, builds local inverses and differentiates the field. The Bochner calculation in Euclidean coordinates and Jet.estimate give the nonnegative remainder. All normalized derivatives are h times the corresponding ordinary derivatives, where h = 1 / √c.
3. [ConvexApproximation.lean](ConvexApproximation.lean) includes the matched traces, cutoff field, radial budget and the convex geometry at the exterior wall. For nonsmooth domains the proof constructs smooth inner sublevels from finitely many support functionals. Restriction of two-dimensional trial spaces controls the first variational value via Gram determinants. Homothetic rescaling and a quantitative estimate on the lost shell transfer the upper bound back to Ω.
4. [BoundaryAndSlabs.lean](BoundaryAndSlabs.lean) recovers the wall trace by testing a smooth peak at a boundary point. Compactly supported gates and ordinary integration by parts prove the required integrated divergence sign. A common smooth field connects both sides in a shrinking strip. The two trace derivatives cancel and the jump is cubic in z = h |∇u| up to a controlled height error. One-sided approximate identities at Lebesgue points give the supporting inequality

       3 t p − t³ r ≤ 2 Φ(y)    for t ≥ 0.

   Taking t = Φ(y)/p gives p³ ≤ r Φ(y)². Here p is the density of the image of z² dx, r is the density of the image of volume away from zero and y is the cumulative energy.
5. [Henrot.lean](Henrot.lean) proves that every partial derivative of a smooth scalar function vanishes almost everywhere on the preimage of any null set on the line. Applying this twice and using the interior equation proves absolute continuity away from zero. A possible atom at zero strengthens the trial mass inequality. BulkLaw.fibers proves the coefficient inequality and BulkLaw.trial supplies the comparison spaces. The last step exhausts the original convex set.
6. [FirstMinimum.lean](FirstMinimum.lean) proves the Euler equation by quadratic variation, using centering to include arbitrary H¹ test functions. A vanishing energy would force a constant function on U. Every two-dimensional trial family has a nonzero centered member. These facts identify the minimizing energy with neumann U 1.

7. [SobolevSpace.lean](SobolevSpace.lean) realizes the centered H¹ graph as a closed subspace of a finite Hilbert sum of L² spaces. The map S takes each pair to its scalar component. Graph.shift_test identifies the equation defining A = S* S with the weak shifted Neumann equation. A backward orbit of pairs (uⱼ, gⱼ) satisfies ∫(uⱼ v + gⱼ · h) = ∫uⱼ₊₁ v for every centered H¹ pair (v, h).
8. [NormLift.lean](NormLift.lean) proves that a sequence of unit vectors x approaching the norm of S satisfies A x − ‖S‖² x → 0. Compactness of S Aᵐ for any fixed m therefore gives an extremizer.
9. [Orbit.lean](Orbit.lean) deduces this compactness from a countable compact cover of the scalar values of backward orbits. It constructs dense initial data in the range of A by summable corrections to approximate preimages. Baire category on the closed space of backward orbits gives a common compact bound after a finite shift.
10. [SmoothVectors.lean](SmoothVectors.lean) uses bounds for each individual smooth extension to obtain the countable compact cover via Arzelà–Ascoli. The extremizer generates a backward orbit by scalar multiplication. Applying qualitative regularity once more and normalizing yields the centered Rayleigh minimizer.

11. [LocalRegularity.lean](LocalRegularity.lean) establishes uniqueness of weak gradients from compact tests, using the complements of closed balls and differentiation of integrals. A finite sequence of cutoff replacements glues local scalar representatives up to the wall.
12. [ShiftTest.lean](ShiftTest.lean) removes centering from the test in the shifted equation and transfers both derivatives to a compact cutoff. [Tone.lean](Tone.lean) and [ToneBounds.lean](ToneBounds.lean) test against a localized plane wave. The factor 1 + |w|² on the left absorbs the single power of frequency in the cutoff terms. All iterates are available, so induction gives decay of every order.
13. [Spectrum.lean](Spectrum.lean), [Inverse.lean](Inverse.lean) and [Interior.lean](Interior.lean) convert the real estimates into absolute moments of the Fourier transform. Fourier inversion is used pointwise on a smooth test, then in duality to recover the localized solution almost everywhere. [Edge.lean](Edge.lean) combines the interior conclusion with the boundary theorem proved in the later modules.

14. [Mirror.lean](Mirror.lean) and [EvenTest.lean](EvenTest.lean) build a measure-preserving reflection and show that each symmetrized test has normal derivative vanishing at least linearly at the wall. [FlatGreen.lean](FlatGreen.lean) transfers the weak derivative to that test by cutting off a shrinking strip. [Reflection.lean](Reflection.lean) proves the interior scalar equations for the even extension. [FlatBoundary.lean](FlatBoundary.lean) derives the boundary regularity at coordinate flat patches, including all one-dimensional boundary points.

15. From [RegularInterface.lean](RegularInterface.lean) to [Motion.lean](Motion.lean) the proof sets up smooth dependence in L². Testing against compact interior truncations gives a norming family. Smooth coefficient functions on compact sets act by smoothly varying multiplication operators.
16. [Deform.lean](Deform.lean) and [Change.lean](Change.lean) give the change of variables for a family of maps preserving the domain. [ProjectionSolve.lean](ProjectionSolve.lean) through [StrongFlow.lean](StrongFlow.lean) transform the jet of the function and its weak gradient together. One projection encodes membership in the Sobolev graph, the complementary projection encodes the equation. Their combined operator is the identity at parameter zero and remains invertible nearby. The shifted equation yields differentiability of every order in the parameters by induction along the backward orbit.
17. [LocalMotion.lean](LocalMotion.lean) through [AllDerivatives.lean](AllDerivatives.lean) use translations in all but one coordinate in a boundary chart. If p is the remaining coordinate, the recovered Hessian rows have entries Xᵢⱼ + cᵢ Xₚⱼ for i ≠ p. Symmetry and the trace determine Xₚₚ with denominator 1 + ∑ cᵢ². Iteration gives square integrability of every interior derivative up to the boundary.
18. [HenrotCoordinates.lean](HenrotCoordinates.lean) constructs the local motions by replacing one transverse coordinate with F and translating the others with a cutoff. [SmallMoves.lean](SmallMoves.lean), [MotionInverse.lean](MotionInverse.lean) and [MakeFlow.lean](MakeFlow.lean) give globally invertible smooth maps with smooth parameter-dependent inverses. [HenrotExtension.lean](HenrotExtension.lean) proves extension from all orders of square integrability by estimates on interior rays and a telescoping series of inward Taylor approximations. [Euclidean.lean](Euclidean.lean) combines these results for arbitrary positive dimension.
19. [Nondegenerate.lean](Nondegenerate.lean) and [Complete.lean](Complete.lean) transfer a trial family between two deep inner domains by controlling the mass lost under two contractions at a common scale. A vanishing first variational value on Ω would force an arbitrarily small first value on one fixed smooth inner domain. The same transfer supplies a trial family on Ω for every k. [Audit.lean](Audit.lean) checks the indexing directly.

## Sources adapted from mathlib

Five local modules adapt mathlib 4.19.0 under the [Apache License 2.0](LICENSE). The original copyright notices and authors are retained. [ExtraLine](ExtraLine.lean) and [ExtraIntegration](ExtraIntegration.lean) come from `Analysis.Calculus.LineDeriv.Basic` and `Analysis.Calculus.LineDeriv.IntegrationByParts`. [ExtraPeak](ExtraPeak.lean) comes from `MeasureTheory.Integral.PeakFunction`, [ExtraInversion](ExtraInversion.lean) from `Analysis.Fourier.Inversion`, and [ExtraDeriv](ExtraDeriv.lean) contains excerpts from `Analysis.Fourier.FourierTransformDeriv`. The [original extraction recipe](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/blob/b1477a088227ad802d1f5543287a1d7a6bffa74f/lean/build.py) applies to the earlier snapshot. The current files adapt imports and proofs for Lean 4.37.1.

In `Henrot.IsH1` the function and each weak derivative lie in `MemLp` at exponent 2 for the restricted volume measure. Both library versions require almost everywhere strong measurability and integrability of the square. The test functions, the dimension of the trial space and the indexing from zero are unchanged.

## Lean 4.37.1

63 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

All 337 axiom sets agree with the Lean 4.19.0 record.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/sharp-neumann-eigenvalue-ratios/tree/b1477a088227ad802d1f5543287a1d7a6bffa74f).
