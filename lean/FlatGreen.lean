import EvenTest

/-! A wall test for a weak derivative. The product of the normal
component with the test must vanish linearly. No trace is assumed. -/
noncomputable section
namespace Henrot.Patch
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {Ω W : Set (Point n)} {x : Point n} {φ : Point n → ℝ} (P : Patch Ω x)

theorem cut_test (ho : IsDomain Ω) (h : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball x P.r)
    (m : ℕ) : test Ω (fun y => gateFun m (P.s y) * φ y) := by
  let ψ := fun y => gateFun m (P.s y) * φ y
  obtain ⟨δ,hδ,he⟩ := smoothGate.small m
  have hu : tsupport ψ ⊆ tsupport φ ∩ {y | δ ≤ P.s y} := by
    refine closure_minimal ?_ ((isClosed_tsupport φ).inter
      (isClosed_le continuous_const P.s_smooth.continuous))
    intro y hy
    exact ⟨subset_tsupport _ (show φ y ≠ 0 from fun h₀ => hy (by simp [ψ,h₀])),
      le_of_not_gt fun h₀ => hy (by
        change smoothGate.χ m (P.s y) * φ y = 0
        rw [he _ h₀.le,zero_mul])⟩
  have hv : tsupport ψ ⊆ Ω := fun y hy => P.inside y (hs (hu hy).1) (hδ.trans_le (hu hy).2)
  exact ⟨((gate_infty m).comp P.s_smooth).mul h,
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,ho.2.2.1.subset hv⟩,hv⟩

theorem D_cut (k : Fin n) (m : ℕ) (y : Point n) :
    D 1 k (fun t => gateFun m (P.s t)) y =
      deriv (gateFun m) (P.s y) * D 1 k P.s y := by
  have hd := ((gate_smooth m).differentiable one_ne_zero (P.s y)).hasDerivAt.comp_hasFDerivAt y
    (P.s_smooth.differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ (gateFun m ∘ P.s) y _ = _
  rw [hd.fderiv]
  rfl

theorem transfer (ho : IsDomain Ω) {f : Point n → ℝ} {g : Point n → Point n}
    (hf : IsH1 Ω f g) (k : Fin n) (h : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball x P.r)
    (hl : ∃ C : ℝ, ∀ y, |D 1 k P.s y * φ y| ≤ C * |P.s y|) :
    (∫ y in Ω, f y * D 1 k φ y) = -(∫ y in Ω, g y k * φ y) := by
  obtain ⟨C,hC⟩ := hl
  have hp : ∀ᵐ y ∂volume.restrict Ω, 0 < P.s y :=
    (ae_restrict_mem ho.2.1.measurableSet).mono P.side
  have hm := P.s_smooth.continuous.measurable
  have hi : Integrable (fun y => f y * D 1 k φ y) (volume.restrict Ω) :=
    hf.1.integrable_mul (cont_memL2 ho.2.2.1 (D_infty 1 k h).continuous)
  have hj : Integrable (fun y => g y k * φ y) (volume.restrict Ω) :=
    (hf.2.1 k).integrable_mul (cont_memL2 ho.2.2.1 h.continuous)
  let a := fun (m : ℕ) (y : Point n) => deriv (gateFun m) (P.s y) * (D 1 k P.s y * φ y)
  have hc (m : ℕ) : Continuous (a m) :=
    (((gate_smooth m).continuous_deriv le_rfl).comp P.s_smooth.continuous).mul
      ((D_infty 1 k P.s_smooth).continuous.mul h.continuous)
  have hb (m : ℕ) (y : Point n) : |a m y| ≤ |C| * smoothGate.C := by
    unfold a
    rw [abs_mul]
    have h₁ := (hC y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
    apply (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans
    have h₂ : |P.s y * deriv (gateFun m) (P.s y)| ≤ smoothGate.C := smoothGate.slope m _
    rw [abs_mul] at h₂
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg C))
    exact le_of_eq (by ring)
  have ht := bounded_weight_limit (a := a) (c := 0) (hf.integrable ho)
    (fun m => (hc m).aestronglyMeasurable) hb (hp.mono fun y hy =>
      (smoothGate.limit _ hy).mono fun m h₁ => by
        change deriv (smoothGate.χ m) (P.s y) * _ = 0
        rw [h₁.2,zero_mul])
  rw [zero_mul] at ht
  have hl := (smoothGate.weighted_limit hm hp hi).add ht
  rw [add_zero] at hl
  apply tendsto_nhds_unique hl
  apply (smoothGate.weighted_limit hm hp hj).neg.congr'
  refine Eventually.of_forall fun m => ?_
  have hder : (∫ y in Ω, f y * D 1 k (fun t => gateFun m (P.s t) * φ t) y) =
      -(∫ y in Ω, g y k * (gateFun m (P.s y) * φ y)) := by
    simpa only [D,axis,one_smul] using hf.2.2 _ (P.cut_test ho h hs m) k
  have ha : Integrable (fun y => a m y * f y) (volume.restrict Ω) :=
    (cont_memL2 ho.2.2.1 (hc m)).integrable_mul hf.1
  change -(∫ y in Ω, gateFun m (P.s y) * (g y k * φ y)) =
    (∫ y in Ω, gateFun m (P.s y) * (f y * D 1 k φ y)) + (∫ y in Ω, a m y * f y)
  have hq : Integrable (fun y => gateFun m (P.s y) * (f y * D 1 k φ y)) (volume.restrict Ω) :=
    smoothGate.weighted_integrable m hm hi
  rw [←integral_add hq ha]
  refine Eq.trans ?_ (hder.symm.trans ?_)
  · congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have h₁ : DifferentiableAt ℝ (fun t => gateFun m (P.s t)) y :=
      ((gate_infty m).comp P.s_smooth).differentiable (by simp) y
    dsimp only
    rw [D_mul 1 k h₁ (h.differentiable (by simp) y),P.D_cut]
    change _ = gateFun m (P.s y) * (f y * D 1 k φ y) + a m y * f y
    unfold a
    ring

end Henrot.Patch
#print axioms Henrot.Patch.transfer
end
