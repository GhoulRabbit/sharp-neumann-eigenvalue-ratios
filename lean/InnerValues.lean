import InteriorTest

/-! A single smooth interior representative from the Fourier localizations. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U : Set (Point n)} (b : Rounded U)

def core (m : ℕ) := {y | 2 < ((m:ℝ)+1)*(1-b.F y)}

theorem core_open (m : ℕ) : IsOpen (core b m) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_const.sub b.smooth.continuous))

theorem core_sub (m : ℕ) : core b m ⊆ U := by
  intro y hy
  rw [b.set]
  change b.F y < 1
  change 2 < ((m:ℝ)+1)*(1-b.F y) at hy
  apply lt_of_not_ge
  intro h
  have hh := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ (m:ℝ)+1 by positivity) (sub_nonpos.mpr h)
  linarith

theorem covered {y : Point n} (hy : y ∈ U) : ∃ m, y ∈ core b m := by
  rw [b.set] at hy
  exact (dilation (u := 2) (sub_pos.mpr (show b.F y < 1 from hy))).exists

include b in
theorem smooth_scalar {u : ℕ → Point n → ℝ} (d : Wave.Series U u) (j : ℕ) :
    ∃ f : Point n → ℝ, ContDiffOn ℝ ∞ f U ∧ u j =ᵐ[volume.restrict U] f := by
  let ψ := fun (m : ℕ) (y : Point n) => gateFun m (1-b.F y)
  let g := fun m => Wave.inverse (Wave.signal U (u j) (ψ m))
  have hs (m) : ContDiff ℝ ∞ (g m) := Wave.inverse_smooth b.domain d (b.wall_test m) j
  have hl (m) : ∀ᵐ y ∂volume.restrict U, y ∈ core b m → u j y = g m y := by
    filter_upwards [Wave.localized b d (b.wall_test m) j] with y hy hym
    have hh : gateFun m (1-b.F y) = 1 := gate_full m (le_of_lt hym)
    simpa only [hh,mul_one] using hy
  have he (m k) : EqOn (g m) (g k) (core b m ∩ core b k) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ((core_open b m).inter (core_open b k))
      (hs m).continuous.continuousOn (hs k).continuous.continuousOn
    have h₀ : core b m ∩ core b k ⊆ U := inter_subset_left.trans (core_sub b m)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h₀ (hl m),
      ae_restrict_of_ae_restrict_of_subset h₀ (hl k),
      ae_restrict_mem ((core_open b m).inter (core_open b k)).measurableSet] with y ha hb hy
    exact (ha hy.1).symm.trans (hb hy.2)
  let f := fun y => if h : y ∈ U then g (covered b h).choose y else 0
  refine ⟨f,fun y hy => ?_,?_⟩
  · obtain ⟨m,hm⟩ := covered b hy
    apply ContDiffAt.contDiffWithinAt
    apply (hs m).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(core_open b m).mem_nhds hm] with z hz
    have hu := core_sub b m hz
    unfold f
    rw [dite_eq_left hu]
    exact he _ m ⟨(covered b hu).choose_spec,hz⟩
  · filter_upwards [ae_all_iff.mpr hl,ae_restrict_mem b.domain.2.1.measurableSet] with y he' hy
    unfold f
    rw [dite_eq_left hy]
    exact he' _ (covered b hy).choose_spec

variable {f w : Point n → ℝ}

theorem test_mul {φ ψ : Point n → ℝ} (hφ : test U φ) (hψ : test U ψ) :
    test U (fun y => φ y * ψ y) :=
  ⟨hφ.1.mul hψ.1,hφ.2.1.mul_right,tsupport_mul_subset_left.trans hφ.2.2⟩

include b in
theorem equivalence_interior (hf : ContDiffOn ℝ ∞ f U)
    (hw : MemLp w 2 (volume.restrict U))
    (ht : ∀ φ, test U φ → (∫ y in U, f y * φ y) = ∫ y in U, w y * φ y) :
    f =ᵐ[volume.restrict U] w := by
  have he (m : ℕ) : ∀ᵐ y ∂volume.restrict U, y ∈ core b m → f y = w y := by
    let φ := fun y => gateFun m (1-b.F y)
    have hφ : test U φ := b.wall_test m
    have hi := cont_memL2 b.domain.2.2.1 (truncated b.domain.2.1 hf hφ).continuous
    have hj : MemLp (fun y => w y * φ y) 2 (volume.restrict U) := by
      apply hw.mono (hw.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable)
      refine Eventually.of_forall fun y => ?_
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (φ y)]
      exact mul_le_of_le_one_right (norm_nonneg _) (smoothGate.absolute m _)
    have hh : (fun y => f y * φ y - w y * φ y) =ᵐ[volume.restrict U] 0 := by
      apply weak_zero b (hi.sub hj)
      intro ψ hψ
      have hk := cont_memL2 b.domain.2.2.1 hψ.1.continuous
      have hl : Integrable (fun y => f y * φ y * ψ y) (volume.restrict U) := hi.integrable_mul hk
      have hr : Integrable (fun y => w y * φ y * ψ y) (volume.restrict U) := hj.integrable_mul hk
      simp only [Pi.sub_apply,sub_mul]
      rw [integral_sub hl hr,sub_eq_zero]
      simpa only [mul_assoc] using ht _ (test_mul hφ hψ)
    filter_upwards [hh] with y hy hym
    have h₀ : φ y = 1 := gate_full m (le_of_lt hym)
    simpa only [Pi.zero_apply,h₀,mul_one,sub_eq_zero] using hy
  filter_upwards [ae_all_iff.mpr he,ae_restrict_mem b.domain.2.1.measurableSet] with y hh hy
  obtain ⟨m,hm⟩ := covered b hy
  exact hh m hm

end Henrot.Slide
#print axioms Henrot.Slide.smooth_scalar
#print axioms Henrot.Slide.equivalence_interior
end
