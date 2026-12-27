import Multiplier

/-! Cutoffs testing the norm by compact portions of the open set. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph
open scoped ContDiff Classical
variable {n : ℕ} {U : Set (Point n)} (b : Rounded U)

def K (m : ℕ) := tsupport (fun y => gateFun m (1-b.F y))
instance compactK (m : ℕ) : CompactSpace ↥(K b m) :=
  isCompact_iff_compactSpace.mp (b.wall_test m).2.1

theorem K_sub (m : ℕ) : K b m ⊆ U := (b.wall_test m).2.2

def cut (m : ℕ) := mult (K b m) U 1

theorem cut_coe (m : ℕ) (u : Scalar U) :
    ⇑(cut b m u) =ᵐ[volume.restrict U] (K b m).indicator (⇑u) := by
  filter_upwards [mult_coe (1 : C(↥(K b m),ℝ)) u] with y hy
  change mult (K b m) U 1 u y = _
  rw [hy]
  by_cases h : y ∈ K b m
  · rw [extend_eq _ h,indicator_of_mem h]
    exact one_mul _
  rw [extend_off _ h,zero_mul,indicator_of_not_mem h]

theorem norming_cut : Norming (cut b) := by
  constructor
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_coe b i u] with y hy
    rw [hy]
    by_cases h : y ∈ K b i <;> simp [h]
  intro u B hB h
  have hm : Measurable (fun y => 1-b.F y) := (continuous_const.sub b.smooth.continuous).measurable
  have hp : ∀ᵐ x ∂volume.restrict U, 0 < 1-b.F x := by
    filter_upwards [ae_restrict_mem b.domain.2.1.measurableSet] with y hy
    rw [b.set] at hy
    exact sub_pos.mpr hy
  have hi : Integrable (fun x => u x ^ 2) (volume.restrict U) := (Lp.memLp u).integrable_sq
  have ht := smoothGate.weighted_limit hm hp hi
  have hv : ‖u‖^2 ≤ B^2 := by
    rw [mass_rep (x := u) EventuallyEq.rfl]
    apply le_of_tendsto ht
    refine Eventually.of_forall fun m => ?_
    have hu := (sq_le_sq₀ (norm_nonneg _) hB).mpr (h m)
    rw [mass_rep (x := cut b m u) EventuallyEq.rfl] at hu
    refine le_trans ?_ hu
    apply integral_mono_ae (smoothGate.weighted_integrable m hm hi)
      (Lp.memLp (cut b m u)).integrable_sq
    filter_upwards [cut_coe b m u] with y hy
    change gateFun m (1-b.F y) * u y ^ 2 ≤ (cut b m u y)^2
    rw [hy]
    by_cases h₀ : y ∈ K b m
    · rw [indicator_of_mem h₀]
      exact mul_le_of_le_one_left (sq_nonneg _) (gate_mem m _).2
    · have hz : gateFun m (1-b.F y) = 0 :=
        Classical.byContradiction fun hn => h₀ (subset_tsupport _ hn)
      rw [hz,zero_mul]
      exact sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) hB).mp hv

end Henrot.Slide
#print axioms Henrot.Slide.norming_cut
end
