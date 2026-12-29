import Motion

/-! Bootstrapping from a bounded chain to mixed smooth dependence in L². -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)}

def combine (W : Fin n → Scalar U →L[ℝ] Scalar U) :
    Scalar U →L[ℝ] (Point n →L[ℝ] Scalar U) :=
  ∑ i, ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Point n) (Scalar U))
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)).comp (W i)

theorem combine_apply (W : Fin n → Scalar U →L[ℝ] Scalar U) (v : Scalar U) :
    combine W v = assemble (fun i => W i v) := by
  rw [combine,sum_apply]
  rfl

theorem local_bound {E H Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]
    [NormedAddCommGroup Z] [NormedSpace ℝ H] [NormedSpace ℝ Z]
    {A : E → H →L[ℝ] Z} {u : E → H} {s : E} (hc : ContinuousAt A s)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ᶠ t in 𝓝 s, ‖u t‖ ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ᶠ t in 𝓝 s, ‖A t (u t)‖ ≤ C := by
  refine ⟨(‖A s‖+1)*B,by positivity,?_⟩
  filter_upwards [h,hc.norm.eventually (gt_mem_nhds (lt_add_one ‖A s‖))] with t ht ht'
  exact ((A t).le_opNorm _).trans (mul_le_mul
    (show ‖A t‖ ≤ ‖A s‖+1 from le_of_lt ht') ht (norm_nonneg _) (by positivity))

variable (b : Rounded U) (hv : IsOpen V) (z : ℕ → Point n → Scalar U)
    (f : ℕ → Point n → Point n → ℝ)
    (hj : ∀ j, Joint V U (f j)) (hz : ∀ j, Models V (z j) (f j))
    (hb : ∀ j, ∃ B ≥ (0:ℝ), ∀ t ∈ V, ‖z j t‖ ≤ B)
    (W : Fin n → Point n → Scalar U →L[ℝ] Scalar U)
    (hw : ∀ i, ∀ t ∈ V, ContDiffAt ℝ ∞ (W i) t)
    (hd : ∀ j i, Models V (fun t => W i t (z (j+1) t)) (time i (f j)))
include b hv hj hz hb hw hd

set_option maxHeartbeats 500000 in
theorem bootstrap : ∀ j, ∀ t ∈ V, ContDiffAt ℝ ∞ (z j) t := by
  intro j t ht
  rw [contDiffAt_infty]
  intro m
  induction m generalizing j t with
  | zero =>
    refine contDiffAt_zero.mpr ⟨V,hv.mem_nhds ht,fun s hs => ContinuousAt.continuousWithinAt ?_⟩
    apply cont_model b hv (hj j) (hz j) (hd j) hs
    obtain ⟨B,hB,hb'⟩ := hb (j+1)
    let A := fun u => combine fun i => W i u
    have hc : ContDiffAt ℝ ∞ A s := by
      unfold A combine
      apply ContDiffAt.sum
      intro i _
      exact contDiffAt_const.clm_comp (hw i s hs)
    have h := local_bound (u := z (j+1)) hc.continuousAt hB
      (Eventually.mono (hv.mem_nhds hs) hb')
    simpa only [A,combine_apply] using h
  | succ m ih =>
    rw [Nat.cast_succ]
    exact succ_model b hv (hj j) (hz j) (hd j) m (fun i s hs =>
      (contDiffAt_infty.mp (hw i s hs) m).clm_apply (ih (j+1) s hs)) t ht

end Henrot.Slide
#print axioms Henrot.Slide.bootstrap
end
