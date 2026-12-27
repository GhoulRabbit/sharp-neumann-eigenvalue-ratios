import Families

noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric Euclid
open scoped ContDiff
variable {n : ℕ} {V K : Set (Point n)} {f : Point n → Point n → ℝ}
  [CompactSpace ↥K] (hv : IsOpen V)

theorem eval_norming : Norming (fun y : ↥K => ContinuousMap.evalCLM ℝ (M := ℝ) y) := by
  refine ⟨fun y => ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,fun u B hb h =>
    (u.norm_le hb).mpr h⟩
  intro g
  rw [one_mul]
  exact g.norm_coe_le_norm y

def diffPack (K : Set (Point n)) [CompactSpace ↥K] (f : Point n → Point n → ℝ)
    (t : Point n) := assemble (fun i => pack K (time i f) t)

include hv

theorem Joint.pack_deriv (h : Joint V K f) {t : Point n} (ht : t ∈ V) :
    HasFDerivAt (pack K f) (diffPack K f t) t := by
  apply eval_norming.deriv hv (D := diffPack K f) _ ht
  · exact (assemble_contDiffAt (g := fun i => pack K (time i f)) (k := 0)
      (fun i => contDiffAt_zero.mpr ⟨V,hv.mem_nhds ht,(h.time_smooth i).pack_cont⟩)).continuousAt
  · intro s hs y
    have he : (ContinuousMap.evalCLM ℝ (M := ℝ) y).comp (diffPack K f s) =
        assemble (fun i => time i f s y.val) := by
      ext w
      rw [ContinuousLinearMap.comp_apply,diffPack,assemble_apply,assemble_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      exact congrArg _ ((h.time_smooth i).pack_eq hs y)
    rw [he]
    apply (h.deriv hs y.property).congr_of_eventuallyEq
    filter_upwards [hv.mem_nhds hs] with z hz
    exact h.pack_eq hz y

theorem Joint.pack_smooth (h : Joint V K f) {t : Point n} (ht : t ∈ V) :
    ContDiffAt ℝ ∞ (pack K f) t := by
  rw [contDiffAt_infty]
  intro m
  induction m generalizing f with
  | zero => exact contDiffAt_zero.mpr ⟨V,hv.mem_nhds ht,h.pack_cont⟩
  | succ m ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨diffPack K f,⟨V,hv.mem_nhds ht,fun _ hs => h.pack_deriv hv hs⟩,?_⟩
    exact assemble_contDiffAt (g := fun i => pack K (time i f))
      (fun i => ih (h.time_smooth i))

end Henrot.Slide
#print axioms Henrot.Slide.Joint.pack_deriv
#print axioms Henrot.Slide.Joint.pack_smooth
end
