import AllDerivatives
import Mathlib.Topology.MetricSpace.Contracting

/-! A small perturbation of the identity is globally invertible.
For a compactly supported motion, smallness is uniform in space. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def Small (f : E → E) : Prop :=
  ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2

theorem small_bijective {f : E → E} (hf : Differentiable ℝ f) (h : Small f) :
    Function.Bijective f := by
  let g := fun z y => z + y - f y
  have hc (z) : ContractingWith ((1 : ℝ≥0) / 2) (g z) := by
    refine ⟨by rw [←NNReal.coe_lt_coe];norm_num, lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (((differentiable_const z).add differentiable_id).sub hf) ?_⟩
    intro x
    have hd := (hasFDerivAt_id (𝕜 := ℝ) x).const_add z
    have he : HasFDerivAt (g z) (ContinuousLinearMap.id ℝ E - fderiv ℝ f x) x :=
      hd.sub (hf x).hasFDerivAt
    rw [he.fderiv]
    change ‖ContinuousLinearMap.id ℝ E - fderiv ℝ f x‖ ≤ ((↑((1:ℝ≥0)/2)) : ℝ)
    rw [norm_sub_rev]
    simpa using h x
  constructor
  · intro x y hxy
    apply (hc (f x)).fixedPoint_unique'
    · change f x + x - f x = x
      abel
    · change f x + y - f y = y
      rw [hxy]; abel
  intro z
  let y := ContractingWith.fixedPoint (g z) (hc z)
  refine ⟨y,?_⟩
  have h₁ : z+y-f y = y := (hc z).fixedPoint_isFixedPt
  exact add_right_cancel (show f y + y = z + y by
    rw [sub_eq_iff_eq_add.mp h₁,add_comm])

omit [CompleteSpace E] in
theorem Small.kernel {f : E → E} (h : Small f) (y v : E)
    (hv : fderiv ℝ f y v = 0) : v = 0 := by
  have ht := ((fderiv ℝ f y - ContinuousLinearMap.id ℝ E).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h y) (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,hv,zero_sub,norm_neg,ContinuousLinearMap.id_apply] at ht
  exact norm_eq_zero.mp (by linarith [norm_nonneg v])

variable {n : ℕ} {V K : Set (Point n)} {T : Point n → Point n → Point n}

theorem motion_small (hv : IsOpen V) (h₀ : (0:Point n) ∈ V) (hK : IsCompact K)
    (hr : Regular V T) (hs : T 0 = id) (hc : ∀ t ∈ V, ∀ y ∉ K, T t y = y) :
    ∀ᶠ t in 𝓝 (0:Point n), Small (T t) := by
  let D := fun p : Point n × Point n => fderiv ℝ (T p.1) p.2
  have ht : ∀ᶠ t in 𝓝 (0:Point n), ∀ y ∈ K, ‖fderiv ℝ (T t) y -
      ContinuousLinearMap.id ℝ (Point n)‖ ≤ 1/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have ha : D (0,y) = ContinuousLinearMap.id ℝ (Point n) := by
      unfold D
      rw [hs,fderiv_id]
    have hd : ContinuousAt D (0,y) := (hr.differential h₀ y).continuousAt
    have he := hd.eventually (ball_mem_nhds (D (0,y)) (show (0:ℝ) < 1/2 by norm_num))
    rw [ha] at he
    filter_upwards [he] with q hq
    exact le_of_lt (by simpa only [mem_ball,dist_eq_norm] using hq)
  filter_upwards [ht,hv.mem_nhds h₀] with t h ht' y
  by_cases hy : y ∈ K
  · exact h y hy
  have he : T t =ᶠ[𝓝 y] id := (hK.isClosed.isOpen_compl.eventually_mem
    (show y ∈ Kᶜ from hy)).mono (hc t ht')
  rw [he.fderiv_eq,fderiv_id,sub_self,norm_zero]
  norm_num

end Henrot.Slide
#print axioms Henrot.Slide.small_bijective
#print axioms Henrot.Slide.motion_small
end
