import Deform

/-! Quantitative stability of the scalar norm under the pullback. -/
noncomputable section
namespace Henrot.Slide.Flow
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)} {f : Point n → ℝ} (P : Flow U V)
    (ho : IsDomain U)

include ho in
theorem comp_bound {t : Point n} (ht : t ∈ V) (hc : ContinuousOn f U)
    (hi : MemLp f 2 (volume.restrict U)) :
    MemLp (f ∘ P.T t) 2 (volume.restrict U) ∧ mass U (f ∘ P.T t) ≤ 2 * mass U f := by
  let d := fun y => |jac P.T t y| * (f (P.T t y))^2
  have hd : Integrable d (volume.restrict U) := by
    have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ho.2.1.measurableSet
      (fun y _ => ((P.smoothT.slice ht).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
      (P.left t ht).injective.injOn (fun y => f y ^ 2)
    rw [P.image_eq ht] at h
    exact h.mp hi.integrable_sq
  have he : (∫ y in U, d y) = mass U f := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume ho.2.1.measurableSet
      (fun y _ => ((P.smoothT.slice ht).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
      (P.left t ht).injective.injOn (fun y => f y ^ 2)
    rw [P.image_eq ht] at h
    exact h.symm
  have hm : AEStronglyMeasurable (f ∘ P.T t) (volume.restrict U) :=
    (hc.comp (P.smoothT.slice ht).continuous.continuousOn (P.forward t ht)).aestronglyMeasurable
      ho.2.1.measurableSet
  have hb : ∀ᵐ y ∂volume.restrict U, (f (P.T t y))^2 ≤ 2 * d y := by
    filter_upwards [ae_restrict_mem ho.2.1.measurableSet] with y hy
    unfold d
    rw [←mul_assoc]
    have h₀ := (P.low t ht y hy).trans (le_abs_self _)
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [h₀])
  have hj : Integrable (fun y => (f (P.T t y))^2) (volume.restrict U) := by
    apply (hd.const_mul 2).mono' (hm.pow 2)
    filter_upwards [hb] with y hy
    change ‖f (P.T t y)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hj,?_⟩
  have h := integral_mono_ae hj (hd.const_mul 2) hb
  rw [integral_const_mul,he] at h
  exact h

theorem joint_comp (ho' : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    Joint V U (fun t => f ∘ P.T t) :=
  fun t ht y hy =>
    (hf.contDiffAt (ho'.mem_nhds (P.forward t ht hy))).comp (t,y) (P.smoothT t ht y)

theorem coord_comp (ho' : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {t y : Point n} (ht : t ∈ V) (hy : y ∈ U) (i : Fin n) :
    D 1 i (f ∘ P.T t) y =
      ∑ k, D 1 k f (P.T t y) * D 1 i (fun z => P.T t z k) y := by
  have hd := (hf.contDiffAt (ho'.mem_nhds (P.forward t ht hy))).differentiableAt (by simp)
  have hp := (P.smoothT.slice ht).differentiable (by simp) y
  rw [D,fderiv_comp y hd hp,ContinuousLinearMap.comp_apply,grad_decomp]
  apply Finset.sum_congr rfl
  intro k _
  have hh := (hasFDerivAt_apply (𝕜 := ℝ) k (P.T t y)).comp y hp.hasFDerivAt
  change _ = D 1 k f _ * fderiv ℝ ((fun w : Point n => w k) ∘ P.T t) y _
  rw [hh.fderiv,D,show axis 1 k = Pi.single k 1 by rw [axis,one_smul]]
  rfl

theorem dir_comp (ho' : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {t y : Point n} (ht : t ∈ V) (hy : y ∈ U) (i : Fin n) :
    time i (fun t => f ∘ P.T t) t y =
      ∑ k, time i (fun s z => P.T s z k) t y * D 1 k f (P.T t y) := by
  have hd := (hf.contDiffAt (ho'.mem_nhds (P.forward t ht hy))).differentiableAt (by simp)
  have hp := (P.smoothT t ht y).differentiableAt (by simp)
  change fderiv ℝ (f ∘ Function.uncurry P.T) (t,y) _ = _
  rw [fderiv_comp (t,y) (f := Function.uncurry P.T) hd hp,ContinuousLinearMap.comp_apply,grad_decomp]
  apply Finset.sum_congr rfl
  intro k _
  have hh := (hasFDerivAt_apply (𝕜 := ℝ) k (P.T t y)).comp (t,y)
    (f := Function.uncurry P.T) hp.hasFDerivAt
  change _ = fderiv ℝ ((fun w : Point n => w k) ∘ Function.uncurry P.T) (t,y) _ * _
  rw [hh.fderiv,D,show axis 1 k = Pi.single k 1 by rw [axis,one_smul],mul_comm]
  rfl

end Henrot.Slide.Flow
#print axioms Henrot.Slide.Flow.comp_bound
#print axioms Henrot.Slide.Flow.dir_comp
end
