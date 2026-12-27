import ShiftTest

/-! Product rule for localized real plane waves. -/
noncomputable section
namespace Henrot.Wave
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {φ : Point n → ℝ}

def phase (w : Point n) : Point n →L[ℝ] ℝ :=
  ∑ i, w i • (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ)

def tone (w : Point n) (t : ℝ) (x : Point n) := Real.cos (phase w x+t)

theorem phase_apply (w x : Point n) : phase w x = ∑ i, w i * x i := by
  simp only [phase,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.proj_apply]

theorem phase_axis (w : Point n) (i : Fin n) : phase w (axis 1 i) = w i := by
  simp [phase_apply,axis,Pi.single_apply]

theorem tone_smooth (w : Point n) (t : ℝ) : ContDiff ℝ ∞ (tone w t) :=
  Real.contDiff_cos.comp ((phase w).contDiff.add contDiff_const)

theorem D_tone (w : Point n) (t : ℝ) (i : Fin n) :
    D 1 i (tone w t) = fun x => tone w (t+π/2) x * w i := by
  funext x
  have h := (Real.hasDerivAt_cos _).comp_hasFDerivAt x ((phase w).hasFDerivAt.add_const t)
  change fderiv ℝ (Real.cos ∘ fun y => phase w y+t) x (axis 1 i) = _
  rw [h.fderiv]
  change -Real.sin (phase w x+t) * phase w (axis 1 i) = _
  rw [phase_axis,tone,←add_assoc,Real.cos_add_pi_div_two]

theorem D2_tone (w : Point n) (t : ℝ) (i : Fin n) (x : Point n) :
    D 1 i (D 1 i (tone w t)) x = -(w i)^2 * tone w t x := by
  rw [D_tone,D_mul 1 i ((tone_smooth _ _).differentiable (by simp) _)
    (differentiableAt_const _),D_const,D_tone]
  have h : t+π/2+π/2 = t+π := by ring
  simp only [h,tone,←add_assoc,Real.cos_add_pi]
  ring

theorem D2_mul {v : Point n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hv : ContDiff ℝ ∞ v)
    (i : Fin n) (x : Point n) :
    D 1 i (D 1 i (fun y => φ y * v y)) x = D 1 i (D 1 i φ) x * v x +
      φ x * D 1 i (D 1 i v) x + 2 * (D 1 i φ x * D 1 i v x) := by
  have h₁ := hφ.differentiable (by simp)
  have h₂ := hv.differentiable (by simp)
  have h₃ := D_diff 1 i (hφ.contDiffAt (x := x))
  have h₄ := D_diff 1 i (hv.contDiffAt (x := x))
  have he : D 1 i (fun y => φ y * v y) = fun y => φ y*D 1 i v y + v y*D 1 i φ y :=
    funext fun y => D_mul 1 i (h₁ y) (h₂ y)
  rw [he,D_add 1 i ((h₁ x).mul h₄) ((h₂ x).mul h₃),D_mul 1 i (h₁ x) h₄,
    D_mul 1 i (h₂ x) h₃]
  ring

theorem tone_lap (hφ : test Ω φ) (w : Point n) (t : ℝ) (x : Point n) :
    lap 1 (fun y => φ y * tone w t y) x = lap 1 φ x * tone w t x -
      (∑ i, w i^2) * (φ x * tone w t x) +
      ∑ i, (2 * w i) * (D 1 i φ x * tone w (t+π/2) x) := by
  unfold lap
  simp only [Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D2_mul hφ.1 (tone_smooth _ _),D2_tone,D_tone]
  ring

end Henrot.Wave
#print axioms Henrot.Wave.tone_lap
end
