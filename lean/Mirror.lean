import Edge

/-! Coordinate reflection in a flat boundary piece. The scalar
distance is allowed to have any positive normalization. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {x : Point n}

structure Patch (Ω : Set (Point n)) (x : Point n) where
  i : Fin n
  a : ℝ
  r : ℝ
  pos : 0 < r
  side : ∀ y ∈ Ω, 0 < a * (y i - x i)
  inside : ∀ y ∈ ball x r, 0 < a * (y i - x i) → y ∈ Ω

namespace Patch
variable (P : Patch Ω x)

def R (y : Point n) (j : Fin n) := if j = P.i then 2*x j - y j else y j
def s (y : Point n) := P.a * (y P.i - x P.i)
def sign (k : Fin n) : ℝ := if k = P.i then -1 else 1

theorem R_R (y : Point n) : P.R (P.R y) = y := by
  ext j
  by_cases h : j = P.i <;> simp [R,h]

theorem s_R (y : Point n) : P.s (P.R y) = -P.s y := by
  simp only [s,R,ite_true]
  ring

theorem outside {y : Point n} (hy : y ∈ Ω) : P.R y ∉ Ω := by
  intro h
  have hp : 0 < P.s (P.R y) := P.side _ h
  rw [s_R] at hp
  exact not_lt.mpr (neg_nonpos.mpr (P.side y hy).le) hp

theorem s_smooth : ContDiff ℝ ∞ P.s :=
  contDiff_const.mul ((contDiff_apply ℝ (fun _ => ℝ) _).sub contDiff_const)

theorem R_smooth : ContDiff ℝ ∞ P.R := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases h : j = P.i
  · simp only [R,h,ite_true]
    exact contDiff_const.sub (contDiff_apply ℝ (fun _ => ℝ) _)
  · simp only [R,h,ite_false]
    exact contDiff_apply ℝ (fun _ => ℝ) _

theorem R_preserving : MeasurePreserving P.R := by
  apply volume_preserving_pi (α' := fun _ : Fin n => ℝ) (β' := fun _ => ℝ)
    (f := fun j t => if j = P.i then 2*x j - t else t)
  intro j
  by_cases h : j = P.i
  · simp only [h,ite_true]
    exact Measure.measurePreserving_sub_left _ _
  · simp only [ite_eq_right h]
    exact MeasurePreserving.id _

theorem R_embedding : MeasurableEmbedding P.R := by
  let e : Point n ≃ᵐ Point n :=
    ⟨⟨P.R,P.R,P.R_R,P.R_R⟩,P.R_preserving.measurable,P.R_preserving.measurable⟩
  exact e.measurableEmbedding

theorem R_close (y : Point n) : dist (P.R y) x ≤ dist y x := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  apply le_of_eq_of_le _ (dist_le_pi_dist y x j)
  by_cases h : j = P.i
  · simp only [R,h,ite_true,Real.dist_eq]
    rw [show 2*x P.i-y P.i-x P.i = -(y P.i-x P.i) by ring,abs_neg]
  · simp only [R,ite_eq_right h]

theorem R_jump (y : Point n) : dist y (P.R y) ≤ 2*|y P.i-x P.i| := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  by_cases h : j = P.i
  · simp only [R,h,ite_true,Real.dist_eq]
    rw [show y P.i-(2*x P.i-y P.i) = 2*(y P.i-x P.i) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  · simp only [R,ite_eq_right h,dist_self]
    positivity

theorem D_s (k : Fin n) (y : Point n) :
    D 1 k P.s y = if k = P.i then P.a else 0 := by
  have hp := ((hasFDerivAt_apply (𝕜 := ℝ) P.i y).sub_const (x P.i)).const_mul P.a
  change fderiv ℝ (fun t : Point n => P.a * (t P.i-x P.i)) y _ = _
  rw [hp.fderiv]
  change P.a * (axis 1 k P.i) = _
  simp [axis,Pi.single_apply,eq_comm]

theorem R_axis (k : Fin n) (y : Point n) :
    fderiv ℝ P.R y (axis 1 k) = P.sign k • axis 1 k := by
  ext j
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) j (P.R y)).comp y
    (P.R_smooth.differentiable (by simp) y).hasFDerivAt
  have he : fderiv ℝ (fun t => P.R t j) y (axis 1 k) = fderiv ℝ P.R y (axis 1 k) j := by
    rw [show (fun t => P.R t j) = (fun z : Point n => z j) ∘ P.R from rfl,hd.fderiv]
    rfl
  rw [←he]
  by_cases hj : j = P.i
  · simp only [R,ite_eq_left hj]
    rw [((hasFDerivAt_apply (𝕜 := ℝ) j y).const_sub (2*x j)).fderiv]
    change -(axis 1 k j) = P.sign k * axis 1 k j
    by_cases hk : k = j <;> simp [sign,axis,hk,←hj,eq_comm]
  · simp only [R,ite_eq_right hj]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j y).fderiv]
    change axis 1 k j = P.sign k * axis 1 k j
    by_cases hk : k = j <;> simp [sign,axis,hk,hj,eq_comm]

theorem D_R (k : Fin n) {φ : Point n → ℝ} (h : ContDiff ℝ ∞ φ) (y : Point n) :
    D 1 k (φ ∘ P.R) y = P.sign k * D 1 k φ (P.R y) := by
  unfold D
  rw [fderiv_comp y (h.differentiable (by simp) _) (P.R_smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,P.R_axis,map_smul,smul_eq_mul]

end Patch
end Henrot
#print axioms Henrot.Patch.R_preserving
#print axioms Henrot.Patch.D_R
end
