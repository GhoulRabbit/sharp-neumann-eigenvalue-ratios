import Bootstrap
import Mathlib.MeasureTheory.Function.Jacobian

/-! Jointly smooth families of diffeomorphisms preserving the domain. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)}

def jac (T : Point n → Point n → Point n) (t y : Point n) :=
  (fderiv ℝ (T t) y).det

def Regular (V : Set (Point n)) (T : Point n → Point n → Point n) : Prop :=
  ∀ t ∈ V, ∀ y, ContDiffAt ℝ ∞ (Function.uncurry T) (t,y)

variable {T : Point n → Point n → Point n}

theorem Regular.coord (h : Regular V T) (K : Set (Point n)) (i : Fin n) :
    Joint V K (fun t y => T t y i) :=
  fun t ht y _ => (contDiff_apply ℝ (fun _ => ℝ) i).contDiffAt.comp (t,y) (h t ht y)

theorem Regular.slice (h : Regular V T) {t : Point n} (ht : t ∈ V) :
    ContDiff ℝ ∞ (T t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  exact (h t ht y).comp y (f := Prod.mk t) (contDiff_prodMk_right t).contDiffAt

theorem Regular.differential (h : Regular V T) {t : Point n} (ht : t ∈ V) (y : Point n) :
    ContDiffAt ℝ ∞ (fun p : Point n × Point n => fderiv ℝ (T p.1) p.2) (t,y) := by
  apply ContDiffAt.fderiv (f := fun p : Point n × Point n => T p.1)
    (g := fun p => p.2) (n := ∞) _ contDiffAt_snd (by simp)
  exact (h t ht y).comp ((t,y),y) (f := fun p : (Point n × Point n) × Point n =>
    (p.1.1,p.2)) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

theorem det_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Point n →L[ℝ] Point n} {x : E} (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun p => (A p).det) x := by
  simp only [ContinuousLinearMap.det,←LinearMap.det_toMatrix',Matrix.det_apply',
    LinearMap.toMatrix'_apply]
  apply ContDiffAt.sum
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  apply contDiffAt_prod
  intro i _
  exact (contDiff_apply ℝ (fun _ => ℝ) (σ i)).contDiffAt.comp x
    (ha.clm_apply contDiffAt_const)

theorem Regular.jac_smooth (h : Regular V T) (K : Set (Point n)) : Joint V K (jac T) :=
  fun _ ht y _ => det_smooth (h.differential ht y)

structure Flow (U V : Set (Point n)) where
  T : Point n → Point n → Point n
  S : Point n → Point n → Point n
  openV : IsOpen V
  base : (0 : Point n) ∈ V
  smoothT : Regular V T
  smoothS : Regular V S
  startT : T 0 = id
  startS : S 0 = id
  left : ∀ t ∈ V, Function.LeftInverse (S t) (T t)
  right : ∀ t ∈ V, Function.RightInverse (S t) (T t)
  forward : ∀ t ∈ V, MapsTo (T t) U U
  backward : ∀ t ∈ V, MapsTo (S t) U U
  low : ∀ t ∈ V, ∀ y ∈ U, (1:ℝ)/2 ≤ jac T t y
  lowS : ∀ t ∈ V, ∀ y ∈ U, (1:ℝ)/2 ≤ jac S t y

namespace Flow
variable (P : Flow U V)

def flip : Flow U V :=
  ⟨P.S,P.T,P.openV,P.base,P.smoothS,P.smoothT,P.startS,P.startT,P.right,P.left,
    P.backward,P.forward,P.lowS,P.low⟩

theorem image_eq {t : Point n} (ht : t ∈ V) : P.T t '' U = U := by
  apply Subset.antisymm (P.forward t ht).image_subset
  exact fun y hy => ⟨P.S t y,P.backward t ht hy,P.right t ht y⟩

theorem integral (ho : IsDomain U) {t : Point n} (ht : t ∈ V) (f : Point n → ℝ) :
    (∫ y in U, f y) = ∫ y in U, jac P.T t y * f (P.T t y) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume ho.2.1.measurableSet
    (fun y _ => ((P.smoothT.slice ht).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
    (P.left t ht).injective.injOn f
  rw [P.image_eq ht] at h
  apply h.trans
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ho.2.1.measurableSet] with y hy
  change |jac P.T t y| * _ = _
  rw [abs_of_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans (P.low _ ht _ hy))]

end Flow
end Henrot.Slide
#print axioms Henrot.Slide.det_smooth
#print axioms Henrot.Slide.Flow.integral
end
