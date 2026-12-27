import ProjectionSolve

/-! Continuous block operators on the ambient Hilbert sum of jets. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph
open scoped ContDiff InnerProductSpace Classical
variable {n : ℕ} {U : Set (Point n)}

def take (U : Set (Point n)) (i : Option (Fin n)) : JetSpace U →L[ℝ] Scalar U :=
  PiLp.proj 2 (fun _ : Option (Fin n) => Scalar U) i

def put (U : Set (Point n)) (i : Option (Fin n)) : Scalar U →L[ℝ] JetSpace U :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin n) => Scalar U)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Option (Fin n) =>
      if j = i then (1 : Scalar U →L[ℝ] Scalar U) else 0))

theorem take_put (i j : Option (Fin n)) (f : Scalar U) :
    take U j (put U i f) = if j = i then f else 0 := by
  change ((if j = i then (1 : Scalar U →L[ℝ] Scalar U) else 0) f) = _
  split <;> rfl

abbrev Scale (U : Set (Point n)) := Scalar U →L[ℝ] Scalar U
abbrev MatrixField (U : Set (Point n)) := Fin n → Fin n → Scale U

def block (a : Scale U) (B : MatrixField U) : JetSpace U →L[ℝ] JetSpace U :=
  (put U none).comp (a.comp (take U none)) + ∑ i,
    (put U (some i)).comp (∑ k, (B i k).comp (take U (some k)))

theorem block_zero (a : Scale U) (B : MatrixField U) (u : JetSpace U) :
    block a B u none = a (u none) := by
  change take U none (block a B u) = _
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,map_sum,map_add,take_put,if_true,reduceCtorEq,
    if_false,Finset.sum_const_zero,add_zero]
  rfl

theorem block_some (a : Scale U) (B : MatrixField U) (u : JetSpace U) (i : Fin n) :
    block a B u (some i) = ∑ k, B i k (u (some k)) := by
  change take U (some i) (block a B u) = _
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,map_add,map_sum,take_put,reduceCtorEq,if_false,
    Option.some.injEq,zero_add]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem block_smooth {a : Point n → Scale U} {B : Point n → MatrixField U} {t : Point n}
    (ha : ContDiffAt ℝ ∞ a t) (hb : ∀ i k, ContDiffAt ℝ ∞ (fun s => B s i k) t) :
    ContDiffAt ℝ ∞ (fun s => block (a s) (B s)) t := by
  unfold block
  apply ContDiffAt.add (contDiffAt_const.clm_comp (ha.clm_comp contDiffAt_const))
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.clm_comp contDiffAt_const
  apply ContDiffAt.sum
  intro k _
  exact (hb i k).clm_comp contDiffAt_const

theorem block_one (a : Scale U) (B : MatrixField U) (ha : ∀ u, a u = u)
    (hb : ∀ i k u, B i k u = if i = k then u else 0) : block a B = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  ext1 i
  cases i with
  | none => exact (block_zero a B u).trans (ha _)
  | some i =>
    rw [block_some]
    simp only [hb,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rfl

end Henrot.Slide
#print axioms Henrot.Slide.block_smooth
#print axioms Henrot.Slide.block_one
end
