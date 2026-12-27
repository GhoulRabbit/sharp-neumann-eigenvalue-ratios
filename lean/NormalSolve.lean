import LocalMotion

/-! A trace and the tangential rows determine a symmetric Hessian.
The pivot denominator is 1 + ∑ cᵢ², including at a horizontal chart. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V O : Set (Point n)}

theorem normal_algebra {X : Fin n → Fin n → ℝ} (c : Fin n → ℝ) (p : Fin n)
    (hs : ∀ i, X p i = X i p) :
    (1 + ∑ i ∈ Finset.univ.erase p, (c i)^2)⁻¹ *
      ((∑ i, X i i) - ∑ i ∈ Finset.univ.erase p,
        (X i i + c i * X p i - c i * (X i p + c i * X p p))) = X p p := by
  have h₁ (i) : X i i + c i * X p i - c i * (X i p + c i * X p p) =
      X i i - (c i)^2 * X p p := by rw [hs i]; ring
  have h₀ : 0 < 1 + ∑ i ∈ Finset.univ.erase p, (c i)^2 :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [←div_eq_inv_mul,div_eq_iff h₀.ne',←Finset.add_sum_erase Finset.univ (fun i => X i i) (Finset.mem_univ p)]
  simp_rw [h₁,Finset.sum_sub_distrib,←Finset.sum_mul]
  ring

theorem normal_solve (ho : IsDomain U) (hv : IsOpen V) (p : Fin n)
    {c : Fin n → Point n → Point n → ℝ}
    {X : Fin n → Fin n → Point n → Point n → ℝ}
    (hc : ∀ i, Joint V (closure U) (c i))
    (hs : ∀ t ∈ V, ∀ y ∈ U ∩ O, ∀ i, X p i t y = X i p t y)
    (ht : Seen V U O (fun t y => ∑ i, X i i t y))
    (hr : ∀ i, i ≠ p → ∀ j, Seen V U O (fun t y => X i j t y + c i t y * X p j t y)) :
    ∀ i j, Seen V U O (X i j) := by
  let I := Finset.univ.erase p
  let a := fun t y => (1 + ∑ i ∈ I, (c i t y)^2)⁻¹
  have ha : Joint V (closure U) a := by
    intro t ht y hy
    have h₀ : 0 < 1 + ∑ i ∈ I, (c i t y)^2 :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact (contDiffAt_const.add (ContDiffAt.sum
      (s := I) (fun i _ => (hc i t ht y hy).pow 2))).inv h₀.ne'
  let Y := fun i t y =>
    X i i t y + c i t y * X p i t y - c i t y * (X i p t y + c i t y * X p p t y)
  have hy : Seen V U O (fun t y => ∑ i ∈ I, Y i t y) := by
    apply Seen.sum I (w := Y)
    intro i hi
    have h := (Finset.mem_erase.mp hi).1
    exact (hr i h i).sub ((hr i h p).mul ho hv (hc i))
  have hpp : Seen V U O (X p p) := by
    apply ((ht.sub hy).mul ho hv ha).congr
    intro t h y hy'
    exact normal_algebra (fun i => c i t y) p (X := fun i j => X i j t y) (hs t h y hy')
  have hpi (i : Fin n) : Seen V U O (X p i) := by
    by_cases hi : i = p
    · subst i
      exact hpp
    apply ((hr i hi p).sub (hpp.mul ho hv (hc i))).congr
    intro t h y hy'
    rw [hs t h y hy' i,add_sub_cancel_right]
  intro i j
  by_cases hi : i = p
  · subst i
    exact hpi j
  apply ((hr i hi j).sub ((hpi j).mul ho hv (hc i))).congr
  intro t _ y _
  rw [add_sub_cancel_right]

end Henrot.Slide
#print axioms Henrot.Slide.normal_solve
end
