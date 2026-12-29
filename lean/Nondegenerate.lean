import Euclidean

/-! Nonempty min-max families and strict positivity of the first nonzero
value.  Transfer a trial family between deep inner approximations at
a fixed scale, shrinking twice to control the loss of its mass. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n k : ℕ} {Ω U V : Set (Point n)} {p : Point n} {r D A L : ℝ}

def transferCost (n : ℕ) (r D A : ℝ) := (r^n)⁻¹ * ((r^n)⁻¹ / retained n D A (r^2))

theorem comparison_scale (n : ℕ) (D A : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 0 < retained n D A (r^2) := by
  have hc : ContinuousAt (fun r : ℝ => retained n D A (r^2)) 1 := by
    unfold retained
    fun_prop (disch := norm_num)
  have hp : 0 < retained n D A ((1:ℝ)^2) := by simp [retained]
  have h₁ : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have h₂ : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
  exact (h₁.and (h₂.and (hc.continuousWithinAt.eventually (lt_mem_nhds hp)))).exists

theorem double_transfer (ho : IsDomain Ω) (hu : IsDomain U) (hv : IsDomain V)
    (hs : U ⊆ Ω) (ht : V ⊆ Ω) (hp : p ∈ U) (hr : 0 < r) (hr' : r < 1)
    (hd : 0 ≤ D) (hb : ∀ x ∈ Ω, radiusSq p x ≤ D)
    (hi : shrink p r '' Ω ⊆ U) (hj : shrink p r '' Ω ⊆ V)
    (ha : 0 < retained n D A (r^2)) (hl : 0 ≤ L) (hl' : L ≤ A)
    (t : SmoothTrial U k L) : transferCost n r D A * L ∈ admissibleBounds V k := by
  have hc := fun w => (t.smooth w).comp (shrink_smooth p r)
  let a := retained n D A (r^2)
  have hpos : 0 < (r^n)⁻¹ / a := div_pos (by positivity) ha
  have hmass (w) : mass U (t.value w) ≤ ((r^n)⁻¹ / a) * mass V (t.value w ∘ shrink p r) := by
    have h₁ := retained_mass hu ho hs hp (sq_pos_of_pos hr) (by nlinarith only [hr,hr'])
      hd hb (t.smooth w) ((t.bound w).trans (mul_le_mul_of_nonneg_right hl'
        (integral_nonneg fun _ => sq_nonneg _)))
    have h₂ := shrink_estimate (f := fun y => (t.value w (shrink p r y))^2) p hr hj
      (Euclid.int_compact hv ((hc w).continuous.pow 2))
      (fun _ => sq_nonneg _)
    have h₃ (x : Point n) : shrink p r (shrink p r x) = shrink p (r^2) x := by
      rw [shrink,shrink,add_sub_cancel_left,smul_smul,pow_two,shrink]
    simp only [h₃] at h₂
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    exact h₁.trans h₂
  refine ⟨by unfold transferCost; positivity,precompose p r t.value,
    fun w => gradient (t.value w ∘ shrink p r),
    fun w => restriction_H1 hv.2.2.1 ((hc w).differentiable one_ne_zero)
      ((hc w).continuous_fderiv one_ne_zero),?_,?_⟩
  · intro w hw
    exact pos_of_mul_pos_right ((t.positive w hw).trans_le (hmass w)) hpos.le
  intro w
  have he := shrink_energy hu hr hr'.le ((Set.image_mono ht).trans hi) (t.smooth w)
  have h₁ := (t.bound w).trans (mul_le_mul_of_nonneg_left (hmass w) hl)
  apply (he.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans
  change _ ≤ transferCost n r D A * L * mass V (t.value w ∘ shrink p r)
  unfold transferCost a
  exact le_of_eq (by ring)

theorem Exhaustion.deep (ho : IsDomain Ω) (d : Exhaustion Ω) (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ j in atTop, shrink d.p r '' Ω ⊆ d.U j := by
  have hp := d.inside 0 (d.center_in 0)
  filter_upwards [d.tend.eventually (lt_mem_nhds hr')] with j hj
  have h := d.lower j
  rintro _ ⟨x,hx,rfl⟩
  apply d.core j
  have hy : shrink d.p (r/d.r j) x ∈ Ω :=
    ho.2.2.2.add_smul_sub_mem hp hx ⟨(div_pos hr h).le,(div_le_one h).mpr (le_of_lt hj)⟩
  exact ⟨_,hy,by rw [shrink,shrink,add_sub_cancel_left,smul_smul,mul_div_cancel₀ _ h.ne',shrink]⟩
end Henrot
#print axioms Henrot.double_transfer
#print axioms Henrot.Exhaustion.deep
end
