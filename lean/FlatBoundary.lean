import Reflection

/-! Flat boundary charts and the unconditional variational theorem
on every one-dimensional bounded open convex domain. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Metric Euclid Graph
open scoped ContDiff
variable {n k : ℕ} {Ω : Set (Point n)} {x : Point n}

theorem Patch.chart (P : Patch Ω x) (ho : IsDomain Ω) (q : ℕ → center ho)
    (h : ∀ j, Shift ho (q (j+1)) (q j)) : ChartAt Ω (view ho (q 0)) x := by
  have hx := mem_ball_self (x := x) P.pos
  have hb : IsDomain (ball x P.r) :=
    ⟨⟨x,hx⟩,isOpen_ball,isBounded_ball,convex_ball _ _⟩
  obtain ⟨W,⟨b⟩,h₁,h₂⟩ := rounded_inside hb hx (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have hw : x ∈ W := h₁ ⟨x,hx,shrink_self _ _⟩
  obtain ⟨V,hV,hv,g,hg,he⟩ :=
    Wave.interior b (P.extend_series ho h₂ b.domain q h) 0 x hw
  refine ⟨W ∩ V,b.domain.2.1.inter hV,⟨hw,hv⟩,g,hg.mono inter_subset_right,?_⟩
  have he' := (ae_restrict_iff' b.domain.2.1.measurableSet).mp he
  filter_upwards [ae_restrict_mem ho.2.1.measurableSet,ae_restrict_of_ae he'] with y hy h₃ h₄
  have hh : P.extend (view ho (q 0)) y = g y := h₃ h₄.1 h₄.2
  simpa [Patch.extend,hy,P.outside hy] using hh

theorem interval_patch {U : Set (Point 1)} (b : Rounded U)
    {x : Point 1} (hx : x ∈ frontier U) : Nonempty (Patch U x) := by
  let a := -gradient b.F x 0
  have hs (y : Point 1) (hy : y ∈ U) : 0 < a * (y 0-x 0) := by
    have h := b.inward hx hy
    rw [grad_decomp,Fin.sum_univ_one,Pi.sub_apply] at h
    rw [show a = -gradient b.F x 0 from rfl,neg_mul]
    exact neg_pos.mpr h
  obtain ⟨p,hp⟩ := b.domain.1
  have ha : a * (p 0-x 0) ≠ 0 := (hs p hp).ne'
  have ha' := left_ne_zero_of_mul ha
  have hd : 0 < dist p x := dist_pos.mpr fun he => ha (by rw [he,sub_self,mul_zero])
  refine ⟨⟨0,a,dist p x,hd,hs,fun y hy h₀ => ?_⟩⟩
  have hj : dist p x ≤ dist (p 0) (x 0) := by
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    rw [Subsingleton.elim i (0 : Fin 1)]
  have hk := (dist_le_pi_dist y x 0).trans_lt
    ((show dist y x < dist p x from hy).trans_le hj)
  rw [Real.dist_eq,Real.dist_eq] at hk
  have h₁ := mul_lt_mul_of_pos_left hk (abs_pos.mpr ha')
  rw [←abs_mul,←abs_mul,abs_of_pos h₀,abs_of_pos (hs p hp)] at h₁
  let t := (a * (y 0-x 0)) / (a * (p 0-x 0))
  have ht : 0 < t := div_pos h₀ (hs p hp)
  have ht' : t < 1 := (div_lt_one (hs p hp)).mpr h₁
  have he : (1-t) • x + t • p = y := by
    ext i
    rw [Subsingleton.elim i (0 : Fin 1),Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul]
    have hh : t * (p 0-x 0) = (y 0-x 0) := by
      apply mul_left_cancel₀ ha'
      rw [mul_left_comm a t,show t * (a * (p 0-x 0)) = _ from div_mul_cancel₀ _ ha]
    linarith only [hh]
  have hc := b.convex.2 (mem_univ x) (mem_univ p) (sub_nonneg.mpr ht'.le)
    ht.le (sub_add_cancel 1 t)
  rw [he,b.level hx,smul_eq_mul,smul_eq_mul] at hc
  have hp' : b.F p < 1 := by rw [b.set] at hp;exact hp
  rw [b.set]
  change b.F y < (1 : ℝ)
  exact hc.trans_lt (by linarith only [mul_lt_mul_of_pos_left hp' ht])

theorem boundary_one : BoundaryRegularity 1 := by
  intro U b _ q h x hx
  obtain ⟨P⟩ := interval_patch b hx
  exact P.chart b.domain q h

theorem henrot_one {U : Set (Point 1)} (ho : IsDomain U) (hk : 0 < k) :
    HenrotBound U k :=
  henrot_of_boundary_regularity Nat.one_pos boundary_one ho hk

def RemainingBoundary (n : ℕ) : Prop :=
  ∀ (U : Set (Point n)) (b : Rounded U), 0 < n →
    ∀ q : ℕ → center b.domain, (∀ j, Shift b.domain (q (j+1)) (q j)) →
      ∀ x ∈ frontier U, IsEmpty (Patch U x) → ChartAt U (view b.domain (q 0)) x

theorem henrot_of_remaining_boundary (hn : 0 < n) (h : RemainingBoundary n)
    (ho : IsDomain Ω) (hk : 0 < k) : HenrotBound Ω k := by
  refine henrot_of_boundary_regularity hn ?_ ho hk
  intro U b hn' q hq x hx
  cases isEmpty_or_nonempty (Patch U x) with
  | inl h₁ => exact h U b hn' q hq x hx h₁
  | inr h₂ => exact h₂.elim fun p => p.chart b.domain q hq

end Henrot
#print axioms Henrot.henrot_of_remaining_boundary
#print axioms Henrot.Patch.chart
#print axioms Henrot.interval_patch
#print axioms Henrot.boundary_one
#print axioms Henrot.henrot_one
end
