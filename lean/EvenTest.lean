import Mirror

/-! Symmetrized tests and linear vanishing of their normal derivatives. -/
noncomputable section
namespace Henrot.Patch
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {Ω W : Set (Point n)} {x : Point n} {φ : Point n → ℝ} (P : Patch Ω x)

def E (φ : Point n → ℝ) (y : Point n) := φ y + φ (P.R y)

theorem E_smooth (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (P.E φ) :=
  h.add (h.comp P.R_smooth)

theorem D_E (k : Fin n) (h : ContDiff ℝ ∞ φ) :
    D 1 k (P.E φ) = fun y => D 1 k φ y + P.sign k * D 1 k φ (P.R y) := by
  funext y
  change D 1 k (fun z => φ z + (φ ∘ P.R) z) y = _
  rw [D_add 1 k (h.differentiable (by simp) y) ((h.comp P.R_smooth).differentiable (by simp) y),
    P.D_R k h]

theorem lap_E (h : ContDiff ℝ ∞ φ) : lap 1 (P.E φ) = P.E (lap 1 φ) := by
  funext y
  unfold E lap
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change D 1 k (D 1 k (P.E φ)) y = _
  have hd := D_infty 1 k h
  have hc := (hd.comp P.R_smooth).differentiable (by simp) y
  have ha := differentiableAt_const (𝕜 := ℝ) (x := y) (P.sign k)
  rw [P.D_E k h]
  change D 1 k (fun z => D 1 k φ z + P.sign k * (D 1 k φ ∘ P.R) z) y = _
  rw [D_add 1 k (hd.differentiable (by simp) y) (ha.fun_mul hc),D_mul 1 k ha hc,
    D_const,P.D_R k hd]
  by_cases hk : k = P.i <;> simp [sign,hk]

theorem E_support (hw : W ⊆ ball x P.r) (h : test W φ) :
    tsupport (P.E φ) ⊆ ball x P.r := by
  have hu : tsupport (P.E φ) ⊆ tsupport φ ∪ P.R ⁻¹' tsupport φ := by
    refine closure_minimal ?_ ((isClosed_tsupport φ).union
      ((isClosed_tsupport φ).preimage P.R_smooth.continuous))
    intro y hy
    by_cases h₁ : φ y = 0
    · right
      exact subset_tsupport _ (show φ (P.R y) ≠ 0 from fun h₂ =>
        hy (by rw [E,h₁,h₂,add_zero]))
    · exact Or.inl (subset_tsupport _ h₁)
  intro y hy
  rcases hu hy with h₁|h₂
  · exact hw (h.2.2 h₁)
  · have h₃ := P.R_close (P.R y)
    rw [P.R_R] at h₃
    exact h₃.trans_lt (show dist (P.R y) x < P.r from hw (h.2.2 h₂))

theorem E_linear (hw : W ⊆ ball x P.r) (h : test W φ) (k : Fin n) :
    ∃ C : ℝ, ∀ y, |D 1 k P.s y * D 1 k (P.E φ) y| ≤ C * |P.s y| := by
  have hd := D_infty 1 k h.1
  obtain ⟨B,hB⟩ := (isCompact_closedBall x P.r).exists_bound_of_continuousOn
    (hd.continuous_fderiv (by simp)).continuousOn
  have hb := (norm_nonneg _).trans (hB x (mem_closedBall_self P.pos.le))
  refine ⟨2*B,fun y => ?_⟩
  by_cases hy : y ∈ ball x P.r
  · have ht : P.R y ∈ closedBall x P.r :=
      (P.R_close y).trans (show dist y x < P.r from hy).le
    have hm := (convex_closedBall x P.r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by simp) z) hB ht (ball_subset_closedBall hy)
    rw [Real.norm_eq_abs,←dist_eq_norm] at hm
    rw [P.D_s,P.D_E k h.1]
    by_cases hk : k = P.i
    · simp only [ite_eq_left hk,sign,neg_one_mul,←sub_eq_add_neg]
      rw [s,abs_mul,abs_mul]
      calc
        _ ≤ |P.a| * (B * (2*|y P.i-x P.i|)) :=
          mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left (P.R_jump y) hb)) (abs_nonneg _)
        _ = _ := by ring
    · rw [ite_eq_right hk,zero_mul,abs_zero]
      positivity
  · have hz : D 1 k (P.E φ) y = 0 := by
      by_contra hn
      exact hy (P.E_support hw h (Wave.D_support k (subset_tsupport _ hn)))
    rw [hz,mul_zero,abs_zero]
    positivity

end Henrot.Patch
#print axioms Henrot.Patch.lap_E
#print axioms Henrot.Patch.E_linear
end
