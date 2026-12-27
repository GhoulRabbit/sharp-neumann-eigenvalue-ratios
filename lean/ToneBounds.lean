import Tone

/-! A localized shifted equation gains one full power of frequency
in each step. The cutoff derivatives remain compact tests. -/
noncomputable section
namespace Henrot.Wave
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {φ : Point n → ℝ} {u : ℕ → Point n → ℝ}

def amp (Ω : Set (Point n)) (f φ : Point n → ℝ) (w : Point n) (t : ℝ) :=
  ∫ x in Ω, f x * (φ x * tone w t x)

variable (ho : IsDomain Ω) (d : Series Ω u)
include ho d

theorem amp_int (h : test Ω φ) (j : ℕ) (w : Point n) (t : ℝ) :
    Integrable (fun x => u j x * (φ x * tone w t x)) (volume.restrict Ω) :=
  (d.1 j).integrable_mul (cont_memL2 ho.2.2.1 (h.1.continuous.mul (tone_smooth w t).continuous))

theorem transfer (h : test Ω φ) (j : ℕ) (w : Point n) (t : ℝ) :
    (1 + ∑ i, w i^2) * amp Ω (u j) φ w t =
      amp Ω (u (j+1)) φ w t + amp Ω (u j) (lap 1 φ) w t +
        ∑ i, (2*w i) * amp Ω (u j) (D 1 i φ) w (t+π/2) := by
  let a := ∑ i, w i^2
  have ht : test Ω (fun x => φ x * tone w t x) :=
    ⟨h.1.mul (tone_smooth _ _),h.2.1.mul_right,tsupport_mul_subset_left.trans h.2.2⟩
  have he := d.2 j _ ht
  have hi := amp_int ho d h j w t
  have hj := amp_int ho d (lap_test h) j w t
  have hk (i : Fin n) := (amp_int ho d (D_test h i) j w (t+π/2)).const_mul (2*w i)
  have eq (x : Point n) : u j x * lap 1 (fun y => φ y * tone w t y) x =
      u j x * (lap 1 φ x * tone w t x) - a * (u j x * (φ x * tone w t x)) +
        ∑ i, (2*w i) * (u j x * (D 1 i φ x * tone w (t+π/2) x)) := by
    rw [tone_lap h,mul_add,mul_sub,Finset.mul_sum,mul_left_comm (u j x) a]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [eq] at he
  rw [integral_add (hj.sub' (hi.const_mul a)) (integrable_finset_sum _ (fun i _ => hk i)),
    integral_sub hj (hi.const_mul a),integral_const_mul,integral_finset_sum _ (fun i _ => hk i)] at he
  simp_rw [integral_const_mul] at he
  unfold amp
  unfold a at he
  linarith only [he]

theorem decay (k : ℕ) : ∀ j : ℕ, ∀ φ, test Ω φ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : Point n) (t R : ℝ), 1 ≤ R → (∀ i, |w i| ≤ R) →
    R^2 ≤ 2 * (1 + ∑ i, w i^2) → R^k * |amp Ω (u j) φ w t| ≤ C := by
  induction k with
  | zero =>
    intro j φ h
    have hi : Integrable (fun x => u j x*φ x) (volume.restrict Ω) :=
      (d.1 j).integrable_mul (cont_memL2 ho.2.2.1 h.1.continuous)
    refine ⟨∫ x in Ω, ‖u j x*φ x‖,integral_nonneg fun _ => norm_nonneg _,?_⟩
    intro w t R _ _ _
    rw [pow_zero,one_mul,←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hi.norm
    exact Eventually.of_forall fun x => by
      rw [←mul_assoc,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  | succ k ih =>
    intro j φ h
    obtain ⟨A,hA,a⟩ := ih (j+1) φ h
    obtain ⟨B,hB,b⟩ := ih j _ (lap_test h)
    choose C hC c using fun i => ih j _ (D_test h i)
    have hsum : 0 ≤ ∑ i, 2*C i := Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hC i)
    refine ⟨2 * (A+B+∑ i, 2*C i),by positivity,?_⟩
    intro w t R hr hw he
    have hp : 0 < R := zero_lt_one.trans_le hr
    let D := 1 + ∑ i, w i^2
    have hd : 0 ≤ D := by unfold D; positivity
    have hs : R^k * |D * amp Ω (u j) φ w t| ≤ R * (A+B+∑ i, 2*C i) := by
      unfold D
      rw [transfer ho d h]
      apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hp.le k))
      rw [mul_add,mul_add R]
      apply add_le_add
      · apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hp.le k))
        rw [mul_add]
        exact (add_le_add (a w t R hr hw he) (b w t R hr hw he)).trans
          (le_mul_of_one_le_left (add_nonneg hA hB) hr)
      apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hp.le k))
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have h₁ := mul_le_mul_of_nonneg_left (c i w (t+π/2) R hr hw he) (abs_nonneg (w i))
      have h₂ := mul_le_mul_of_nonneg_right (hw i) (hC i)
      linarith only [h₁,h₂]
    rw [abs_mul,abs_of_nonneg hd] at hs
    apply le_of_mul_le_mul_left _ hp
    have h₁ := mul_le_mul_of_nonneg_right he
      (mul_nonneg (pow_nonneg hp.le k) (abs_nonneg (amp Ω (u j) φ w t)))
    change R^2 * _ ≤ 2 * D * _ at h₁
    rw [pow_succ]
    linarith only [h₁,hs]

end Henrot.Wave
#print axioms Henrot.Wave.transfer
#print axioms Henrot.Wave.decay
end
