import ToneBounds
import ExtraInversion
import ExtraDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Rapid decay of the localized Fourier transform. The change to
EuclideanSpace preserves the product volume used in the variational
definition. -/
noncomputable section
namespace Henrot.Wave
open Real Set Filter Topology MeasureTheory
open scoped FourierTransform ContDiff InnerProductSpace
variable {n : ℕ} {Ω : Set (Point n)} {φ : Point n → ℝ} {u : ℕ → Point n → ℝ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev coords (n : ℕ) : Space n ≃ᵐ Point n := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
abbrev chart (n : ℕ) : Space n ≃L[ℝ] Point n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

def signal (Ω : Set (Point n)) (f φ : Point n → ℝ) (v : Space n) : ℂ :=
  Ω.indicator (fun x => ((f x * φ x:ℝ):ℂ)) (coords n v)

def freq (w : Space n) : Point n := fun i => -2 * π * w i

theorem frequency_phase (w v : Space n) :
    -2 * π * ⟪v,w⟫_ℝ = phase (freq w) (coords n v) := by
  rw [phase_apply,PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply,conj_trivial]
  change -2 * π * (w i*v i) = -2 * π * w i * v i
  ring

theorem frequency_bound (w : Space n) :
    (1 + 2 * π * ‖w‖)^2 ≤ 2*(1+∑ i, freq w i ^ 2) := by
  have he : (∑ i, freq w i ^ 2) = (2 * π * ‖w‖)^2 := by
    simp only [freq,mul_pow,neg_sq,←Finset.mul_sum,PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs,sq_abs]
  rw [he]
  nlinarith only [sq_nonneg (1 - 2 * π * ‖w‖)]

theorem frequency_le (w : Space n) (i : Fin n) : |freq w i| ≤ 1 + 2 * π * ‖w‖ := by
  have hh := PiLp.norm_apply_le w i
  rw [Real.norm_eq_abs] at hh
  rw [freq,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * π)).trans
    (le_add_of_nonneg_left zero_le_one)

variable (ho : IsDomain Ω) (d : Series Ω u) (h : test Ω φ)
include ho d h

theorem signal_int (j : ℕ) : Integrable (signal Ω (u j) φ) := by
  have hi : Integrable (fun x => u j x*φ x) (volume.restrict Ω) :=
    (d.1 j).integrable_mul (cont_memL2 ho.2.2.1 h.1.continuous)
  have hi' : IntegrableOn (fun x => ((u j x*φ x:ℝ):ℂ)) Ω := hi.ofReal
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  exact (he.integrable_comp_emb (coords n).measurableEmbedding).mpr
    (integrable_indicator_iff ho.2.1.measurableSet |>.mpr hi')

theorem transform (j : ℕ) (w : Space n) :
    𝓕 (signal Ω (u j) φ) w = (amp Ω (u j) φ (freq w) 0 : ℂ) -
      (amp Ω (u j) φ (freq w) (π/2) : ℂ)*Complex.I := by
  let a := fun t x => u j x * (φ x * tone (freq w) t x)
  let b := fun x => (a 0 x : ℂ) - (a (π/2) x : ℂ)*Complex.I
  have h₁ : Integrable (fun x => (a 0 x : ℂ)) (volume.restrict Ω) :=
    (amp_int ho d h j _ _).ofReal
  have h₂ : Integrable (fun x => (a (π/2) x : ℂ)) (volume.restrict Ω) :=
    (amp_int ho d h j _ _).ofReal
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [Real.fourier_eq']
  calc
    _ = ∫ v : Space n, Ω.indicator b (coords n v) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      dsimp only
      rw [frequency_phase,signal,smul_eq_mul]
      by_cases hv : coords n v ∈ Ω
      · rw [indicator_of_mem hv,indicator_of_mem hv]
        unfold b a tone
        rw [add_zero,Real.cos_add_pi_div_two]
        apply Complex.ext <;>
          simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
            Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im,Complex.I_re,Complex.I_im] <;> ring
      rw [indicator_of_notMem hv,indicator_of_notMem hv,mul_zero]
    _ = ∫ x in Ω, b x := (he.integral_comp' (Ω.indicator b)).trans
      (integral_indicator ho.2.1.measurableSet)
    _ = _ := by
      unfold b
      rw [integral_sub h₁ (h₂.mul_const _),integral_mul_const,integral_complex_ofReal,
        integral_complex_ofReal]
      rfl

theorem rapid (j k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : Space n, (1 + ‖w‖)^k * ‖𝓕 (signal Ω (u j) φ) w‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := decay ho d k j φ h
  refine ⟨C+C,add_nonneg hC hC,fun w => ?_⟩
  let R := 1 + 2*π*‖w‖
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hi : 1 + ‖w‖ ≤ R := by
    unfold R
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hi k) (norm_nonneg _))
  rw [transform ho d h]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by unfold R; positivity))
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_add]
  exact add_le_add (hb (freq w) 0 R hr (frequency_le w) (frequency_bound w))
    (hb (freq w) (π/2) R hr (frequency_le w) (frequency_bound w))

end Henrot.Wave
#print axioms Henrot.Wave.transform
#print axioms Henrot.Wave.rapid
end
