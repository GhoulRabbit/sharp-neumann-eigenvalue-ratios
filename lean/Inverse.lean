import Spectrum

/-! Fourier inversion against a smooth compact test. We use the
pointwise inversion theorem only for that test. -/
noncomputable section
namespace Henrot.Wave
open Real Set Filter Topology MeasureTheory
open scoped FourierTransform ContDiff InnerProductSpace
variable {n : ℕ} {Ω : Set (Point n)} {φ : Point n → ℝ} {u : ℕ → Point n → ℝ}

theorem moments (ho : IsDomain Ω) (d : Series Ω u) (h : test Ω φ) (j k : ℕ) :
    Integrable (fun w : Space n => ‖w‖^k * ‖𝓕 (signal Ω (u j) φ) w‖) := by
  let N := Module.finrank ℝ (Space n) + 1
  have hN : (Module.finrank ℝ (Space n) : ℝ) < (N:ℝ) := by
    unfold N
    exact_mod_cast Nat.lt_succ_self _
  obtain ⟨C,_,hC⟩ := rapid ho d h j (N+k)
  have hc : Continuous (𝓕 (signal Ω (u j) φ)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Space n))
      Real.continuous_fourierChar continuous_inner (signal_int ho d h j)
  apply ((integrable_one_add_norm (μ := volume) hN).const_mul C).mono'
    (((continuous_norm.pow _).mul hc.norm).aestronglyMeasurable)
  apply Eventually.of_forall
  intro w
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),
    Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he := hC w
  rw [pow_add] at he
  apply le_trans _ he
  rw [mul_comm _ ((1 + ‖w‖)^N),mul_assoc]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

theorem spectrum_int (ho : IsDomain Ω) (d : Series Ω u) (h : test Ω φ) (j : ℕ) :
    Integrable (𝓕 (signal Ω (u j) φ)) := by
  have hc : Continuous (𝓕 (signal Ω (u j) φ)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Space n))
      Real.continuous_fourierChar continuous_inner (signal_int ho d h j)
  exact (integrable_norm_iff hc.aestronglyMeasurable).mp
    (by simpa only [pow_zero,one_mul] using moments ho d h j 0)

def inverse (f : Space n → ℂ) (x : Point n) : ℝ :=
  (𝓕⁻ (𝓕 f) ((chart n).symm x)).re

theorem inverse_smooth (ho : IsDomain Ω) (d : Series Ω u) (h : test Ω φ) (j : ℕ) :
    ContDiff ℝ ∞ (inverse (signal Ω (u j) φ)) := by
  have hs : ContDiff ℝ ∞ (𝓕 (𝓕 (signal Ω (u j) φ))) :=
    Real.contDiff_fourierIntegral (N := ⊤) fun k _ => moments ho d h j k
  have he : inverse (signal Ω (u j) φ) =
      Complex.reCLM ∘ (𝓕 (𝓕 (signal Ω (u j) φ))) ∘ (fun x => -(chart n).symm x) := by
    funext x
    rw [inverse,Real.fourierIntegralInv_eq_fourierIntegral_neg]
    rfl
  rw [he]
  exact Complex.reCLM.contDiff.comp (hs.comp (chart n).symm.contDiff.neg)

theorem test_pair {f g : Space n → ℂ} (hf : Integrable f) (hf' : Integrable (𝓕 f))
    (hg : Integrable g) (hg' : Integrable (𝓕 g)) (hc : Continuous g) :
    (∫ x, 𝓕⁻ (𝓕 f) x * g x) = ∫ x, f x * g x := by
  have h₁ : (∫ x, 𝓕⁻ (𝓕 f) x * g x) = ∫ x, 𝓕 f x * 𝓕⁻ g x := by
    have he : (-innerₗ (Space n)).flip = -innerₗ (Space n) := by
      ext x y
      exact congrArg Neg.neg (real_inner_comm x y)
    have hL : Continuous (fun p : Space n × Space n => (-innerₗ (Space n)) p.1 p.2) :=
      continuous_inner.neg
    have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := -innerₗ (Space n)) Real.continuous_fourierChar hL hf' hg
    rw [he] at hh
    exact hh
  have hi : Integrable (𝓕⁻ g) := by
    rw [show 𝓕⁻ g = (𝓕 g) ∘ Neg.neg from funext fun x =>
      Real.fourierIntegralInv_eq_fourierIntegral_neg g x]
    exact ((Measure.measurePreserving_neg volume).integrable_comp hg'.1).mpr hg'
  have h₂ : (∫ x, 𝓕 f x * 𝓕⁻ g x) = ∫ x, f x * 𝓕 (𝓕⁻ g) x := by
    have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ (Space n)) Real.continuous_fourierChar continuous_inner hf hi
    rw [flip_innerₗ] at hh
    exact hh
  rw [h₁,h₂,Real.fourierIntegralInv_comm,hc.fourier_inversion hg hg']

end Henrot.Wave
#print axioms Henrot.Wave.moments
#print axioms Henrot.Wave.inverse_smooth
#print axioms Henrot.Wave.test_pair
end
