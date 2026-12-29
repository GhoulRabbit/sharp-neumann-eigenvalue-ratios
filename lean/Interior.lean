import Inverse

/-! The interior smooth representative follows from Fourier decay
and inversion in the sense of compact tests. -/
noncomputable section
namespace Henrot.Wave
open Real Set Filter Topology MeasureTheory Metric
open scoped FourierTransform ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {φ ψ : Point n → ℝ} {u : ℕ → Point n → ℝ}

theorem aux_test (h : test Ω ψ) : Continuous (signal Ω (fun _ => 1) ψ) := by
  have he : signal Ω (fun _ => 1) ψ = fun v => (ψ (chart n v) : ℂ) := by
    funext v
    by_cases hv : coords n v ∈ Ω
    · rw [signal,indicator_of_mem hv,one_mul];rfl
    have hz : ψ (coords n v) = 0 := Classical.byContradiction fun hn =>
      hv (h.2.2 (subset_tsupport _ hn))
    change signal Ω (fun _ => 1) ψ v = (ψ (coords n v) : ℂ)
    rw [signal,indicator_of_notMem hv,hz,Complex.ofReal_zero]
  rw [he]
  exact Complex.continuous_ofReal.comp (h.1.continuous.comp (chart n).continuous)

variable (b : Rounded Ω)

include b in
theorem pair_change (F : Space n → ℂ) (ψ : Point n → ℝ) :
    (∫ v, F v * signal Ω (fun _ => 1) ψ v) =
      ∫ x in Ω, F ((chart n).symm x) * (ψ x:ℂ) := by
  let G := fun x => F ((coords n).symm x) * (ψ x:ℂ)
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  calc
    _ = ∫ v : Space n, Ω.indicator G (coords n v) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      dsimp only
      by_cases hv : coords n v ∈ Ω
      · rw [signal,indicator_of_mem hv,indicator_of_mem hv,one_mul]
        unfold G
        rw [MeasurableEquiv.symm_apply_apply]
      rw [signal,indicator_of_notMem hv,indicator_of_notMem hv,mul_zero]
    _ = _ := (he.integral_comp' (Ω.indicator G)).trans
      (integral_indicator b.domain.2.1.measurableSet)

variable (d : Series Ω u) (h : test Ω φ)
include b d h

theorem reconstruction (j : ℕ) (hp : test Ω ψ) :
    (∫ x in Ω, inverse (signal Ω (u j) φ) x * ψ x) =
      ∫ x in Ω, u j x * φ x * ψ x := by
  let f := signal Ω (u j) φ
  have hf := signal_int b.domain d h j
  have he := spectrum_int b.domain d h j
  have hc : Continuous (𝓕⁻ (𝓕 f)) := by
    rw [show 𝓕⁻ (𝓕 f) = (𝓕 (𝓕 f)) ∘ Neg.neg from funext fun x =>
      Real.fourierInv_eq_fourier_neg _ x]
    have hh : Continuous (𝓕 (𝓕 f)) :=
      VectorFourier.fourierIntegral_continuous (L := innerₗ (Space n))
        Real.continuous_fourierChar continuous_inner he
    exact hh.comp continuous_neg
  have hi : IntegrableOn (fun x => 𝓕⁻ (𝓕 f) ((chart n).symm x) * (ψ x:ℂ)) Ω :=
    ((((hc.comp (chart n).symm.continuous).mul
      (Complex.continuous_ofReal.comp hp.1.continuous)).continuousOn).integrableOn_compact
        b.domain.2.2.1.isCompact_closure).mono_set subset_closure
  have hv := test_pair hf he (signal_int b.domain (const_series b.domain) hp 0)
    (spectrum_int b.domain (const_series b.domain) hp 0) (aux_test hp)
  rw [pair_change b,pair_change b] at hv
  have hs : (∫ x in Ω, 𝓕⁻ (𝓕 f) ((chart n).symm x) * (ψ x:ℂ)) =
      (((∫ x in Ω, u j x * φ x * ψ x):ℝ):ℂ) := by
    apply hv.trans
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem b.domain.2.1.measurableSet] with x hx
    change signal Ω (u j) φ ((coords n).symm x) * (ψ x:ℂ) = _
    rw [signal,MeasurableEquiv.apply_symm_apply,indicator_of_mem hx]
    simp only [Complex.ofReal_mul]
  have hi' : Integrable
      (fun x => 𝓕⁻ (𝓕 f) ((chart n).symm x) * (ψ x:ℂ)) (volume.restrict Ω) := hi
  have hr := Complex.reCLM.integral_comp_comm hi'
  rw [hs] at hr
  simpa only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,inverse,f] using hr

theorem localized (j : ℕ) :
    (fun x => u j x * φ x) =ᵐ[volume.restrict Ω] inverse (signal Ω (u j) φ) := by
  let f := inverse (signal Ω (u j) φ)
  have hp : MemLp (fun x => u j x * φ x) 2 (volume.restrict Ω) := by
    obtain ⟨C,hC⟩ := b.domain.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      h.1.continuous.continuousOn
    apply ((d.1 j).const_mul C).mono
      ((d.1 j).aestronglyMeasurable.mul h.1.continuous.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem b.domain.2.1.measurableSet] with x hx
    rw [Pi.mul_apply,norm_mul,norm_mul,mul_comm ‖C‖]
    exact mul_le_mul_of_nonneg_left ((hC x (subset_closure hx)).trans (Real.le_norm_self C))
      (norm_nonneg _)
  have hq : MemLp f 2 (volume.restrict Ω) :=
    cont_memL2 b.domain.2.2.1 (inverse_smooth b.domain d h j).continuous
  have hz : (fun x => u j x * φ x - f x) =ᵐ[volume.restrict Ω] 0 := by
    apply weak_zero b (hp.sub hq)
    intro ψ hψ
    have hr := cont_memL2 b.domain.2.2.1 hψ.1.continuous
    have hi : Integrable (fun x => u j x * φ x * ψ x) (volume.restrict Ω) := hp.integrable_mul hr
    have hi' : Integrable (fun x => f x * ψ x) (volume.restrict Ω) := hq.integrable_mul hr
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub hi hi',sub_eq_zero]
    exact (reconstruction b d h j hψ).symm
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

omit h in
theorem interior (j : ℕ) (x : Point n) (hx : x ∈ Ω) :
    ∃ V : Set (Point n), IsOpen V ∧ x ∈ V ∧
      ∃ g : Point n → ℝ, ContDiffOn ℝ ∞ g V ∧
        ∀ᵐ y ∂volume.restrict Ω, y ∈ V → u j y = g y := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (b.domain.2.1.mem_nhds hx)
  let B : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hB : test Ω B := ⟨B.contDiff,B.hasCompactSupport,by rw [B.tsupport_eq];exact hs⟩
  refine ⟨ball x B.rIn,isOpen_ball,mem_ball_self B.rIn_pos,_,
    (inverse_smooth b.domain d hB j).contDiffOn,?_⟩
  filter_upwards [localized b d hB j] with y hy hy'
  simpa only [B.one_of_mem_closedBall (ball_subset_closedBall hy'),mul_one] using hy

end Henrot.Wave
#print axioms Henrot.Wave.reconstruction
#print axioms Henrot.Wave.localized
#print axioms Henrot.Wave.interior
end
