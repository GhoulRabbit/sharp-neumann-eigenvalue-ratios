import FlowBlocks

/-! Compact testing for functions smooth only in the interior. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U : Set (Point n)} {f φ : Point n → ℝ}

theorem D_on (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (D 1 i f) U :=
  fun _ hy => (D_smooth 1 i (hf.contDiffAt (ho.mem_nhds hy))).contDiffWithinAt

theorem truncated (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hφ : test U φ) :
    ContDiff ℝ ∞ (fun y => f y * φ y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ U
  · exact (hf.contDiffAt (ho.mem_nhds hy)).mul hφ.1.contDiffAt
  have h₀ : y ∈ (tsupport φ)ᶜ := fun h => hy (hφ.2.2 h)
  apply (contDiff_const (c := (0:ℝ))).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.eventually_mem h₀] with z hz
  rw [show φ z = 0 from Classical.byContradiction fun hn => hz (subset_tsupport _ hn),mul_zero]

theorem core_gate (b : Rounded U) (hφ : test U φ) :
    ∃ m : ℕ, ∀ y ∈ tsupport φ, ∀ᶠ z in 𝓝 y, gateFun m (1-b.F z) = 1 := by
  by_cases ht : (tsupport φ).Nonempty
  · obtain ⟨p,hp,hmin⟩ := (show IsCompact (tsupport φ) from hφ.2.1).exists_isMinOn ht
      (show Continuous (fun y => 1-b.F y) from continuous_const.sub b.smooth.continuous).continuousOn
    have h₀ : 0 < 1-b.F p := by
      have hu := hφ.2.2 hp
      rw [b.set] at hu
      exact sub_pos.mpr hu
    obtain ⟨m,hm⟩ := (dilation (u := 2) h₀).exists
    refine ⟨m,fun y hy => ?_⟩
    have hy' : 2 < ((m:ℝ)+1)*(1-b.F y) :=
      hm.trans_le (mul_le_mul_of_nonneg_left (hmin hy) (by positivity))
    have hc : Continuous (fun z => ((m:ℝ)+1)*(1-b.F z)) :=
      continuous_const.mul (continuous_const.sub b.smooth.continuous)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hy')] with z hz
    exact gate_full m (le_of_lt hz)
  exact ⟨0,fun y hy => (ht ⟨y,hy⟩).elim⟩

theorem core_extend (b : Rounded U) (hf : ContDiffOn ℝ ∞ f U) (hφ : test U φ) :
    ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧ ∀ y ∈ tsupport φ, u =ᶠ[𝓝 y] f := by
  obtain ⟨m,hm⟩ := core_gate b hφ
  refine ⟨_,truncated b.domain.2.1 hf (b.wall_test m),fun y hy => ?_⟩
  filter_upwards [hm y hy] with z hz
  rw [hz,mul_one]

theorem derivative_test (b : Rounded U) (hf : ContDiffOn ℝ ∞ f U) (hφ : test U φ)
    (i : Fin n) : (∫ y in U, f y * D 1 i φ y) = -(∫ y in U, D 1 i f y * φ y) := by
  obtain ⟨u,hu,he⟩ := core_extend b hf hφ
  have h := interior_ibp (hu.differentiable (by simp)) (hu.continuous_fderiv (by simp)) hφ (axis 1 i)
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change f y * D 1 i φ y = u y * D 1 i φ y
    by_cases hy : D 1 i φ y = 0
    · simp only [hy,mul_zero]
    rw [(he y (Wave.D_support i (subset_tsupport _ hy))).eq_of_nhds]
  · congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change D 1 i u y * φ y = D 1 i f y * φ y
    by_cases hy : φ y = 0
    · simp only [hy,mul_zero]
    rw [D_congr 1 i (he y (subset_tsupport _ hy))]

structure Classic (U : Set (Point n)) (f : Point n → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f U
  value : MemLp f 2 (volume.restrict U)
  slope : ∀ i, MemLp (D 1 i f) 2 (volume.restrict U)

theorem Classic.weak (b : Rounded U) (h : Classic U f) :
    IsH1 U f (fun y i => D 1 i f y) := by
  refine ⟨h.value,h.slope,fun ψ hψ i => ?_⟩
  simpa only [D,axis,one_smul] using derivative_test b h.smooth hψ i

end Henrot.Slide
#print axioms Henrot.Slide.Classic.weak
end
