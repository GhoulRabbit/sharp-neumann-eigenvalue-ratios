import SmoothVectors

/-! Uniqueness of weak gradients on rounded domains from compact
tests and metric differentiation. The tests approximate the complement
of a closed ball for the product metric, including its boundary exactly. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {f w : Point n → ℝ}

def outerBall (x : Point n) (r : ℝ) (y : Point n) : ℝ :=
  ∑ i, smoothTransition ((y i - x i)^2 - r^2)

theorem outerBall_smooth (x : Point n) (r : ℝ) : ContDiff ℝ ∞ (outerBall x r) := by
  apply ContDiff.sum
  intro i _
  exact smoothTransition.contDiff.comp
    ((((contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const).pow 2).sub contDiff_const)

theorem outerBall_pos (x : Point n) {r : ℝ} (hr : 0 < r) :
    {y | 0 < outerBall x r y} = (closedBall x r)ᶜ := by
  ext y
  rw [Set.mem_ofPred_eq,mem_compl_iff,mem_closedBall,dist_pi_le_iff hr.le]
  constructor
  · intro h hy
    apply h.ne'
    apply Finset.sum_eq_zero
    intro i _
    apply smoothTransition.zero_of_nonpos
    exact sub_nonpos.mpr (sq_le_sq.mpr (by
      rw [abs_of_pos hr,←Real.dist_eq]
      exact hy i))
  · intro h
    push Not at h
    obtain ⟨i,hi⟩ := h
    have h₁ : r^2 < (y i-x i)^2 := by
      rw [←not_le,sq_le_sq,abs_of_pos hr,←Real.dist_eq]
      exact not_le.mpr hi
    exact lt_of_lt_of_le (smoothTransition.pos_of_pos (sub_pos.mpr h₁))
      (Finset.single_le_sum (f := fun j => smoothTransition ((y j-x j)^2-r^2))
        (fun _ _ => smoothTransition.nonneg _) (Finset.mem_univ i))

variable (b : Rounded Ω) (hw : MemLp w 2 (volume.restrict Ω))
    (ht : ∀ φ, test Ω φ → (∫ y in Ω, w y * φ y) = 0)
include b hw ht

theorem vanishing_smooth (hf : ContDiff ℝ ∞ f) : (∫ y in Ω, f y * w y) = 0 := by
  have hi : Integrable (fun y => f y * w y) (volume.restrict Ω) :=
    (cont_memL2 b.domain.2.2.1 hf.continuous).integrable_mul hw
  have hm : Measurable (fun y => 1-b.F y) := (continuous_const.sub b.smooth.continuous).measurable
  have hs : ∀ᵐ y ∂volume.restrict Ω, 0 < 1-b.F y := by
    filter_upwards [ae_restrict_mem b.domain.2.1.measurableSet] with y hy
    rw [b.set] at hy
    exact sub_pos.mpr hy
  apply tendsto_nhds_unique (smoothGate.weighted_limit hm hs hi)
  apply tendsto_const_nhds.congr
  intro m
  have h := b.wall_test m
  have hφ : test Ω (fun y => gateFun m (1-b.F y) * f y) :=
    ⟨h.1.mul hf,h.2.1.mul_right,tsupport_mul_subset_left.trans h.2.2⟩
  rw [←ht _ hφ]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change w y * (gateFun m (1-b.F y) * f y) = gateFun m (1-b.F y) * (f y * w y)
    ring

theorem weak_zero : w =ᵐ[volume.restrict Ω] 0 := by
  let μ := volume.restrict Ω
  let : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact b.domain.2.2.1.measure_lt_top⟩
  have hi : Integrable w μ := hw.integrable (by norm_num)
  have h₀ : (∫ y, w y ∂μ) = 0 := by
    simpa only [one_mul] using vanishing_smooth b hw ht
      (contDiff_const (c := (1:ℝ)))
  have h₁ (x : Point n) (r : ℝ) (hr : 0 < r) : (∫ y in closedBall x r, w y ∂μ) = 0 := by
    have he := switched hi (outerBall_smooth x r).continuous.measurable
    rw [outerBall_pos x hr] at he
    have hh : (∫ y in (closedBall x r)ᶜ, w y ∂μ) = 0 := by
      apply tendsto_nhds_unique he
      exact tendsto_const_nhds.congr fun m =>
        (vanishing_smooth b hw ht ((mask_smooth m).comp (outerBall_smooth x r))).symm
    have h := integral_add_compl (μ := μ) measurableSet_closedBall hi (s := closedBall x r)
    rw [hh,h₀,add_zero] at h
    exact h
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average hi.locallyIntegrable] with x hx
  apply tendsto_nhds_unique (hx.comp (Besicovitch.tendsto_filterAt μ x))
  refine tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun r hr => ?_)
  rw [Function.comp_apply,setAverage_eq,h₁ x r hr,smul_zero]
  rfl

omit hw ht in
theorem weak_unique {g q : Point n → Point n}
    (hg : IsH1 Ω f g) (hq : IsH1 Ω w q) (he : f =ᵐ[volume.restrict Ω] w) (i : Fin n) :
    (fun x => g x i) =ᵐ[volume.restrict Ω] fun x => q x i := by
  have hv : MemLp (fun x => g x i - q x i) 2 (volume.restrict Ω) :=
    (hg.2.1 i).sub (hq.2.1 i)
  have hz : (fun x => g x i - q x i) =ᵐ[volume.restrict Ω] 0 := by
    apply weak_zero b hv
    intro φ hφ
    have h₀ := cont_memL2 b.domain.2.2.1 hφ.1.continuous
    have h₁ : Integrable (fun x => g x i*φ x) (volume.restrict Ω) := (hg.2.1 i).integrable_mul h₀
    have h₂ : Integrable (fun x => q x i*φ x) (volume.restrict Ω) := (hq.2.1 i).integrable_mul h₀
    simp only [sub_mul]
    rw [integral_sub h₁ h₂,sub_eq_zero,←neg_inj,←hg.2.2 φ hφ i,←hq.2.2 φ hφ i]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  exact hz.mono fun _ h => sub_eq_zero.mp h

end Henrot
#print axioms Henrot.weak_zero
#print axioms Henrot.weak_unique
end

/-! Local qualitative regularity suffices. A finite sequence of smooth
cutoff replacements glues local representatives on the closure. Weak
gradient uniqueness then identifies the ordinary derivatives. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {f : Point n → ℝ}

/-- The scalar function has a smooth representative near each point
of the closure. The neighborhoods may be different at every point. -/
def SmoothNear (Ω : Set (Point n)) (f : Point n → ℝ) : Prop :=
  ∀ x ∈ closure Ω, ∃ V : Set (Point n), IsOpen V ∧ x ∈ V ∧
    ∃ g : Point n → ℝ, ContDiffOn ℝ ∞ g V ∧
      ∀ᵐ y ∂volume.restrict Ω, y ∈ V → f y = g y

theorem glue_values (ho : IsDomain Ω) (h : SmoothNear Ω f) :
    ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧ f =ᵐ[volume.restrict Ω] u := by
  classical
  choose V hV hv g hg he using fun x : ↥(closure Ω) => h x x.property
  choose r hr hr' using fun x =>
    nhds_basis_closedBall.mem_iff.mp ((hV x).mem_nhds (hv x))
  let b := fun x : ↥(closure Ω) =>
    (⟨r x/2,r x,half_pos (hr x),half_lt_self (hr x)⟩ : ContDiffBump x.val)
  let U := fun x : ↥(closure Ω) => ball x.val (b x).rIn
  have h₁ (x : ↥(closure Ω)) : tsupport (b x) ⊆ V x := by
    rw [(b x).tsupport_eq]
    exact hr' x
  have h₂ (x : ↥(closure Ω)) : ContDiff ℝ ∞ (fun y => b x y * g x y) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ V x
    · exact (b x).contDiff.contDiffAt.mul ((hg x).contDiffAt ((hV x).mem_nhds hy))
    have h₀ : y ∈ (tsupport (b x))ᶜ := fun hh => hy (h₁ x hh)
    apply (contDiff_const (c := (0:ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (b x)).isOpen_compl.eventually_mem h₀] with z hz
    rw [show b x z = 0 from Classical.byContradiction fun hn => hz (subset_tsupport _ hn),zero_mul]
  have h₃ : closure Ω ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_ball_self (b ⟨x,hx⟩).rIn_pos⟩
  obtain ⟨s,hs⟩ := ho.2.2.1.isCompact_closure.elim_finite_subcover U (fun _ => isOpen_ball) h₃
  have step (t : Finset (↥(closure Ω))) : ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᵐ y ∂volume.restrict Ω, (∃ x ∈ t, y ∈ U x) → f y = u y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,contDiff_const,Eventually.of_forall fun _ => by simp⟩
    | @insert x t _ ih =>
      obtain ⟨u,hu,heq⟩ := ih
      refine ⟨fun y => b x y * g x y + (1-b x y) * u y,
        (h₂ x).add ((contDiff_const.sub (b x).contDiff).mul hu),?_⟩
      filter_upwards [he x,heq] with y hy hy'
      have ha : b x y * g x y = b x y * f y := by
        by_cases hby : b x y = 0
        · rw [hby,zero_mul,zero_mul]
        rw [hy (h₁ x (subset_tsupport _ hby))]
      rintro ⟨z,hz,hzy⟩
      rw [ha]
      rcases Finset.mem_insert.mp hz with rfl|hzt
      · rw [(b z).one_of_mem_closedBall (ball_subset_closedBall hzy)]
        ring
      rw [←hy' ⟨z,hzt,hzy⟩]
      ring
  obtain ⟨u,hu,heq⟩ := step s
  refine ⟨u,hu,?_⟩
  filter_upwards [heq,ae_restrict_mem ho.2.1.measurableSet] with y hy hy'
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (subset_closure hy'))
  obtain ⟨hxs,hxy⟩ := mem_iUnion.mp hx
  exact hy ⟨x,hxs,hxy⟩

namespace Graph

variable (ho : IsDomain Ω)

def LocalValues : Prop :=
  ∀ q : ℕ → center ho, (∀ j, Shift ho (q (j+1)) (q j)) →
    SmoothNear Ω (view ho (q 0))

theorem smooth_vectors (b : Rounded Ω) (d : LocalValues b.domain) : SmoothVectors b.domain := by
  intro q hq
  obtain ⟨u,hu,he⟩ := glue_values b.domain (d q hq)
  have hg := restriction_H1 b.domain.2.2.1 (hu.differentiable (by simp))
    (hu.continuous_fderiv (by simp))
  exact ⟨u,hu,he,weak_unique b (decode b.domain (q 0)).1 hg he⟩

end Graph

def LocalRegularity (n : ℕ) : Prop :=
  ∀ (U : Set (Point n)) (b : Rounded U), 0 < n → Graph.LocalValues b.domain

theorem henrot_of_local_regularity {k : ℕ} (hn : 0 < n) (h : LocalRegularity n)
    (ho : IsDomain Ω) (hk : 0 < k) : HenrotBound Ω k :=
  henrot_of_smooth_vectors hn (fun U b hn' => Graph.smooth_vectors b (h U b hn')) ho hk

end Henrot
#print axioms Henrot.glue_values
#print axioms Henrot.Graph.smooth_vectors
#print axioms Henrot.henrot_of_local_regularity
end
