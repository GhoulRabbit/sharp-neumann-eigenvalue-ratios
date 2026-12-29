import BoundaryAndSlabs
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Distributional reduction allowing an atom at zero. The gradient
pushforward is unchanged. The omitted mass only strengthens the lower
bound for the squared norms of all trial functions. -/
noncomputable section
namespace Henrot
open Set MeasureTheory Real Filter
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {c : ℝ}

def GradientLaw (P : Profile) (u : Point n → ℝ) (Ω : Set (Point n)) (c : ℝ) :=
  ∀ h : ℝ → ℝ, Continuous h →
    (∫ x in Ω, h (u x) * ∑ i, (Henrot.gradient u x i)^2) =
      c * ∫ s in P.a..P.b, h s * P.p s

structure BulkLaw (Ω : Set (Point n)) (u : Point n → ℝ) (r : ℝ → ℝ) (a b : ℝ) : Prop where
  ab : a < b
  low : ∀ x ∈ Ioo a b, ∃ y ∈ Ω, u y < x
  high : ∀ x ∈ Ioo a b, ∃ y ∈ Ω, x < u y
  nonneg : ∀ x, 0 ≤ r x
  integrable : Integrable r
  lower : ∀ h : ℝ → ℝ, Continuous h → (∀ x, 0 ≤ h x) →
    (∫ y in a..b, h y * r y) ≤ ∫ x in Ω, h (u x)
  law : ∀ h : ℝ → ℝ, Continuous h → h 0 = 0 →
    (∫ x in Ω, h (u x)) = ∫ y in a..b, h y * r y

namespace BulkLaw
variable {r : ℝ → ℝ} {a b : ℝ} (d : BulkLaw Ω u r a b) (e : Eigen Ω u c)
include d
theorem product_int {f : ℝ → ℝ} (hf : Continuous f) (x y : ℝ) :
    IntervalIntegrable (fun s => f s * r s) volume x y :=
  d.integrable.intervalIntegrable.continuousOn_mul hf.continuousOn

theorem tail_cont : Continuous (tail r b) := by
  have h := intervalIntegral.continuous_primitive (d.product_int continuous_id) b
  simp only [id_eq] at h
  change Continuous (fun x => ∫ s in x..b, s * r s)
  simpa only [← intervalIntegral.integral_symm] using! h.fun_neg

include e
theorem centered : (∫ x in a..b, x * r x) = 0 :=
  (d.law id continuous_id rfl).symm.trans e.centered

theorem positive_test {f : ℝ → ℝ} (hf : Continuous f)
    (hz : f 0 = 0) (hn : ∀ x, 0 ≤ f x) (hp : ∃ x ∈ Ω, 0 < f (u x)) :
    0 < ∫ s in a..b, f s * r s := by
  rw [← d.law f hf hz]
  have hc : Continuous (fun y => f (u y)) := hf.comp e.smooth.continuous
  have hi : IntegrableOn (fun y => f (u y)) Ω :=
    (hc.continuousOn.integrableOn_compact e.domain.2.2.1.isCompact_closure).mono_set subset_closure
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun y => hn (u y))) hi]
  obtain ⟨x,hx,hpos⟩ := hp
  exact (hc.isOpen_support.inter e.domain.2.1).measure_pos volume ⟨x,hpos.ne',hx⟩

theorem tail_pos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < tail r b x := by
  rcases le_total 0 x with hx₀|hx₀
  · let f := fun s => max (s-x) 0
    have cf : Continuous f := (continuous_id.sub continuous_const).max continuous_const
    obtain ⟨y,hy,hy'⟩ := d.high x hx
    have hf := d.positive_test e cf (by unfold f; rw [max_eq_right (by linarith)])
      (fun _ => le_max_right _ _)
      ⟨y,hy,(sub_pos.mpr hy').trans_le (le_max_left _ _)⟩
    have h₁ : (∫ t in a..x, f t*r t) = 0 := by
      have h : (∫ t in a..x, f t*r t) = ∫ _t in a..x, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx.1.le]
        intro t ht
        simp only [f,max_eq_right (sub_nonpos.mpr ht.2),zero_mul]
      simpa using h
    rw [← intervalIntegral.integral_add_adjacent_intervals (d.product_int cf a x)
      (d.product_int cf x b),h₁,zero_add] at hf
    exact hf.trans_le (intervalIntegral.integral_mono_on hx.2.le (d.product_int cf x b)
      (d.product_int continuous_id x b) (fun t ht => mul_le_mul_of_nonneg_right
        (max_le (sub_le_self _ hx₀) (hx₀.trans ht.1)) (d.nonneg _)))
  · let f := fun s => max (x-s) 0
    have cf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
    obtain ⟨y,hy,hy'⟩ := d.low x hx
    have hf := d.positive_test e cf (by unfold f; rw [max_eq_right (by linarith)])
      (fun _ => le_max_right _ _)
      ⟨y,hy,(sub_pos.mpr hy').trans_le (le_max_left _ _)⟩
    have h₂ : (∫ t in x..b, f t*r t) = 0 := by
      have h : (∫ t in x..b, f t*r t) = ∫ _t in x..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx.2.le]
        intro t ht
        simp only [f,max_eq_right (sub_nonpos.mpr ht.1),zero_mul]
      simpa using h
    rw [← intervalIntegral.integral_add_adjacent_intervals (d.product_int cf a x)
      (d.product_int cf x b),h₂,add_zero] at hf
    have hl : 0 < ∫ t in a..x, (-t)*r t := by
      apply hf.trans_le
      apply intervalIntegral.integral_mono_on hx.1.le (d.product_int cf a x)
        (d.product_int continuous_id.neg a x)
      intro t ht
      apply mul_le_mul_of_nonneg_right _ (d.nonneg t)
      exact max_le (by change x - t ≤ -t; linarith only [hx₀]) (neg_nonneg.mpr (ht.2.trans hx₀))
    simp_rw [neg_mul] at hl
    rw [intervalIntegral.integral_neg] at hl
    have hw := intervalIntegral.integral_add_adjacent_intervals
      (d.product_int continuous_id a x) (d.product_int continuous_id x b)
    simp only [id_eq] at hw
    rw [d.centered e] at hw
    unfold tail
    linarith only [hl,hw]

theorem tail_norm : (∫ x in a..b, tail r b x) = 1 := by
  have h := weak_tail (p := tail r b) (l := id) (d := fun _ => 1) d.ab.le
    (d.product_int continuous_id a b) (d.centered e) (fun _ _ => rfl)
    continuous_id.continuousOn (fun x _ => hasDerivAt_id x) intervalIntegrable_const
  have h₂ := (d.law (fun x => x^2) (continuous_id.pow 2) (by norm_num)).symm.trans e.norm
  simp only [id_eq,mul_one] at h
  have he (x : ℝ) : x*r x*x = x^2*r x := by ring
  simp_rw [he] at h
  exact h.symm.trans h₂

def profile : Profile := ⟨a,b,tail r b,d.ab,d.tail_cont,d.tail_pos e,d.tail_norm e⟩
theorem density : (d.profile e).Density r :=
  ⟨d.integrable.intervalIntegrable,Eventually.of_forall d.nonneg,d.centered e,fun _ _ => rfl⟩

theorem gradient_law : GradientLaw (d.profile e) u Ω c := by
  intro H hH
  let F := fun x => ∫ s in a..x, H s
  have hd (x : ℝ) : HasDerivAt F (H x) x := (hH.integral_hasStrictDerivAt a x).hasDerivAt
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun _ => (hd _).continuousAt
  have h := e.eig _ _ (chain_H1 e.domain.2.2.1 e.smooth hd hH)
  have htail := weak_tail d.ab.le (p := tail r b) (d.product_int continuous_id a b)
    (d.centered e) (fun _ _ => rfl) hf.continuousOn (fun _ _ => hd _)
    (hH.intervalIntegrable a b)
  simp only [id_eq] at htail
  have eqs (x : Point n) (i : Fin n) :
      gradient u x i * (H (u x) * gradient u x i) = H (u x) * (gradient u x i)^2 := by ring
  simp_rw [eqs,← Finset.mul_sum] at h
  rw [h,d.law (fun x => x * F x) (continuous_id.mul hf) (by simp)]
  apply congrArg (fun v => c * v)
  have eq₁ (x : ℝ) : x*F x*r x = x*r x*F x := by ring
  have eq₂ (x : ℝ) : H x * (d.profile e).p x = tail r b x * H x := mul_comm _ _
  simp_rw [eq₁,eq₂]
  exact htail

end BulkLaw

variable {P : Profile}
theorem bulk_law (e : Eigen Ω u c) (d : GradientLaw P u Ω c)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in Ω, f (u x) * height u c x ^ 2) =
      (∫ y in Ioo P.a P.b, f y * P.p y) := by
  have ht : (fun x => f (u x) * height u c x ^ 2) =
      fun x => (f (u x) * ∑ i, (gradient u x i)^2) / c := by
    funext x
    rw [height,sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) e.pos.le),
      mul_div_assoc]
  rw [ht,integral_div,d f hf,mul_div_cancel_left₀ _ e.pos.ne',
    intervalIntegral.integral_of_le P.ab.le,restrict_Ioo_eq_restrict_Icc,integral_Icc_eq_integral_Ioc]

theorem bulk_cut (e : Eigen Ω u c) (hs : ContDiff ℝ ∞ u) (d : GradientLaw P u Ω c)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in {x | x ∈ Ω ∧ 0 < f (u x) ∧ 0 < height u c x}, height u c x ^ 2) =
      ∫ y in {y | 0 < f y} ∩ Ioo P.a P.b, P.p y := by
  have hz : Continuous (height u c) := (Euclid.z_height e.pos u) ▸
    Euclid.z_cont (1/√c) hs
  have h₁ : IntegrableOn (fun x => height u c x ^ 2) Ω :=
    ((hz.pow 2).continuousOn.integrableOn_compact e.domain.2.2.1.isCompact_closure).mono_set
      subset_closure
  have h₂ : IntegrableOn P.p (Ioo P.a P.b) :=
    (P.pc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h₃ := switched h₁ (hf.comp e.smooth.continuous).measurable
  have h₄ := switched h₂ hf.measurable
  have h₅ := tendsto_nhds_unique (h₃.congr' (Eventually.of_forall fun m =>
      bulk_law e d (fun y => mask m (f y)) ((mask_smooth m).continuous.comp hf))) h₄
  have hU : MeasurableSet {x | 0 < f (u x)} :=
    measurableSet_lt measurable_const (hf.comp e.smooth.continuous).measurable
  have hV : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf.measurable
  simp only [Function.comp_apply] at h₅
  rw [Measure.restrict_restrict hU,Measure.restrict_restrict hV] at h₅
  rw [← h₅]
  have hW : MeasurableSet {x | 0 < height u c x} :=
    measurableSet_lt measurable_const hz.measurable
  have heq : {x | x ∈ Ω ∧ 0 < f (u x) ∧ 0 < height u c x} =
      {x | 0 < height u c x} ∩ ({x | 0 < f (u x)} ∩ Ω) := by ext; simp; tauto
  rw [heq,←Measure.restrict_restrict hW,←integral_indicator hW]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases h : 0 < height u c x
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem (show x ∉ {x | 0 < height u c x} from h)]
    have he : height u c x = 0 := le_antisymm (le_of_not_gt h) (sqrt_nonneg _)
    simp [he]

theorem bulk_sides {t : ℝ} (e : Eigen Ω u c) (hs : ContDiff ℝ ∞ u) (d : GradientLaw P u Ω c)
    (ht : t ∈ Ioo P.a P.b) :
    (∫ x, height u c x ^ 2 ∂below Ω u c t) = P.y t ∧
    (∫ x, height u c x ^ 2 ∂above Ω u c t) = 1 - P.y t := by
  have h₁ := bulk_cut e hs d (fun y => t-y) (continuous_const.sub continuous_id)
  have h₂ := bulk_cut e hs d (fun y => y-t) (continuous_id.sub continuous_const)
  simp only [sub_pos] at h₁ h₂
  have h₃ : {y | y < t} ∩ Ioo P.a P.b = Ioo P.a t := by
    ext y
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  have h₄ : {y | t < y} ∩ Ioo P.a P.b = Ioo t P.b := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩
  rw [h₃,restrict_Ioo_eq_restrict_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le ht.1.le] at h₁
  rw [h₄,restrict_Ioo_eq_restrict_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le ht.2.le] at h₂
  refine ⟨h₁,h₂.trans ?_⟩
  apply eq_sub_of_add_eq'
  exact (intervalIntegral.integral_add_adjacent_intervals
    (P.pc.intervalIntegrable P.a t) (P.pc.intervalIntegrable t P.b)).trans P.normalized

end Henrot
#print axioms Henrot.BulkLaw.gradient_law
#print axioms Henrot.bulk_sides
end

/-! A null-set pullback lemma without the area formula. If N has
length zero and f is smooth, each partial derivative vanishes almost
everywhere on f⁻¹(N). We localize by a nonnegative smooth interior test. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

theorem distance_weight {G : Set ℝ} (hg : IsOpen G) (hf : volume G < ⊤)
    (j : ℕ) (s : ℝ) :
    |∫ t in (0:ℝ)..s, mask j (infDist t Gᶜ)| ≤ volume.real G := by
  let w := fun t => mask j (infDist t Gᶜ)
  have hc : Continuous w := (mask_smooth j).continuous.comp (continuous_infDist_pt _)
  have hn (t : ℝ) : 0 ≤ w t := smoothTransition.nonneg _
  have h : ∀ t, w t ≤ G.indicator (fun _ => (1:ℝ)) t := by
    intro t
    by_cases ht : t ∈ G
    · rw [indicator_of_mem ht]; exact mask_le _ _
    rw [indicator_of_notMem ht]
    unfold w
    rw [infDist_zero_of_mem (show t ∈ Gᶜ from ht),mask_zero]
  have hi : Integrable (G.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hg.measurableSet).mpr (integrableOn_const hf.ne)
  have hj : Integrable w := hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]; exact h t)
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,abs_of_nonneg (integral_nonneg hn)]
  apply (setIntegral_le_integral hj (Eventually.of_forall hn)).trans
  exact (integral_mono hj hi h).trans_eq (integral_indicator_one hg.measurableSet)

namespace Euclid
variable {n : ℕ} {Ω : Set (Point n)} {f φ : Point n → ℝ} (h : ℝ) (i : Fin n)

theorem test_pull (ho : IsDomain Ω) (hf : ContDiff ℝ ∞ f) (hφ : test Ω φ)
    {G : Set ℝ} (hg : IsOpen G) (hfin : volume G < ⊤) (j : ℕ) :
    (∫ x in Ω, mask j (infDist (f x) Gᶜ) * (D h i f x * φ x)) ≤
      volume.real G * ∫ x in Ω, |D h i φ x| := by
  let w := fun t => mask j (infDist t Gᶜ)
  let F := fun s => ∫ t in (0:ℝ)..s, w t
  have hc : Continuous w := (mask_smooth j).continuous.comp (continuous_infDist_pt _)
  have hd (s : ℝ) : HasDerivAt F (w s) s := (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hs : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun s => (hd s).differentiableAt,by
      rw [show deriv F = w from funext fun s => (hd s).deriv]
      exact hc⟩
  have ht := hs.comp (hf.of_le (by simp))
  have he : (∫ x in Ω, F (f x) * D h i φ x) = -(∫ x in Ω, D h i (F ∘ f) x * φ x) :=
    interior_ibp (ht.differentiable one_ne_zero) (ht.continuous_fderiv one_ne_zero) hφ (axis h i)
  have hm (x : Point n) : D h i (F ∘ f) x * φ x =
      mask j (infDist (f x) Gᶜ) * (D h i f x * φ x) := by
    rw [D,((hd (f x)).comp_hasFDerivAt x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
    change w (f x) * D h i f x * φ x = _
    exact mul_assoc _ _ _
  simp_rw [hm] at he
  have hi : Continuous (fun x => F (f x) * D h i φ x) :=
    ht.continuous.mul (D_cont h i hφ.1)
  rw [← neg_eq_iff_eq_neg.mpr he]
  apply (neg_le_abs _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono (int_compact ho hi.norm)
    ((int_compact ho (D_cont h i hφ.1).abs).const_mul _)
  intro x
  dsimp only
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (distance_weight hg hfin j (f x)) (abs_nonneg _)

theorem pull_open (ho : IsDomain Ω) (hf : ContDiff ℝ ∞ f) (hφ : test Ω φ)
    {G : Set ℝ} (hg : IsOpen G) (hfin : volume G < ⊤) :
    (∫ x in f ⁻¹' G, D h i f x * φ x ∂volume.restrict Ω) ≤
      volume.real G * ∫ x in Ω, |D h i φ x| := by
  have ht : Gᶜ.Nonempty := by
    by_contra hn
    have hu : G = univ := eq_univ_of_forall fun t => Classical.byContradiction fun h => hn ⟨t,h⟩
    rw [hu,Real.volume_univ] at hfin
    exact lt_irrefl _ hfin
  have he : f ⁻¹' G = {x | 0 < infDist (f x) Gᶜ} := by
    ext x
    change f x ∈ G ↔ 0 < infDist (f x) Gᶜ
    rw [←hg.isClosed_compl.notMem_iff_infDist_pos ht]
    simp
  rw [he]
  apply le_of_tendsto (switched (int_compact ho ((D_cont h i hf).mul hφ.1.continuous))
    (f := fun x => infDist (f x) Gᶜ) ((continuous_infDist_pt _).comp hf.continuous).measurable)
  exact Eventually.of_forall fun j => test_pull h i ho hf hφ hg hfin j

end Euclid
end Henrot
#print axioms Henrot.Euclid.pull_open
end

/-! Applying the null-set pullback first to the eigenfunction and then
to its first derivatives removes every singular value mass away from zero. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {f φ : Point n → ℝ} {N : Set ℝ}
  (h : ℝ) (i : Fin n)

theorem pull_bound_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} {B : ℝ} (v : X → ℝ) (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x)
    (hb : 0 ≤ B) (hn : volume N = 0)
    (ha : ∀ G : Set ℝ, IsOpen G → volume G < ⊤ →
      (∫ x in v ⁻¹' G, w x ∂μ) ≤ volume.real G * B) :
    ∀ᵐ x ∂μ.restrict (v ⁻¹' N), w x = 0 := by
  have he : Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 (0*B))
      from (continuous_id.mul continuous_const).continuousAt.continuousWithinAt)
  have hi : Integrable w (μ.restrict (v ⁻¹' N)) := hw.restrict
  apply (integral_eq_zero_iff_of_nonneg (f := w) hp hi).mp
  apply le_antisymm _ (integral_nonneg hp)
  apply ge_of_tendsto he
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  obtain ⟨G,hs,hg,hG⟩ := N.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal t)
    (by rw [hn]; exact ENNReal.ofReal_pos.mpr ht)
  have hs' : v ⁻¹' N ⊆ v ⁻¹' G := preimage_mono hs
  have hm : (∫ x in v ⁻¹' N, w x ∂μ) ≤ ∫ x in v ⁻¹' G, w x ∂μ :=
    setIntegral_mono_set hw.restrict (Eventually.of_forall hp)
      (Eventually.of_forall fun _ hx => hs' hx)
  exact hm.trans ((ha G hg (hG.trans ENNReal.ofReal_lt_top)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal ht.le hG.le) hb))

theorem null_test (ho : IsDomain Ω) (hf : ContDiff ℝ ∞ f) (hφ : test Ω φ)
    (hp : ∀ y, 0 ≤ D h i f y * φ y) (hn : volume N = 0) :
    ∀ᵐ x ∂(volume.restrict Ω).restrict (f ⁻¹' N), D h i f x * φ x = 0 := by
  exact pull_bound_zero (B := ∫ x in Ω, |D h i φ x|) f
    (int_compact ho ((D_cont h i hf).mul hφ.1.continuous)) hp
    (integral_nonneg fun _ => abs_nonneg _) hn (fun _ => pull_open h i ho hf hφ)

theorem D_infty (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D h i f) :=
  contDiff_iff_contDiffAt.mpr fun _ => D_smooth h i hf.contDiffAt

theorem null_derivative (b : Rounded Ω) (hf : ContDiff ℝ ∞ f)
    (hm : MeasurableSet N) (hn : volume N = 0) :
    ∀ᵐ x ∂volume.restrict Ω, f x ∈ N → D h i f x = 0 := by
  let w := fun m x => gateFun m (1-b.F x)
  let φ := fun m x => w m x * D h i f x
  have hφ (m : ℕ) : test Ω (φ m) := by
    have ht := b.wall_test m
    exact ⟨ht.1.mul (D_infty h i hf),ht.2.1.mul_right,tsupport_mul_subset_left.trans ht.2.2⟩
  have hp (m : ℕ) (y : Point n) : 0 ≤ D h i f y * φ m y := by
    unfold φ
    rw [mul_left_comm,←pow_two]
    exact mul_nonneg (gate_mem _ _).1 (sq_nonneg _)
  have he (m : ℕ) := (ae_restrict_iff' (hm.preimage hf.continuous.measurable)).mp
    (null_test h i b.domain hf (hφ m) (hp m) hn)
  filter_upwards [ae_all_iff.mpr he,ae_restrict_mem b.domain.2.1.measurableSet] with x hx hx' hN
  rw [b.set] at hx'
  obtain ⟨m,hm'⟩ := (dilation (u := 2) (sub_pos.mpr (show b.F x < 1 from hx'))).exists
  have hh := hx m hN
  simp only [φ,w,gate_full m hm'.le,one_mul,mul_eq_zero,or_self] at hh
  exact hh

theorem null_value {c : ℝ} (b : Rounded Ω) (e : Eigen Ω f c) (hf : ContDiff ℝ ∞ f)
    (hm : MeasurableSet N) (hn : volume N = 0) :
    ∀ᵐ x ∂volume.restrict Ω, f x ∈ N → f x = 0 := by
  let r := 1/√c
  have he (i : Fin n) := null_derivative r i b hf hm hn
  have hd (i : Fin n) := null_derivative r i b (D_infty r i hf)
    (measurableSet_singleton (0:ℝ)) (measure_singleton _)
  filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr hd,ae_restrict_mem e.domain.2.1.measurableSet]
    with x hx hx' hΩ hN
  have hz : lap r f x = 0 := Finset.sum_eq_zero fun i _ => hx' i (hx i hN)
  exact neg_eq_zero.mp ((pointwise e hf hΩ).symm.trans hz)

theorem image_ac {c : ℝ} (b : Rounded Ω) (e : Eigen Ω f c) (hf : ContDiff ℝ ∞ f) :
    ((volume.restrict Ω).restrict {x | f x ≠ 0}).map f ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hm hn
  rw [Measure.map_apply hf.continuous.measurable hm,
    Measure.restrict_apply (hm.preimage hf.continuous.measurable)]
  have he := null_value b e hf hm hn
  rw [ae_iff] at he
  refine measure_mono_null ?_ he
  intro x hx h
  exact hx.2 (h hx.1)

end Henrot.Euclid
#print axioms Henrot.Euclid.null_derivative
#print axioms Henrot.Euclid.image_ac
end

/-! Construct the scalar distribution from the normalized eigenfunction.
The zero level is omitted in its Radon–Nikodym density. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {c : ℝ}

theorem scalar_bounds (e : Eigen Ω u c) :
    ∃ a b : ℝ, a < b ∧ (∀ x ∈ Ω, u x ∈ Icc a b) ∧
      (∀ t ∈ Ioo a b, ∃ y ∈ Ω, u y < t) ∧ (∀ t ∈ Ioo a b, ∃ y ∈ Ω, t < u y) := by
  have hK := e.domain.2.2.1.isCompact_closure
  have hu := e.smooth.continuous
  obtain ⟨l,hl,hm⟩ := hK.exists_isMinOn e.domain.1.closure hu.continuousOn
  obtain ⟨r,hr,hM⟩ := hK.exists_isMaxOn e.domain.1.closure hu.continuousOn
  have h (x : Point n) (hx : x ∈ Ω) : u x ∈ Icc (u l) (u r) :=
    ⟨hm (subset_closure hx),hM (subset_closure hx)⟩
  have hlt : u l < u r := by
    by_contra! hn
    have he : (∫ x in Ω, u x ^ 2) = ∫ x in Ω, u l * u x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem e.domain.2.1.measurableSet] with x hx
      have he := le_antisymm ((h x hx).2.trans hn) (h x hx).1
      rw [he,pow_two]
    rw [e.norm,integral_const_mul,e.centered,mul_zero] at he
    exact one_ne_zero he
  refine ⟨u l,u r,hlt,h,?_,?_⟩
  · intro t ht
    by_contra! hn
    have hs : closure Ω ⊆ {x | t ≤ u x} :=
      closure_minimal (fun x hx => hn x hx) (isClosed_le continuous_const hu)
    exact not_le.mpr ht.1 (hs hl)
  intro t ht
  by_contra! hn
  have hs : closure Ω ⊆ {x | u x ≤ t} :=
    closure_minimal (fun x hx => hn x hx) (isClosed_le hu continuous_const)
  exact not_le.mpr ht.2 (hs hr)

theorem bulk_exists (b : Rounded Ω) (e : Eigen Ω u c) (hu : ContDiff ℝ ∞ u) :
    ∃ r a d, BulkLaw Ω u r a d := by
  obtain ⟨a,d,had,h,hl,hr⟩ := scalar_bounds e
  let S := {x | u x ≠ 0}
  let μ := volume.restrict Ω
  let ν := (μ.restrict S).map u
  have hs : MeasurableSet S := (isOpen_ne_fun hu.continuous continuous_const).measurableSet
  let : IsFiniteMeasure μ :=
    ⟨by rw [show μ = volume.restrict Ω from rfl,Measure.restrict_apply_univ]
        exact e.domain.2.2.1.measure_lt_top⟩
  have hac : ν ≪ volume := image_ac b e hu
  let r := fun x => (ν.rnDeriv volume x).toReal
  have hi : Integrable r := by
    rw [←integrableOn_univ]
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν univ)
  have he (w : ℝ → ℝ) (hw : Continuous w) :
      (∫ s in a..d, w s * r s) = ∫ x in S, w (u x) ∂μ := by
    rw [intervalIntegral.integral_of_le had.le,←integral_Icc_eq_integral_Ioc]
    have ht : (∫ s in Icc a d, w s * r s) = ∫ s in Icc a d, w s ∂ν := by
      simpa only [r,smul_eq_mul,mul_comm] using
        (setIntegral_rnDeriv_smul (f := w) hac measurableSet_Icc (s := Icc a d))
    rw [ht]
    unfold ν μ
    rw [setIntegral_map measurableSet_Icc hw.aestronglyMeasurable hu.continuous.aemeasurable,
      Measure.restrict_restrict hs,Measure.restrict_restrict
        (measurableSet_Icc.preimage hu.continuous.measurable)]
    have hsub : S ∩ Ω ⊆ u ⁻¹' Icc a d := fun x hx => h x hx.2
    rw [inter_eq_self_of_subset_right hsub]
  refine ⟨r,a,d,had,hl,hr,fun _ => ENNReal.toReal_nonneg,hi,?_,?_⟩
  · intro w hw hn
    rw [he w hw]
    exact setIntegral_le_integral (int_compact e.domain (hw.comp hu.continuous))
      (Eventually.of_forall fun _ => hn _)
  intro w hw h₀
  rw [he w hw]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := S) (f := fun x => w (u x)) (μ := μ) (fun x hx => by
      have he' : u x = 0 := not_not.mp hx
      exact (congrArg w he').trans h₀)).symm

end Henrot
#print axioms Henrot.scalar_bounds
#print axioms Henrot.bulk_exists
end

/-! Global H¹ trial spaces from volume data alone. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n k : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {c a b : ℝ}
  {r : ℝ → ℝ} {P : Profile}

theorem GradientLaw.energy_eq (h : GradientLaw P u Ω c) (w : Parameters k) :
    energy Ω (P.trialGrad u w) = c * P.levelMass P.p (mode w.2 ∘ P.τ) := by
  unfold energy Profile.trialGrad
  simp only [mul_pow,← Finset.mul_sum]
  exact h _ (((mode_smooth w.2).continuous.comp P.tc).pow 2)

theorem GradientLaw.diagonal (h : GradientLaw P u Ω c) (w : Parameters k) :
    energy Ω (P.trialGrad u w) = c * ∑ i, w.2 i ^ 2 := by
  rw [h.energy_eq, P.mass_identity (mode_smooth w.2).continuous,mode_mass]

namespace BulkLaw
variable (d : BulkLaw Ω u r a b) (e : Eigen Ω u c) (B : Rounded Ω)
  (hu : ContDiff ℝ ∞ u) (hn : B.Neumann (1/√c) u)
include d e B hu hn

theorem fibers :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      (d.profile e).p x ^ 3 ≤ r x * Phi ((d.profile e).y x)^2 := by
  let P := d.profile e
  have hs : ∀ᵐ x ∂volume.restrict (Ioo a b), Spot Ω u c x (P.p x) (r x) := by
    apply spots (P := P) hu.continuous d.integrable _ (bulk_law e (d.gradient_law e))
    intro f hf h₀
    rw [d.law f hf h₀,intervalIntegral.integral_of_le d.ab.le,
      restrict_Ioo_eq_restrict_Icc,integral_Icc_eq_integral_Ioc]
    rfl
  filter_upwards [hs,ae_restrict_mem measurableSet_Ioo] with x hx hx'
  have hy := P.y_between (x := x) hx'
  have h := bulk_sides e hu (d.gradient_law e) (t := x) hx'
  exact sharp_volume e B hu hn hx h.1 h.2 (P.pp x hx') hy.1 hy.2

theorem bound (hk : 0 < k) (w : Parameters k) :
    energy Ω ((d.profile e).trialGrad u w) ≤
      (k:ℝ)^2*c * mass Ω ((d.profile e).trial u k w) := by
  let P := d.profile e
  have hq : ∀ᵐ x ∂volume.restrict (Ioo P.a P.b),
      0 ≤ Phi (P.y x) ∧ Phi (P.y x) ≤ Phi (P.y x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := P.y_between hx
    exact ⟨(Phi_pos h.1 h.2).le,le_rfl⟩
  have hb := P.compare (q := fun x => Phi (P.y x)) (d.density e) (d.fibers e B hu hn) hq
    (mode_smooth w.2).continuous (mode_deriv w.2) ((mode_smooth w.2).continuous_deriv le_rfl)
    (show 0 < (k:ℝ)^2 by positivity) (mode_bound w.2) w.1
  have hm : P.levelMass r (P.primitive (mode w.2) w.1) ≤ mass Ω (P.trial u k w) :=
    d.lower _ ((P.primitive_cont (mode_smooth w.2).continuous w.1).pow 2) (fun _ => sq_nonneg _)
  rw [(d.gradient_law e).energy_eq,mul_comm ((k:ℝ)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))) e.pos.le

theorem trial_pos (hk : 0 < k) (w : Parameters k) (hw : w ≠ 0) :
    0 < mass Ω ((d.profile e).trial u k w) := by
  let P := d.profile e
  by_cases he : w.2 = 0
  · have h1 : w.1 ≠ 0 := fun h1 => hw (Prod.ext h1 he)
    have ht : P.trial u k w = fun _ => w.1 := by
      funext x
      change P.primitive (mode w.2) w.1 (u x) = _
      simp [he,Profile.primitive,mode]
    change 0 < mass Ω (P.trial u k w)
    rw [ht,mass,setIntegral_const,smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos
      (e.domain.2.1.measure_pos volume e.domain.1).ne'
      e.domain.2.2.1.measure_lt_top.ne) (sq_pos_of_ne_zero h1)
  obtain ⟨i,hi⟩ : ∃ i, w.2 i ≠ 0 := by
    by_contra hh
    push Not at hh
    exact he (funext hh)
  have hsum : 0 < ∑ j, w.2 j ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hb := d.bound e B hu hn hk w
  rw [(d.gradient_law e).diagonal] at hb
  exact pos_of_mul_pos_right ((mul_pos e.pos hsum).trans_le hb)
    (mul_nonneg (sq_nonneg _) e.pos.le)

def trial (hk : 0 < k) : SmoothTrial Ω k ((k:ℝ)^2*c) := by
  let P := d.profile e
  refine ⟨P.trial u k,fun w => (P.trial_regular e.smooth w).1,d.trial_pos e B hu hn hk,?_⟩
  intro w
  rw [(P.trial_regular e.smooth w).2]
  exact d.bound e B hu hn hk w

end BulkLaw
end Henrot
#print axioms Henrot.BulkLaw.fibers
#print axioms Henrot.BulkLaw.trial
end

/-! Dimensionwise reduction of Henrot's conjecture to existence and
regularity of the ordinary first positive weak Neumann mode on smooth
bounded convex sublevels. No restriction on critical sets, slicing,
boundary trace, Gauss measure, or spectral continuity is imposed. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n k : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {c : ℝ}

def trial_from_eigen (b : Rounded Ω) (e : Eigen Ω u c) (hu : ContDiff ℝ ∞ u)
    (hk : 0 < k) : SmoothTrial Ω k ((k:ℝ)^2*c) := by
  have h := bulk_exists b e hu
  let r := h.choose
  let a := h.choose_spec.choose
  let d := h.choose_spec.choose_spec.choose
  have hr : BulkLaw Ω u r a d := h.choose_spec.choose_spec.choose_spec
  exact hr.trial e b hu (Euclid.trace_weak b e hu) hk

theorem henrot_eigen (b : Rounded Ω) (e : Eigen Ω u c) (hu : ContDiff ℝ ∞ u)
    (hk : 0 < k) : neumann Ω k ≤ (k:ℝ)^2*c := by
  let T := trial_from_eigen b e hu hk
  exact upper_from_trial (mul_nonneg (sq_nonneg _) e.pos.le)
    T.value (fun w => gradient (T.value w))
    (fun w => restriction_H1 e.domain.2.2.1 ((T.smooth w).differentiable one_ne_zero)
      ((T.smooth w).continuous_fderiv one_ne_zero)) T.positive T.bound

def SmoothFirst (n : ℕ) : Prop :=
  ∀ U : Set (Point n), Rounded U → 0 < n →
    ∃ f, Eigen U f (neumann U 1) ∧ ContDiff ℝ ∞ f

theorem henrot_of_smooth_first (hn : 0 < n) (input : SmoothFirst n)
    (ho : IsDomain Ω) (hk : 0 < k) : HenrotBound Ω k := by
  obtain ⟨d,h⟩ := rounded_exhaustion ho
  choose v he hv using fun j => input (d.U j) (h j).some hn
  have hne := first_available ho (d.inside 0) (he 0)
  have h₀ : 0 ≤ neumann Ω 1 := le_csInf hne fun _ h => h.1
  have hL : ∀ L > neumann Ω 1, neumann Ω k ≤ (k:ℝ)^2 * L := by
    intro L hL
    have hp := h₀.trans_lt hL
    apply inner_limit ho d (by positivity)
    filter_upwards [d.first_eventual ho.2.1 hne hL] with j hj
    let t := trial_from_eigen (h j).some (he j) (hv j) hk
    refine ⟨t.value,t.smooth,t.positive,?_⟩
    exact fun w => (t.bound w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _))
  have ht : Tendsto (fun L : ℝ => (k:ℝ)^2 * L) (𝓝[>] (neumann Ω 1))
      (𝓝 ((k:ℝ)^2 * neumann Ω 1)) :=
    (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
  exact ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin fun _ hh => hL _ hh)

end Henrot
#print axioms Henrot.trial_from_eigen
#print axioms Henrot.henrot_eigen
#print axioms Henrot.henrot_of_smooth_first
end
