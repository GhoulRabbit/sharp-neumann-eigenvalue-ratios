import ConvexApproximation
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Whole-space regularization, used to eliminate the surface formula. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

theorem const_derivative {f : ℝ → ℝ} {x c : ℝ} (h : ∀ᶠ t in 𝓝 x, f t = c) :
    deriv f x = 0 :=
  (show f =ᶠ[𝓝 x] fun _ => c from h).deriv_eq.trans (deriv_const _ _)

theorem curtain_mono : Monotone curtain :=
  fun _ _ h => transition_mono (sub_le_sub_right h _)

theorem gate_mono (m : ℕ) : Monotone (gateFun m) :=
  fun _ _ h => curtain_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem gate_nonneg_deriv (m : ℕ) (x : ℝ) : 0 ≤ deriv (gateFun m) x := by
  have hd := ((smoothGate.smooth m).differentiable one_ne_zero x).hasDerivAt
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp] with t ht
  exact mul_nonneg (inv_pos.mpr ht).le
    (sub_nonneg.mpr (gate_mono m (le_add_of_nonneg_right ht.le)))

theorem gate_zero (m : ℕ) {s : ℝ} (hs : s ≤ 0) : gateFun m s = 0 :=
  curtain_low ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hs).trans zero_le_one)

theorem gate_stop (m : ℕ) {s : ℝ} (hs : s ≤ 0) : deriv (gateFun m) s = 0 := by
  rw [gate_deriv,curtain_below ((mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (m:ℝ)+1) hs).trans_lt zero_lt_one),zero_mul]

theorem gate_full (m : ℕ) {s : ℝ} (hs : 2 ≤ ((m:ℝ)+1)*s) : gateFun m s = 1 :=
  curtain_high hs

theorem gate_flat (m : ℕ) {s : ℝ} (hs : 2 < ((m:ℝ)+1)*s) : deriv (gateFun m) s = 0 := by
  rw [gate_deriv,curtain_above hs,zero_mul]

theorem gate_smooth (m : ℕ) : ContDiff ℝ 1 (gateFun m) := smoothGate.smooth m
theorem gate_mem (m : ℕ) (x : ℝ) : 0 ≤ gateFun m x ∧ gateFun m x ≤ 1 := smoothGate.mem m x

theorem gate_layer (m : ℕ) {s : ℝ} (hs : deriv (gateFun m) s ≠ 0) :
    0 < s ∧ ((m:ℝ)+1)*s ≤ 2 :=
  ⟨lt_of_not_ge fun h => hs (gate_stop m h),le_of_not_gt fun h => hs (gate_flat m h)⟩

theorem compact_strip {X : Type*} [TopologicalSpace X] {K : Set X} {F : X → ℝ}
    {a : ℝ} {P : X → Prop} (hc : IsCompact K) (hf : Continuous F)
    (hp : ∀ x ∈ K, F x = a → ∀ᶠ y in 𝓝 x, P y) :
    ∃ δ > (0:ℝ), ∀ x ∈ K, |F x-a| < δ → P x := by
  let B := K \ interior {x | P x}
  have hb : IsCompact B := hc.diff isOpen_interior
  by_cases h : B.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hb.exists_isMinOn h
      (hf.sub continuous_const (g := fun _ => a)).abs.continuousOn
    have hne : F z ≠ a := by
      intro he
      exact hz.2 (mem_interior_iff_mem_nhds.mpr (hp z hz.1 he))
    refine ⟨|F z-a|, abs_pos.mpr (sub_ne_zero.mpr hne),fun x hx hlt => ?_⟩
    by_contra hn
    have h₁ : x ∈ B := ⟨hx,fun hi => hn (interior_subset hi)⟩
    exact not_le.mpr hlt (hmin h₁)
  refine ⟨1,zero_lt_one,fun x hx _ => ?_⟩
  by_contra hn
  exact h ⟨x,hx,fun hi => hn (interior_subset hi)⟩

end Henrot
#print axioms Henrot.gate_layer
#print axioms Henrot.compact_strip
end

/-! Integration by parts with a smooth cutoff approaching a curved wall.
No regularity of the level sets of the eigenfunction is used. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

theorem gate_infty (m : ℕ) : ContDiff ℝ ∞ (gateFun m) :=
  smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

variable {n : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {x : Point n}

namespace Euclid

def smoothVec (P : Vector n) : Prop := ∀ i, ContDiff ℝ 1 (P i)

theorem div_cont (h : ℝ) {P : Vector n} (hp : smoothVec P) : Continuous (div h P) :=
  continuous_finsetSum _ fun i _ =>
    ((hp i).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem D_gate (h : ℝ) (i : Fin n) (m : ℕ) (a : ℝ) (hu : DifferentiableAt ℝ u x) :
    D h i (fun y => gateFun m (a-u y)) x = -deriv (gateFun m) (a-u x) * D h i u x := by
  have hd := ((gate_smooth m).differentiable one_ne_zero (a-u x)).hasDerivAt.comp_hasFDerivAt
    x (hu.hasFDerivAt.const_sub a)
  change fderiv ℝ (gateFun m ∘ fun y => a-u y) x _ = _
  rw [hd.fderiv]
  change deriv (gateFun m) (a-u x) * -D h i u x = _
  ring

theorem test_identity (h : ℝ) {P : Vector n} (hp : smoothVec P)
    (ho : IsDomain Ω) (hu : test Ω u) :
    (∫ y in Ω, u y * div h P y) = -(∫ y in Ω, dot P (fun i => D h i u y) y) := by
  have h₁ (i : Fin n) := int_compact ho (hu.1.continuous.fun_mul (show Continuous (D h i (P i))
    from ((hp i).continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have h₂ (i : Fin n) := int_compact ho ((hp i).continuous.fun_mul (D_cont h i hu.1))
  unfold div dot
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h₁ i),integral_finsetSum _ (fun i _ => h₂ i),
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : (∫ y in Ω, P i y * D h i u y) = -(∫ y in Ω, D h i (P i) y * u y) :=
    interior_ibp ((hp i).differentiable one_ne_zero) ((hp i).continuous_fderiv one_ne_zero) hu (axis h i)
  rw [he,neg_neg]
  simp only [mul_comm]

end Euclid
open Euclid

namespace Rounded

variable (b : Rounded Ω)
theorem wall_test (m : ℕ) : test Ω (fun y => gateFun m (1-b.F y)) := by
  let φ := fun y => gateFun m (1-b.F y)
  obtain ⟨δ,hd,he⟩ := smoothGate.small m
  have h₁ : tsupport φ ⊆ {y | b.F y ≤ 1-δ} := by
    refine closure_minimal ?_ (isClosed_le b.smooth.continuous continuous_const)
    intro y hy
    change b.F y ≤ 1-δ
    exact le_of_not_gt fun h => hy (he _ (by linarith : 1-b.F y ≤ δ))
  have h₂ : tsupport φ ⊆ Ω := by
    rw [b.set]
    exact fun y hy => lt_of_le_of_lt (h₁ hy) (sub_lt_self _ hd)
  exact ⟨(gate_infty m).comp (contDiff_const.sub b.smooth),
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport φ,b.domain.2.2.1.subset h₂⟩,h₂⟩

theorem strict_divergence {h : ℝ} (hh : 0 < h) {P : Vector n} (hp : smoothVec P)
    (hout : ∀ x ∈ frontier Ω, 0 < dot P (gradient b.F x) x) :
    0 ≤ ∫ x in Ω, Euclid.div h P x := by
  have hc : Continuous fun x => dot P (gradient b.F x) x :=
    continuous_finsetSum _ fun i _ => (hp i).continuous.mul
      ((continuous_apply i).comp b.grad_smooth.continuous)
  obtain ⟨δ,hd,hδ⟩ := compact_strip (a := 1) (P := fun y => 0 < dot P (gradient b.F y) y)
    b.domain.2.2.1.isCompact_closure b.smooth.continuous (fun x _ hx =>
      hc.continuousAt.eventually (lt_mem_nhds (hout x (b.on_boundary hx))))
  have hi := int_compact b.domain (div_cont h hp)
  have hm : Measurable (fun y => 1-b.F y) := (continuous_const.sub b.smooth.continuous).measurable
  have hs : ∀ᵐ y ∂volume.restrict Ω, 0 < 1-b.F y := by
    filter_upwards [ae_restrict_mem b.domain.2.1.measurableSet] with y hy
    rw [b.set] at hy
    exact sub_pos.mpr hy
  apply ge_of_tendsto (smoothGate.weighted_limit hm hs hi)
  filter_upwards [dilation (u := 2) hd] with m hm'
  change 0 ≤ ∫ y in Ω, gateFun m (1-b.F y) * Euclid.div h P y
  rw [test_identity h hp b.domain (b.wall_test m)]
  apply neg_nonneg.mpr
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem b.domain.2.1.measurableSet] with y hy
  have ht : dot P (fun i => D h i (fun x => gateFun m (1-b.F x)) y) y =
      -(h * deriv (gateFun m) (1-b.F y)) * dot P (gradient b.F y) y := by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [D_gate h i m 1 (b.smooth.differentiable (by simp) y)]
    simp only [D,axis,gradient,map_smul,smul_eq_mul]
    ring
  rw [ht]
  by_cases hω : deriv (gateFun m) (1-b.F y) = 0
  · simp [hω]
  obtain ⟨h₁,h₂⟩ := gate_layer m hω
  have h₃ := lt_of_mul_lt_mul_left (h₂.trans_lt hm') (by positivity)
  have h₄ := hδ y (subset_closure hy) (by rw [abs_sub_comm,abs_of_pos h₁]; exact h₃)
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hh.le (gate_nonneg_deriv _ _))) h₄.le

end Rounded
end Henrot
#print axioms Henrot.Euclid.test_identity
#print axioms Henrot.Rounded.strict_divergence
end

/-! A smooth peak at an arbitrary wall point. Its first derivative
matches the defining function even if the wall contains a flat patch. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {x y : Point n}

theorem radius_smooth (x : Point n) : ContDiff ℝ ∞ (radiusSq x) :=
  ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const).pow 2

theorem radius_d (x : Point n) (h : ℝ) (i : Fin n) : D h i (radiusSq x) x = 0 := by
  let f := fun j (y : Point n) => y j - x j
  have hd (j : Fin n) : DifferentiableAt ℝ (f j) x :=
    (((contDiff_apply ℝ (fun _ => ℝ) j).sub contDiff_const : ContDiff ℝ 1 (f j)).differentiable one_ne_zero x)
  unfold radiusSq
  rw [D_sum h i (g := fun j y => f j y ^ 2) (fun j => (hd j).pow 2)]
  apply Finset.sum_eq_zero
  intro j _
  rw [D_sq h i (hd j),show f j x = 0 from sub_self _,zero_mul,mul_zero]

namespace Rounded
variable (b : Rounded Ω)

def peak (x y : Point n) := b.F y - 1 + -(radiusSq x y)

theorem peak_smooth (x : Point n) : ContDiff ℝ ∞ (b.peak x) :=
  (b.smooth.sub contDiff_const).add (radius_smooth x).neg

theorem peak_at (hx : x ∈ frontier Ω) : b.peak x x = 0 := by
  simp only [peak,b.level hx,sub_self,radiusSq,zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_const_zero,neg_zero,add_zero]

theorem peak_nonpos (x : Point n) (hy : y ∈ closure Ω) : b.peak x y ≤ 0 := by
  rw [b.closure_eq] at hy
  exact add_nonpos (sub_nonpos.mpr hy)
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem peak_unique (x : Point n) (hy : y ∈ closure Ω) (he : b.peak x y = 0) :
    y = x := by
  rw [b.closure_eq] at hy
  have h : radiusSq x y ≤ 0 := by
    unfold peak at he
    linarith only [he,show b.F y ≤ 1 from hy]
  funext i
  have hs : (y i-x i)^2 ≤ radiusSq x y :=
    Finset.single_le_sum (f := fun j => (y j-x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hs.trans h) (sq_nonneg _)))

theorem peak_d (x : Point n) (h : ℝ) (i : Fin n) :
    D h i (b.peak x) x = h * gradient b.F x i := by
  have hF := b.smooth.differentiable (by simp) x
  have hR := (radius_smooth x).differentiable (by simp) x
  unfold peak
  rw [D_add h i (hF.sub_const 1) (show DifferentiableAt ℝ (fun y => -radiusSq x y) x from hR.neg),D_neg,radius_d,neg_zero,add_zero]
  rw [D,fderiv_sub_const,axis,map_smul,smul_eq_mul]
  rfl

theorem peak_patch (hx : x ∈ frontier Ω) {K : Point n × ℝ → ℝ}
    (hc : Continuous K) (hp : 0 < K (x,0)) :
    ∃ δ > (0:ℝ), ∀ y ∈ closure Ω, 0 < b.peak x y + δ → 0 < K (y,δ) := by
  let A := closure Ω ×ˢ Icc (0:ℝ) 1
  have hA : IsCompact A := b.domain.2.2.1.isCompact_closure.prod isCompact_Icc
  let f := fun p : Point n × ℝ => p.2 - b.peak x p.1
  have hf : Continuous f := continuous_snd.sub ((b.peak_smooth x).continuous.comp continuous_fst)
  have hs (p : Point n × ℝ) (h : p ∈ A) (he : f p = 0) : ∀ᶠ q in 𝓝 p, 0 < K q := by
    have hh := b.peak_nonpos x h.1
    unfold f at he
    have hz : b.peak x p.1 = 0 := by linarith only [hh,he,h.2.1]
    have hq : p = (x,0) := Prod.ext (b.peak_unique x h.1 hz) (by
      rw [b.peak_unique x h.1 hz,b.peak_at hx] at he; exact sub_eq_zero.mp he)
    rw [hq]
    exact hc.continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨r,hr,hh⟩ := compact_strip hA hf hs
  let δ := min (r/3) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  refine ⟨δ,hd,fun y hy hy' => hh (y,δ) ⟨hy,hd.le,min_le_right _ _⟩ ?_⟩
  dsimp only [f]
  have hδ : δ ≤ r/3 := min_le_left _ _
  rw [sub_zero,abs_of_pos (sub_pos.mpr ((b.peak_nonpos x hy).trans_lt hd))]
  linarith only [hy',hδ,hr]

end Rounded
end Henrot
#print axioms Henrot.Rounded.peak_d
#print axioms Henrot.Rounded.peak_patch
end

/-! Recover the ordinary Neumann trace from weak testing alone.
A cap taper gives an interior test of fixed sign if the trace fails. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {u s : Point n → ℝ} {x : Point n}
  {c : ℝ}

theorem glue_derivative (t : ℝ) :
    HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t

theorem mix_cont (h : ℝ) (hu : ContDiff ℝ ∞ u) (hs : ContDiff ℝ ∞ s) :
    Continuous (mix h u s) :=
  continuous_finsetSum _ fun i _ => (D_cont h i hu).mul (D_cont h i hs)

theorem mix_test (e : Eigen Ω u c) (hu : ContDiff ℝ ∞ u) (hs : ContDiff ℝ ∞ s) :
    (∫ y in Ω, mix (1/√c) u s y - u y * s y) = 0 := by
  let h := 1/√c
  have h₁ := e.eig _ _ (restriction_H1 e.domain.2.2.1 (hs.differentiable (by simp))
    (hs.continuous_fderiv (by simp)))
  have h₂ (y : Point n) : mix h u s y =
      h^2 * ∑ i, gradient u y i * gradient s y i := by
    rw [mix,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [D,axis,gradient,map_smul,smul_eq_mul]
    ring
  have h₃ : h^2*c = 1 := by
    unfold h
    rw [div_pow,one_pow,sq_sqrt e.pos.le,div_mul_cancel₀ _ e.pos.ne']
  rw [integral_sub (int_compact e.domain (mix_cont h hu hs))
    (int_compact e.domain (hu.continuous.fun_mul hs.continuous))]
  change (∫ y in Ω, mix h u s y) - _ = _
  simp_rw [h₂]
  rw [integral_const_mul,h₁,←mul_assoc,h₃,one_mul,sub_self]

def tapered (s : Point n → ℝ) (δ : ℝ) (y : Point n) := expNegInvGlue (s y + δ)

theorem tapered_smooth (δ : ℝ) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (tapered s δ) :=
  expNegInvGlue.contDiff.comp (hs.add contDiff_const)

theorem tapered_mix (h δ : ℝ) (u : Point n → ℝ) (hs : ContDiff ℝ ∞ s) (y : Point n) :
    mix h u (tapered s δ) y = ((s y+δ)⁻¹ ^ 2 * tapered s δ y) * mix h u s y := by
  unfold mix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd := (glue_derivative (s y+δ)).comp_hasFDerivAt y
    ((hs.differentiable (by simp) y).hasFDerivAt.add_const δ)
  have he : D h i (tapered s δ) y = ((s y+δ)⁻¹ ^ 2 * tapered s δ y) * D h i s y := by
    change fderiv ℝ (expNegInvGlue ∘ fun z => s z + δ) y _ = _
    rw [hd.fderiv]
    rfl
  rw [he,mul_left_comm]

theorem signed_response {w u v t : ℝ} (ht : 0 < t) (hk : 0 < w*(v-u*t^2)) :
    0 < w * ((t⁻¹ ^ 2 * expNegInvGlue t)*v - u*expNegInvGlue t) := by
  have h := mul_pos hk (mul_pos (sq_pos_of_pos (inv_pos.mpr ht)) (expNegInvGlue.pos_of_pos ht))
  convert h using 1
  field_simp

theorem boundary_zero {F : Point n → ℝ} (ho : IsDomain Ω) (hc : Continuous F)
    (hx : x ∈ closure Ω) (hp : ∀ y ∈ Ω, 0 ≤ F y) (he : (∫ y in Ω, F y) = 0) :
    ¬ 0 < F x := by
  intro h
  have hl : (Function.support F ∩ Ω).Nonempty :=
    closure_nonempty_iff.mp (show (closure (Function.support F ∩ Ω)).Nonempty from
      ⟨x,hc.isOpen_support.inter_closure ⟨h.ne',hx⟩⟩)
  have hm : 0 < ∫ y in Ω, F y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem ho.2.1.measurableSet).mono hp) (int_compact ho hc)]
    exact (hc.isOpen_support.inter ho.2.1).measure_pos volume hl
  exact hm.ne' he

theorem trace_weak (b : Rounded Ω) (e : Eigen Ω u c) (hu : ContDiff ℝ ∞ u) :
    b.Neumann (1/√c) u := by
  intro x hx
  let h := 1/√c
  let s := b.peak x
  let w := mix h u s x
  have hh : 0 < h := one_div_pos.mpr (sqrt_pos.mpr e.pos)
  have he : w = h * normalD h u x (gradient b.F x) := by
    unfold w mix s normalD
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.peak_d,mul_left_comm]
  by_contra hn
  have hw : w ≠ 0 := by rw [he]; exact mul_ne_zero hh.ne' hn
  have hs : ContDiff ℝ ∞ s := b.peak_smooth x
  have h₀ : s x = 0 := b.peak_at hx
  let K := fun p : Point n × ℝ => w * (mix h u s p.1 - u p.1 * (s p.1 + p.2)^2)
  have hK : Continuous K :=
    continuous_const.mul (((mix_cont h hu hs).comp continuous_fst).sub
      ((hu.continuous.comp continuous_fst).mul
        (((hs.continuous.comp continuous_fst).add continuous_snd).pow 2)))
  have h₁ : 0 < K (x,0) := by
    dsimp only [K]
    rw [h₀,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
    exact mul_self_pos.mpr hw
  obtain ⟨δ,hδ,hk⟩ := b.peak_patch hx hK h₁
  let φ := tapered s δ
  let F := fun y => w * (mix h u φ y - u y * φ y)
  have hφ : ContDiff ℝ ∞ φ := tapered_smooth δ hs
  have hF : Continuous F := continuous_const.mul
    ((mix_cont h hu hφ).sub (hu.continuous.mul hφ.continuous))
  have h₂ (y : Point n) (hy : y ∈ closure Ω) (ht : 0 < s y + δ) : 0 < F y := by
    unfold F φ
    rw [tapered_mix h δ u hs]
    exact signed_response ht (hk y hy ht)
  have h₃ (y : Point n) (hy : y ∈ Ω) : 0 ≤ F y := by
    rcases lt_or_ge 0 (s y + δ) with h'|h'
    · exact (h₂ y (subset_closure hy) h').le
    unfold F φ
    rw [tapered_mix h δ u hs]
    simp only [tapered,expNegInvGlue.zero_of_nonpos h',mul_zero,zero_mul,sub_self,le_refl]
  have h₄ : (∫ y in Ω, F y) = 0 := by
    unfold F h
    rw [integral_const_mul,mix_test e hu hφ,mul_zero]
  exact boundary_zero e.domain hF (frontier_subset_closure hx) h₃ h₄
    (h₂ x (frontier_subset_closure hx) (by rw [h₀,zero_add]; exact hδ))

end Henrot.Euclid
#print axioms Henrot.Euclid.mix_test
#print axioms Henrot.Euclid.trace_weak
end

/-! The boundary sign implies the integral divergence inequality. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {x : Point n}

namespace Euclid
variable {P Q : Vector n}

theorem div_linear_at (h a : ℝ) (hp : ∀ i, DifferentiableAt ℝ (P i) x)
    (hq : ∀ i, DifferentiableAt ℝ (Q i) x) :
    div h (fun i y => P i y + a * Q i y) x = div h P x + a * div h Q x := by
  unfold div
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_add h i (hp i) ((hq i).const_mul a),
    D_mul h i (differentiableAt_const a) (hq i),D_const]
  ring

theorem dot_linear (P Q : Vector n) (a : ℝ) (N : Point n) (x : Point n) :
    dot (fun i y => P i y + a * Q i y) N x = dot P N x + a * dot Q N x := by
  simp only [dot,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

theorem smoothVec.diff (hp : smoothVec P) (x : Point n) (i : Fin n) :
    DifferentiableAt ℝ (P i) x := (hp i).differentiable one_ne_zero x

theorem smoothVec.linear (hp : smoothVec P) (a : ℝ) (hq : smoothVec Q) :
    smoothVec (fun i y => P i y + a * Q i y) :=
  fun i => (hp i).add (contDiff_const.mul (hq i))

end Euclid

open Euclid

namespace Rounded

variable (b : Rounded Ω)
theorem divergence_nonneg {h : ℝ} (hh : 0 < h) {P : Vector n} (hp : smoothVec P)
    (hout : ∀ x ∈ frontier Ω, 0 ≤ dot P (gradient b.F x) x) :
    0 ≤ ∫ x in Ω, Euclid.div h P x := by
  obtain ⟨p,hp'⟩ := b.domain.1
  let Q : Vector n := fun i x => x i - p i
  have hq : smoothVec Q := fun i => (contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const
  have hq' (x : Point n) (hx : x ∈ frontier Ω) : 0 < dot Q (gradient b.F x) x := by
    have he : dot Q (gradient b.F x) x = -fderiv ℝ b.F x (p-x) := by
      rw [dot,grad_decomp,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Q,Pi.sub_apply]
      ring
    rw [he]
    exact neg_pos.mpr (b.inward hx hp')
  have hl : Tendsto (fun t : ℝ =>
      (∫ x in Ω, Euclid.div h P x) + t * (∫ x in Ω, Euclid.div h Q x))
      (𝓝[>] 0) (𝓝 (∫ x in Ω, Euclid.div h P x)) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x := ∫ x in Ω, Euclid.div h P x)).add
        ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
          (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id)).mul_const (∫ x in Ω, Euclid.div h Q x))
  apply ge_of_tendsto hl
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht'
  have hw : ∀ x ∈ frontier Ω, 0 < dot (fun i y => P i y + t * Q i y) (gradient b.F x) x :=
    fun x hx => (add_pos_of_nonneg_of_pos (hout x hx) (mul_pos ht' (hq' x hx))).trans_eq (dot_linear P Q t _ x).symm
  have he := b.strict_divergence hh (hp.linear t hq) hw
  simp_rw [fun x => div_linear_at h t (hp.diff x) (hq.diff x)] at he
  rwa [integral_add (int_compact b.domain (div_cont h hp))
    ((int_compact b.domain (div_cont h hq)).const_mul _),integral_const_mul] at he

end Rounded
end Henrot
#print axioms Henrot.Rounded.divergence_nonneg
end

/-! A common C¹ field across the cut. Freezing the positional argument
and retaining the regularized Cauchy slope gives a field with the upper
trace on the cut and nonnegative normal component along the wall. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {x : Point n} {u : Point n → ℝ}
  (h a T : ℝ) (m : ℕ)

def side (u : Point n → ℝ) : Vector n := fun i y =>
  coeff (-T) * Y h (foliation m a T) smoothGate m u i y

def bank (u : Point n → ℝ) : Vector n := fun i y =>
  coeff (-T) * (gateFun m (z h u y) *
    (F a (z h u y) (scaled m T (z h u y)) * D h i u y +
      G (z h u y) (scaled m T (z h u y)) * D h i (z h u) y))

theorem bank_smooth (hu : ContDiff ℝ ∞ u) : smoothVec (bank h a T m u) := by
  intro i
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hz : 0 < z h u x
  · have hv := z_smooth h hu.contDiffAt hz
    have hw := (scaled_smooth m T hz).comp x hv
    have ha := smooth_C.contDiffAt.comp x hw
    have hb := smooth_B.contDiffAt.comp x hw
    have hF : ContDiffAt ℝ ∞ (fun y => F a (z h u y) (scaled m T (z h u y))) x := by
      unfold F
      simp only [div_eq_mul_inv]
      exact (ha.mul hv).add ((contDiffAt_const.mul hb).mul contDiffAt_const)
    have hG : ContDiffAt ℝ ∞ (fun y => G (z h u y) (scaled m T (z h u y))) x := by
      unfold G
      simp only [div_eq_mul_inv]
      exact (hv.neg.mul hb).mul contDiffAt_const
    have hd := (hF.mul (D_smooth h i hu.contDiffAt)).add (hG.mul (D_smooth h i hv))
    exact (contDiffAt_const.mul (((gate_infty m).contDiffAt.comp x hv).mul hd)).of_le (by simp)
  obtain ⟨δ,hd,he⟩ := smoothGate.small m
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(z_cont h hu).continuousAt.preimage_mem_nhds
    (gt_mem_nhds ((le_of_not_gt hz).trans_lt hd))] with y hy
  have h₀ : gateFun m (z h u y) = 0 := he _ hy.le
  simp only [bank,h₀,zero_mul,mul_zero]

theorem side_dot (u : Point n → ℝ) (N x : Point n) :
    dot (side h a T m u) N x = coeff (-T) *
      dot (Y h (foliation m a T) smoothGate m u) N x := by
  simp only [side,dot,mul_assoc,Finset.mul_sum]

theorem bank_eq (hx : u x = a) (i : Fin n) :
    bank h a T m u i x = side h a T m u i x := by
  by_cases hz : 0 < z h u x
  · simp only [side,bank,Y,X,U,W,tangent,Family.slope,hx,trace_scaled m a T hz]
    rfl
  have he : smoothGate.χ m (z h u x) = 0 := gate_zero m (le_of_not_gt hz)
  have hf : gateFun m (z h u x) = 0 := he
  simp only [side,bank,Y,he,hf,zero_mul,mul_zero]

theorem bank_dot (u : Point n → ℝ) (N x : Point n) :
    dot (bank h a T m u) N x = coeff (-T) * (gateFun m (z h u x) *
      (F a (z h u x) (scaled m T (z h u x)) * normalD h u x N +
       G (z h u x) (scaled m T (z h u x)) * normalD h (z h u) x N)) := by
  simp only [bank,dot,normalD,mul_assoc,add_mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib]

theorem bank_wall (b : Rounded Ω) (hh : 0 < h) (hu : ContDiff ℝ ∞ u)
    (hn : b.Neumann h u) (hx : x ∈ frontier Ω) :
    0 ≤ dot (bank h a T m u) (gradient b.F x) x := by
  rw [bank_dot]
  by_cases hz : 0 < z h u x
  · have he := normal_nonpos h (b.curves hn hx).some hh hu.contDiffAt hz
    rw [he.1,mul_zero,zero_add]
    exact mul_nonneg (coeff_pos _).le
      (mul_nonneg (gate_mem m _).1 (exterior_flux hz he.2))
  rw [gate_zero m (le_of_not_gt hz),zero_mul,mul_zero]

theorem side_wall (b : Rounded Ω) (hh : 0 < h) (hu : ContDiff ℝ ∞ u)
    (hn : b.Neumann h u) (hx : x ∈ frontier Ω) :
    0 ≤ dot (side h a T m u) (gradient b.F x) x := by
  rw [side_dot]
  by_cases hz : 0 < z h u x
  · exact mul_nonneg (coeff_pos _).le
      (exterior h _ _ _ (b.curves hn hx).some hh hu.contDiffAt hz)
  have he : smoothGate.χ m (z h u x) = 0 := gate_zero m (le_of_not_gt hz)
  rw [Y_dot,he,zero_mul,mul_zero]

theorem side_ext (hu : ContDiff ℝ ∞ u) : Extends univ u a (side h a T m u) := by
  intro x hx ha i
  obtain ⟨w,hw,he⟩ := Y_extends h (foliation m a T) smoothGate m univ hu x hx ha i
  exact ⟨fun y => coeff (-T)*w y,contDiffAt_const.mul hw,
    he.mono fun _ hy hm => congrArg (coeff (-T) * ·) (hy hm)⟩

end Henrot.Euclid
#print axioms Henrot.Euclid.bank_eq
#print axioms Henrot.Euclid.bank_smooth
#print axioms Henrot.Euclid.bank_wall
#print axioms Henrot.Euclid.side_ext
end

/-! Add the smoothly gated difference on a single side. This keeps the
same reference field on the central strip, including the critical set. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {x : Point n} {u : Point n → ℝ} {P Q : Vector n}
  {a : ℝ} (h : ℝ) (j : ℕ)

def piece (a : ℝ) (u : Point n → ℝ) (P Q : Vector n) : Vector n :=
  fun i y => gateFun j (a-u y) * (P i y-Q i y)

def jump (u : Point n → ℝ) (P Q : Vector n) (x : Point n) :=
  ∑ i, (P i x-Q i x)*D h i u x

theorem jump_dot (u : Point n → ℝ) (P Q : Vector n) (x : Point n) :
    jump h u P Q x = dot P (fun i => D h i u x) x - dot Q (fun i => D h i u x) x := by
  simp only [jump, dot,sub_mul,Finset.sum_sub_distrib]

theorem Extends.smooth (hp : Extends univ u a P) (hu : Continuous u)
    (hx : u x < a) (i : Fin n) : ContDiffAt ℝ 1 (P i) x := by
  obtain ⟨w,hw,he⟩ := hp x (mem_univ _) hx.le i
  apply hw.congr_of_eventuallyEq
  filter_upwards [he,hu.continuousAt.preimage_mem_nhds (gt_mem_nhds hx)] with y hy hy'
  exact hy hy'.le

theorem piece_off (P Q : Vector n) (hu : Continuous u) (hx : a ≤ u x) (i : Fin n) :
    piece j a u P Q i =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨δ,hd,he⟩ := smoothGate.small j
  have hc : Continuous (fun y => a-u y) := continuous_const.sub hu
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (gt_mem_nhds ((sub_nonpos.mpr hx).trans_lt hd))] with y hy
  exact mul_eq_zero_of_left (show gateFun j (a-u y) = 0 from he _ hy.le) _

theorem piece_smooth (hu : ContDiff ℝ ∞ u) (hp : Extends univ u a P) (hq : smoothVec Q) :
    smoothVec (piece j a u P Q) := by
  intro i
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge (u x) a with hx|hx
  · have hc : ContDiff ℝ 1 (fun y => gateFun j (a-u y)) :=
      (gate_smooth j).comp (contDiff_const.sub (hu.of_le (by simp)))
    exact hc.contDiffAt.mul ((hp.smooth hu.continuous hx i).sub (hq i).contDiffAt)
  exact contDiffAt_const.congr_of_eventuallyEq (piece_off j P Q hu.continuous hx i)

theorem div_piece (hu : ContDiff ℝ ∞ u) (hp : Extends univ u a P) (hq : smoothVec Q) :
    div h (piece j a u P Q) x = gateFun j (a-u x) * (div h P x-div h Q x)
      - deriv (gateFun j) (a-u x) * jump h u P Q x := by
  rcases lt_or_ge (u x) a with hx|hx
  · have hc : ContDiff ℝ 1 (fun y => gateFun j (a-u y)) :=
      (gate_smooth j).comp (contDiff_const.sub (hu.of_le (by simp)))
    unfold div jump piece
    rw [←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h₁ := (hp.smooth hu.continuous hx i).differentiableAt one_ne_zero
    have h₂ := hq.diff x i
    rw [D_mul h i (hc.differentiable one_ne_zero x) (h₁.fun_sub h₂),
      D_gate h i j a (hu.differentiable (by simp) x)]
    have hs : D h i (fun y => P i y - Q i y) x = D h i (P i) x - D h i (Q i) x := by
      rw [D,D,D,fderiv_fun_sub h₁ h₂]; rfl
    rw [hs]
    ring
  rw [gate_zero j (sub_nonpos.mpr hx),gate_stop j (sub_nonpos.mpr hx),zero_mul,zero_mul,sub_zero]
  exact Finset.sum_eq_zero fun i _ =>
    (D_congr h i (piece_off j P Q hu.continuous hx i)).trans (D_const h i 0 x)

theorem dot_piece (u : Point n → ℝ) (P Q : Vector n) (a : ℝ) (N x : Point n) :
    dot (piece j a u P Q) N x =
      gateFun j (a-u x) * (dot P N x - dot Q N x) := by
  simp only [piece,dot,mul_assoc,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]

theorem div_add_at (hp : smoothVec P) (hq : smoothVec Q) (x : Point n) :
    div h (fun i y => P i y + Q i y) x = div h P x + div h Q x := by
  simpa only [one_mul] using div_linear_at h 1 (hp.diff x) (hq.diff x)

theorem smoothVec.add (hp : smoothVec P) (hq : smoothVec Q) :
    smoothVec (fun i y => P i y + Q i y) := fun i => (hp i).add (hq i)

theorem dot_add (P Q : Vector n) (N x : Point n) :
    dot (fun i y => P i y + Q i y) N x = dot P N x + dot Q N x := by
  simp only [dot,add_mul,Finset.sum_add_distrib]

end Henrot.Euclid
#print axioms Henrot.Euclid.piece_smooth
#print axioms Henrot.Euclid.div_piece
end

/-! Identification of the jump and uniform control on either side of
a compact slice. All estimates are in volume measure. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {K : Set (Point n)} {x : Point n} {u : Point n → ℝ}
  {P Q : Vector n} {a : ℝ} (h : ℝ)

theorem jump_layer (hu : ContDiff ℝ ∞ u) (hp : Extends univ u a P) (hq : smoothVec Q)
    (hc : IsCompact K) {v : Point n → ℝ} (hv : Continuous v)
    (hcut : ∀ x ∈ K, u x = a → v x < jump h u P Q x) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ K,
      deriv (gateFun j) (a-u x) * v x ≤ deriv (gateFun j) (a-u x) * jump h u P Q x := by
  have hs (x : Point n) (hx : x ∈ K) (he : u x = a) :
      ∀ᶠ y in 𝓝 x, u y ≤ a → v y < jump h u P Q y := by
    choose w hw hw' using hp x (mem_univ _) he.le
    have hm : ∀ᶠ y in 𝓝 x, ∀ i, u y ≤ a → P i y = w i y := eventually_all.mpr hw'
    have hd : ContinuousAt (jump h u w Q) x := by
      have h : ContDiffAt ℝ 1 (jump h u w Q) x := ContDiffAt.sum fun i _ =>
        ((hw i).sub (hq i).contDiffAt).mul ((D_smooth h i hu.contDiffAt).of_le (by simp))
      exact h.continuousAt
    have ht (y : Point n) (hy : ∀ i, u y ≤ a → P i y = w i y) (ha : u y ≤ a) :
        jump h u P Q y = jump h u w Q y := by
      unfold jump
      simp_rw [fun i => hy i ha]
    have h₁ := (hcut x hx he).trans_eq (ht x hm.self_of_nhds he.le)
    filter_upwards [hm,(hv.continuousAt.eventually_lt hd h₁)] with y hy hy' ha
    exact hy'.trans_eq (ht y hy ha).symm
  obtain ⟨δ,hd,hδ⟩ := compact_strip hc hu.continuous hs
  filter_upwards [dilation (u := 2) hd] with j hj y hy
  by_cases hz : deriv (gateFun j) (a-u y) = 0
  · simp [hz]
  obtain ⟨h₁,h₂⟩ := gate_layer j hz
  have h₃ := lt_of_mul_lt_mul_left (h₂.trans_lt hj) (by positivity)
  have h₄ := hδ y hy (by rw [abs_sub_comm,abs_of_pos h₁]; exact h₃) (sub_pos.mp h₁).le
  exact mul_le_mul_of_nonneg_left h₄.le (gate_nonneg_deriv _ _)

variable (a T : ℝ) (m : ℕ)

theorem same_jump (hx : u x = a) : jump h u (side h a T m u) (bank h a T m u) x = 0 := by
  unfold jump
  simp only [fun i => bank_eq h a T m hx i,sub_self,zero_mul,Finset.sum_const_zero]

theorem side_normal (hx : u x = a) :
    dot (side h a T m u) (fun i => D h i u x) x =
      z h u x * (coeff (-T) * fluxAt smoothGate h a T u m x) := by
  by_cases hz : 0 < z h u x
  · have he : dot (side h a T m u) (fun i => D h i u x) x =
        z h u x * dot (side h a T m u) (e h u x) x := by
      rw [dot,dot,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [e]
      field_simp
    rw [he,side_dot,level h _ _ _ hx hz]
    have hθ : tan ((foliation m a T).θ (z h u x)) = scaled m T (z h u x) := tan_arctan _
    rw [hθ]
    rfl
  have he : smoothGate.χ m (z h u x) = 0 := gate_zero m (le_of_not_gt hz)
  rw [side_dot,Y_dot,fluxAt,he,zero_mul,mul_zero,zero_mul,mul_zero,mul_zero]

theorem cross_jump (hx : u x = a) :
    jump h u (side h a T m u) (bank h (-a) (-T) m (fun y => -u y)) x =
      z h u x * paired smoothGate h a T u m x := by
  have hu : -u x = -a := congrArg Neg.neg hx
  have hd : dot (bank h (-a) (-T) m (fun y => -u y)) (fun i => D h i u x) x =
      - dot (side h (-a) (-T) m (fun y => -u y))
        (fun i => D h i (fun y => -u y) x) x := by
    simp only [dot,bank_eq h (-a) (-T) m (u := fun y => -u y) hu,
      D_neg,mul_neg,Finset.sum_neg_distrib,neg_neg]
  rw [jump_dot,hd,side_normal h a T m hx,
    side_normal h (-a) (-T) m (u := fun y => -u y) hu,z_neg,neg_neg,paired]
  ring

theorem cross_lower {δ : ℝ} (hd : 0 < δ) (hm : 2 < ((m:ℝ)+1)*δ) (hx : u x = a) :
    z h u x ^ 3 - 2 * δ^3 <
      jump h u (side h a T m u) (bank h (-a) (-T) m (fun y => -u y)) x := by
  rw [cross_jump h a T m hx]
  by_cases hz : 0 < z h u x
  · have hk : Matches T (mask m (z h u x)) (scaled m T (z h u x))
        (scaled m (-T) (z h u x)) :=
      ⟨mask_pos m hz,mask_le _ _,scaled_eq m T hz,scaled_eq m (-T) hz⟩
    rw [paired_formula]
    rcases lt_or_ge (z h u x) δ with hs|hs
    · rw [hk.flux_eq]
      have hl := pow_lt_pow_left₀ hs hz.le (by decide : (3:ℕ) ≠ 0)
      apply lt_of_lt_of_le _ (mul_nonneg hz.le
        (mul_nonneg (smoothGate.mem _ _).1 (mul_nonneg (sq_nonneg _) hk.W_pos.le)))
      linarith only [hl,pow_pos hd 3]
    have hf := hm.trans_le (mul_le_mul_of_nonneg_left hs (by positivity))
    have hg : smoothGate.χ m (z h u x) = 1 := gate_full m hf.le
    have hu' : mask m (z h u x) = 1 := smoothTransition.one_of_one_le (by linarith)
    rw [hu'] at hk
    rw [hg,hk.exact]
    linarith only [pow_pos hd 3]
  have hz' : z h u x = 0 := le_antisymm (le_of_not_gt hz) (sqrt_nonneg _)
  rw [hz',zero_mul]
  linarith only [pow_pos hd 3]

end Henrot.Euclid
#print axioms Henrot.Euclid.jump_layer
#print axioms Henrot.Euclid.cross_lower
end

/-! The combined smooth field has nonnegative integrated divergence,
including cuts that meet the exterior tangentially. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {x : Point n} {u : Point n → ℝ} {Ω : Set (Point n)}
  (h a T : ℝ) (m j : ℕ)

def middle (s : ℝ) := 1-gateFun j (a-s)-gateFun j (-a- -s)

theorem middle_bounds (s : ℝ) : 0 ≤ middle a j s ∧ middle a j s ≤ 1 := by
  unfold middle
  have hl := gate_mem j (a-s)
  have hr := gate_mem j (-a- -s)
  rcases le_total a s with hs|hs
  · rw [gate_zero j (sub_nonpos.mpr hs)]
    constructor <;> linarith
  rw [gate_zero j (sub_nonpos.mpr (neg_le_neg hs))]
  constructor <;> linarith

theorem middle_cont : Continuous (middle a j) :=
  (continuous_const.sub ((gate_smooth j).continuous.comp (continuous_const.sub continuous_id))).sub
    ((gate_smooth j).continuous.comp (continuous_const.sub continuous_id.neg))

theorem middle_zero {s : ℝ} (hs : s ≠ a) : ∀ᶠ j in atTop, middle a j s = 0 := by
  rcases lt_or_gt_of_ne hs with h|h
  · filter_upwards [dilation (u := 2) (sub_pos.mpr h)] with j hj
    rw [middle,gate_full j hj.le,gate_zero j (sub_nonpos.mpr (neg_le_neg h.le))]
    ring
  filter_upwards [dilation (u := 2) (sub_pos.mpr (neg_lt_neg h))] with j hj
  rw [middle,gate_zero j (sub_nonpos.mpr h.le),gate_full j hj.le]
  ring

def common (u : Point n → ℝ) : Vector n := bank h (-a) (-T) m (fun y => -u y)

def blend (u : Point n → ℝ) : Vector n := fun i x =>
  common h a T m u i x +
    piece j a u (side h a T m u) (common h a T m u) i x +
    piece j (-a) (fun y => -u y) (side h (-a) (-T) m (fun y => -u y)) (common h a T m u) i x

theorem common_smooth (hu : ContDiff ℝ ∞ u) : smoothVec (common h a T m u) :=
  bank_smooth h (-a) (-T) m hu.neg

theorem blend_smooth (hu : ContDiff ℝ ∞ u) : smoothVec (blend h a T m j u) :=
  ((common_smooth h a T m hu).add
    (piece_smooth j hu (side_ext h a T m hu) (common_smooth h a T m hu))).add
      (piece_smooth j hu.neg (side_ext h (-a) (-T) m hu.neg) (common_smooth h a T m hu))

theorem blend_out (b : Rounded Ω) (hh : 0 < h) (hu : ContDiff ℝ ∞ u)
    (hn : b.Neumann h u) :
    0 ≤ ∫ x in Ω, div h (blend h a T m j u) x := by
  apply b.divergence_nonneg hh (blend_smooth h a T m j hu)
  intro x hx
  have hn' : b.Neumann h (fun y => -u y) := by
    intro y hy
    unfold normalD
    simp only [D_neg,neg_mul,Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (hn y hy)
  have hq : 0 ≤ dot (common h a T m u) (gradient b.F x) x :=
    bank_wall h (-a) (-T) m b hh hu.neg hn' hx
  have hl := side_wall h a T m b hh hu hn hx
  have hr := side_wall h (-a) (-T) m b hh hu.neg hn' hx
  have hp := add_nonneg
    (add_nonneg (mul_nonneg (middle_bounds a j (u x)).1 hq)
      (mul_nonneg (gate_mem j (a-u x)).1 hl))
    (mul_nonneg (gate_mem j (-a- -u x)).1 hr)
  unfold blend
  rw [dot_add,dot_add,dot_piece,dot_piece]
  unfold middle at hp
  linarith only [hp]

theorem blend_formula (hu : ContDiff ℝ ∞ u) (x : Point n) :
    div h (blend h a T m j u) x =
      gateFun j (a-u x) * div h (side h a T m u) x +
      gateFun j (-a- -u x) * div h (side h (-a) (-T) m (fun y => -u y)) x +
      middle a j (u x) * div h (common h a T m u) x -
      deriv (gateFun j) (a-u x) * jump h u (side h a T m u) (common h a T m u) x -
      deriv (gateFun j) (-a- -u x) * jump h (fun y => -u y)
        (side h (-a) (-T) m (fun y => -u y)) (common h a T m u) x := by
  have hq := common_smooth h a T m hu
  have hl := side_ext h a T m hu
  have hr := side_ext h (-a) (-T) m hu.neg
  have hs := piece_smooth j hu hl hq
  have ht := piece_smooth j hu.neg hr hq
  unfold blend middle
  rw [div_add_at h (hq.add hs) ht,div_add_at h hq hs,div_piece h j hu hl hq,
    div_piece h j hu.neg hr hq]
  ring

end Henrot.Euclid
#print axioms Henrot.Euclid.blend_out
#print axioms Henrot.Euclid.blend_formula
end

/-! A continuous upper estimate on each active half. The radial error
vanishes also on the critical set, regardless of its volume. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {x : Point n} {u : Point n → ℝ} {Ω : Set (Point n)}
  (h a T : ℝ) (m j : ℕ)

def allowance (u : Point n → ℝ) (y : Point n) := coeff (-T) *
  (gateFun j (a-u y) * z h u y ^ 2 + correction smoothGate h T u m y)

theorem correction_cont (hu : ContDiff ℝ ∞ u) :
    Continuous (correction smoothGate h T u m) :=
  (((z_cont h hu).mul (((smoothGate.smooth m).continuous_deriv le_rfl).comp
    (z_cont h hu))).abs).mul (budget_cont h T hu)

theorem correction_nonneg (u : Point n → ℝ) (x : Point n) :
    0 ≤ correction smoothGate h T u m x := by
  have hz : 0 ≤ z h u x := sqrt_nonneg _
  have hs : 0 ≤ hessSq (M h u x) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha := A_pos T
  have hb := B_pos T
  unfold correction budget
  positivity

theorem correction_vanish (ho : IsDomain Ω) (hu : ContDiff ℝ ∞ u) :
    Tendsto (fun m => ∫ x in Ω, correction smoothGate h T u m x) atTop (𝓝 0) := by
  have hc := z_cont h hu
  have hi := int_compact ho (budget_cont h T hu)
  let r := fun m x => |z h u x * deriv (smoothGate.χ m) (z h u x)|
  have h₁ : ∀ m, AEStronglyMeasurable (r m) (volume.restrict Ω) :=
    fun m => (hc.mul (((smoothGate.smooth m).continuous_deriv le_rfl).comp hc)).abs.aestronglyMeasurable
  have he : ∀ᵐ x ∂volume.restrict Ω, ∀ᶠ m in atTop, r m x = 0 := by
    apply Eventually.of_forall
    intro x
    by_cases hz : 0 < z h u x
    · exact (smoothGate.limit _ hz).mono fun m hm => by simp only [r,hm.2,mul_zero,abs_zero]
    have he : z h u x = 0 := le_antisymm (le_of_not_gt hz) (sqrt_nonneg _)
    exact Eventually.of_forall fun m => by simp only [r,he,zero_mul,abs_zero]
  have hs := bounded_weight_limit hi h₁ (b := smoothGate.C) (fun m x => by
    unfold r; rw [abs_abs]; exact smoothGate.slope _ _) he
  rw [zero_mul] at hs
  exact hs

theorem side_div (hu : ContDiff ℝ ∞ u) (ha : u x < a)
    (he : lap h u =ᶠ[𝓝 x] fun y => -u y) :
    div h (side h a T m u) x ≤ coeff (-T) *
      (z h u x ^ 2 + correction smoothGate h T u m x) := by
  let f := foliation m a T
  have h₀ : div h (side h a T m u) x = coeff (-T) *
      div h (Y h f smoothGate m u) x := by
    unfold div side
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hd := ((Y_extends h f smoothGate m univ hu).smooth
      hu.continuous ha i).differentiableAt one_ne_zero
    rw [D_mul h i (differentiableAt_const (coeff (-T))) hd,D_const,mul_zero,add_zero]
  rw [h₀]
  apply mul_le_mul_of_nonneg_left _ (coeff_pos _).le
  by_cases hz : 0 < z h u x
  · have hp : (u x,z h u x) ∈ f.interiorDomain := ⟨ha,hz⟩
    have hd := div_bound h f hu he hp
    rw [div_Y h f smoothGate m hu.contDiffAt hp]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left (hd.1.trans (sub_le_self _ hd.2))
        (smoothGate.mem m _).1).trans (mul_le_of_le_one_left (sq_nonneg _) (smoothGate.mem m _).2)
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (radial_budget h m a T ha.le hz) (abs_nonneg _)
  obtain ⟨δ,hδ,hY⟩ := Y_zero h f smoothGate m u
  have h₁ : div h (Y h f smoothGate m u) x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hr : Y h f smoothGate m u i =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(z_cont h hu).continuousAt.preimage_mem_nhds
        (gt_mem_nhds ((le_of_not_gt hz).trans_lt hδ))] with y hy
      exact hY _ hy.le _
    exact (D_congr h i hr).trans (D_const h i 0 x)
  rw [h₁]
  exact add_nonneg (sq_nonneg _) (correction_nonneg _ _ _ _ _)

theorem allowance_upper (hu : ContDiff ℝ ∞ u) (he : lap h u =ᶠ[𝓝 x] fun y => -u y) :
    gateFun j (a-u x) * div h (side h a T m u) x ≤ allowance h a T m j u x := by
  have hc := correction_nonneg h T m u x
  have hp := coeff_pos (-T)
  unfold allowance
  rcases lt_or_ge (u x) a with ha|ha
  · apply (mul_le_mul_of_nonneg_left (side_div h a T m hu ha he) (gate_mem j _).1).trans
    rw [mul_left_comm,mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_left hc (gate_mem j _).2)) hp.le
  rw [gate_zero j (sub_nonpos.mpr ha),zero_mul,zero_mul,zero_add]
  exact mul_nonneg hp.le hc

theorem allowance_cont (hu : ContDiff ℝ ∞ u) : Continuous (allowance h a T m j u) :=
  continuous_const.mul ((((gate_smooth j).continuous.comp (continuous_const.sub hu.continuous)).mul
    ((z_cont h hu).pow 2)).add (correction_cont h T m hu))

theorem allowance_bound {c : ℝ} (hc : 0 < c) (ho : IsDomain Ω) (hu : ContDiff ℝ ∞ u) :
    (∫ x in Ω, allowance (1/√c) a T m j u x) ≤ coeff (-T) *
      ((∫ x, height u c x ^ 2 ∂below Ω u c a) +
        (∫ x in Ω, correction smoothGate (1/√c) T u m x)) := by
  have hz := z_cont (1/√c) hu
  have hg := ((gate_smooth j).continuous.comp
    (show Continuous (fun x => a-u x) from continuous_const.sub hu.continuous)).fun_mul (hz.fun_pow 2)
  simp only [Function.comp_apply] at hg
  have hi := int_compact ho hg
  have hj := int_compact ho (hz.pow 2)
  unfold allowance
  rw [integral_const_mul,integral_add hi (int_compact ho (correction_cont _ T m hu))]
  apply mul_le_mul_of_nonneg_left _ (coeff_pos _).le
  apply add_le_add _ le_rfl
  let S := {x | x ∈ Ω ∧ u x < a ∧ 0 < z (1/√c) u x}
  have hS : S ⊆ Ω := fun _ h => h.1
  unfold below
  rw [←z_height hc]
  have he : ∀ x ∈ Ω \ S, gateFun j (a-u x) * z (1/√c) u x ^ 2 = 0 := by
    intro x hx
    rcases lt_or_ge (u x) a with h|h
    · have h₁ : ¬ 0 < z (1/√c) u x := fun hz => hx.2 ⟨hx.1,h,hz⟩
      have h₂ : z (1/√c) u x = 0 := le_antisymm (le_of_not_gt h₁) (sqrt_nonneg _)
      rw [h₂]; ring
    rw [gate_zero j (sub_nonpos.mpr h),zero_mul]
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.2.1.measurableSet hS he]
  exact integral_mono (hi.mono_set hS) (hj.mono_set hS) fun x =>
    mul_le_of_le_one_left (sq_nonneg _) (gate_mem j _).2

end Henrot.Euclid
#print axioms Henrot.Euclid.allowance_upper
#print axioms Henrot.Euclid.allowance_bound
#print axioms Henrot.Euclid.correction_vanish
end

/-! Both one-sided approximate identities have integral one and a
common linear size bound. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

def spanRad (j : ℕ) := 2 / ((j:ℝ)+1)
def pulse (L : Bool) (a : ℝ) (j : ℕ) (s : ℝ) :=
  deriv (gateFun j) (if L then a-s else s-a)

theorem span_pos (j : ℕ) : 0 < spanRad j := by unfold spanRad; positivity

theorem span_tend : Tendsto spanRad atTop (𝓝[>] 0) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds (x := (2:ℝ))).div_atTop ht,
    Eventually.of_forall span_pos⟩

theorem gate_deriv_upper (j : ℕ) (s : ℝ) :
    ‖deriv (gateFun j) s‖ ≤ ((j:ℝ)+1)*smoothGate.C := by
  rw [Real.norm_eq_abs,abs_of_nonneg (gate_nonneg_deriv _ _)]
  rcases lt_or_ge (((j:ℝ)+1)*s) 1 with h|h
  · rw [gate_deriv,curtain_below h,zero_mul]
    exact mul_nonneg (by positivity) smoothGate.nonneg
  have h₁ := mul_le_mul_of_nonneg_right h (gate_nonneg_deriv j s)
  have h₂ := (le_abs_self _).trans (show |s * deriv (gateFun j) s| ≤ smoothGate.C from
    smoothGate.slope j s)
  rw [one_mul,mul_assoc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

variable (L : Bool) (a : ℝ) (j : ℕ)

theorem pulse_cont : Continuous (pulse L a j) := by
  apply ((gate_smooth j).continuous_deriv le_rfl).comp
  cases L <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem pulse_bound (s : ℝ) : ‖pulse L a j s‖ ≤ ((j:ℝ)+1)*smoothGate.C :=
  gate_deriv_upper j _

theorem pulse_off {s : ℝ} (hs : s ∉ closedBall a (spanRad j)) : pulse L a j s = 0 := by
  by_contra hn
  obtain ⟨hp,hq⟩ := gate_layer j hn
  apply hs
  rw [mem_closedBall,Real.dist_eq,spanRad,le_div_iff₀ (by positivity),mul_comm]
  cases L
  · change 0 < s-a at hp
    rw [abs_of_pos hp]
    exact hq
  · change 0 < a-s at hp
    rw [abs_sub_comm,abs_of_pos hp]
    exact hq

theorem pulse_unit : (∫ s in closedBall a (spanRad j), pulse L a j s) = 1 := by
  let r := spanRad j
  have hr : 0 < r := span_pos j
  have hr' : 2 ≤ ((j:ℝ)+1)*r := by
    unfold r spanRad
    rw [mul_div_cancel₀ _ (by positivity)]
  have hl : a - r ≤ a + r := by linarith
  rw [Real.closedBall_eq_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hl]
  cases L
  · have he (s : ℝ) : HasDerivAt (fun y => gateFun j (y-a)) (pulse false a j s) s := by
      simpa only [pulse,Bool.false_eq_true,↓reduceIte,mul_one,Function.comp_def] using!
        (((gate_smooth j).differentiable one_ne_zero (s-a)).hasDerivAt.comp s
          ((hasDerivAt_id' s).sub_const a))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
      ((pulse_cont false a j).intervalIntegrable _ _),add_sub_cancel_left,
      gate_full j hr',gate_zero j (show a-r-a ≤ 0 by linarith),sub_zero]
  · have he (s : ℝ) : HasDerivAt (fun y => -gateFun j (a-y)) (pulse true a j s) s := by
      simpa only [pulse,↓reduceIte,mul_neg_one,neg_neg,Function.comp_def,Pi.neg_apply] using!
        (((gate_smooth j).differentiable one_ne_zero (a-s)).hasDerivAt.comp s
          ((hasDerivAt_id' s).const_sub a)).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
      ((pulse_cont true a j).intervalIntegrable _ _),sub_sub_cancel,
      gate_full j hr',gate_zero j (show a-(a+r) ≤ 0 by linarith)]
    ring

end Henrot
#print axioms Henrot.pulse_off
#print axioms Henrot.pulse_unit
end

/-! A volume comparison at positive slab width. The outer integral
requires only the weak interior equation and the pointwise wall trace. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

theorem cubic_slab {l r u v z t δ p q X Y : ℝ} (hl : l ≤ u) (hr : r ≤ v)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hx : p*(z^3-2*δ^3) ≤ X) (hy : q*(-(2*δ^3)) ≤ Y) (w : ℝ) :
    l+r+w-X-Y ≤ u+v+w+(2*δ^3+t^3/2)*p+2*δ^3*q-(3*t/2)*(p*z^2) := by
  linarith only [hl,hr,hx,hy,mul_nonneg hp (cubic_support hz ht)]

variable {n : ℕ} {u : Point n → ℝ} {Ω : Set (Point n)}
  (h a T : ℝ) (m j : ℕ) {δ t : ℝ}

def remainder (u : Point n → ℝ) (x : Point n) :=
  middle a j (u x) * div h (common h a T m u) x

theorem remainder_cont (hu : ContDiff ℝ ∞ u) : Continuous (remainder h a T m j u) :=
  ((middle_cont a j).comp hu.continuous).mul (div_cont h (common_smooth h a T m hu))

theorem slab_point (ho : IsDomain Ω) (hu : ContDiff ℝ ∞ u)
    (hd : 0 < δ) (hm : 2 < ((m:ℝ)+1)*δ) (ht : 0 ≤ t) :
    ∀ᶠ j in atTop, ∀ x ∈ Ω, (lap h u =ᶠ[𝓝 x] fun y => -u y) →
      div h (blend h a T m j u) x ≤
        allowance h a T m j u x + allowance h (-a) (-T) m j (fun y => -u y) x +
        remainder h a T m j u x + (2*δ^3+t^3/2)*pulse true a j (u x) +
        2*δ^3*pulse false a j (u x) - (3*t/2)*(pulse true a j (u x)*z h u x ^ 2) := by
  have hq := common_smooth h a T m hu
  have hK := ho.2.2.1.isCompact_closure
  have h₁ := jump_layer h hu (side_ext h a T m hu) hq hK
    (v := fun x => z h u x ^ 3 - 2*δ^3) (((z_cont h hu).pow 3).sub continuous_const)
    (fun _ _ hx => cross_lower h a T m hd hm hx)
  have h₂ := jump_layer h hu.neg (side_ext h (-a) (-T) m hu.neg) hq hK
    (v := fun _ => -(2*δ^3)) continuous_const (by
      intro x _ hx
      unfold common
      rw [same_jump h (-a) (-T) m (u := fun y => -u y) hx]
      exact neg_neg_of_pos (by positivity))
  filter_upwards [h₁,h₂] with j hj hj' x hx he
  have hn : lap h (fun y => -u y) =ᶠ[𝓝 x] fun y => - -u y :=
    he.mono fun y hy => (lap_neg h u y).trans (congrArg Neg.neg hy)
  rw [blend_formula h a T m j hu]
  have hs := cubic_slab (allowance_upper h a T m j hu he) (allowance_upper h (-a) (-T) m j hu.neg hn)
    (show 0 ≤ z h u x from sqrt_nonneg _) ht (gate_nonneg_deriv j (a-u x))
    (hj _ (subset_closure hx)) (hj' _ (subset_closure hx)) (remainder h a T m j u x)
  simp only [pulse,Bool.false_eq_true,↓reduceIte,remainder,neg_sub_neg] at hs ⊢
  exact hs

theorem integrate_slab {d f g w p q r : Point n → ℝ}
    (ho : IsDomain Ω) (hd : Continuous d) (hf : Continuous f) (hg : Continuous g)
    (hw : Continuous w) (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (he : 0 ≤ ∫ x in Ω, d x) (A B C : ℝ)
    (hs : ∀ᵐ x ∂volume.restrict Ω, d x ≤ f x + g x + w x + A*p x + B*q x - C*r x) :
    0 ≤ (∫ x in Ω, f x) + (∫ x in Ω, g x) + (∫ x in Ω, w x) +
      A*(∫ x in Ω, p x) + B*(∫ x in Ω, q x) - C*(∫ x in Ω, r x) := by
  have h₁ := int_compact ho hf
  have h₂ := int_compact ho hg
  have h₃ := int_compact ho hw
  have h₄ := (int_compact ho hp).const_mul A
  have h₅ := (int_compact ho hq).const_mul B
  have h₆ := (int_compact ho hr).const_mul C
  have ha := Integrable.fun_add h₁ h₂
  have hb := ha.fun_add h₃
  have hc := hb.fun_add h₄
  have he' := hc.fun_add h₅
  have hv := he.trans (integral_mono_ae (int_compact ho hd) (he'.sub' h₆) hs)
  rwa [integral_sub he' h₆,integral_add hc h₅,integral_add hb h₄,integral_add ha h₃,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul] at hv

end Henrot.Euclid
#print axioms Henrot.Euclid.slab_point
#print axioms Henrot.Euclid.integrate_slab
end

/-! Passage to Lebesgue points for both one-sided pulse families. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Metric

theorem pulse_norm (L : Bool) (a : ℝ) (j : ℕ) : (∫ s, pulse L a j s) = 1 := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ h => pulse_off L a j h)]
  exact pulse_unit L a j

theorem pulse_ae (L : Bool) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ a ∂volume, Tendsto (fun j => ∫ s, pulse L a j s * f s) atTop (𝓝 (f a)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hf] with a ha
  have ht := (ha.comp (Besicovitch.tendsto_filterAt volume a)).comp span_tend
  simp only [Function.comp_def] at ht
  refine tendsto_integral_smul_of_tendsto_average_norm_sub (g := pulse L a)
    (4*smoothGate.C) ht ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => hf.integrableOn_isCompact (isCompact_closedBall _ _)
  · exact tendsto_const_nhds.congr fun j => (pulse_norm L a j).symm
  · exact Eventually.of_forall fun j _ hx => Classical.byContradiction fun hn => hx (pulse_off L a j hn)
  apply Eventually.of_forall
  intro j x
  rw [Real.volume_real_closedBall (span_pos _).le,← Real.norm_eq_abs]
  apply (pulse_bound L a j x).trans_eq
  unfold spanRad
  field_simp
  ring

theorem pulse_interval (L : Bool) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (l r : ℝ) :
    ∀ᵐ a ∂volume.restrict (Ioo l r),
      Tendsto (fun j => ∫ s in Ioo l r, pulse L a j s * f s) atTop (𝓝 (f a)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (pulse_ae L hf)] with a ha ht
  have hc : Ioo l r ∈ 𝓝 a := isOpen_Ioo.mem_nhds ha
  obtain ⟨δ,hd,hδ⟩ := nhds_basis_closedBall.mem_iff.mp hc
  apply ht.congr'
  filter_upwards [dilation (u := 2) hd] with j hj
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have hi : spanRad j ≤ δ := (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hj.le)
  exact mul_eq_zero_of_left (pulse_off L a j (fun h => hs (hδ (closedBall_subset_closedBall hi h)))) _

end Henrot
#print axioms Henrot.pulse_interval
end

/-! A Lebesgue slice is specified entirely by volume tests. A possible
atom at zero is harmless because both pulses eventually miss zero. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff
variable {n : ℕ} {u : Point n → ℝ} {Ω : Set (Point n)} {c a p r : ℝ}

structure Spot (Ω : Set (Point n)) (u : Point n → ℝ) (c a p r : ℝ) : Prop where
  atomless : ∀ᵐ x ∂volume.restrict Ω, u x ≠ a
  lower : Tendsto (fun j => ∫ x in Ω, pulse true a j (u x)) atTop (𝓝 r)
  upper : Tendsto (fun j => ∫ x in Ω, pulse false a j (u x)) atTop (𝓝 r)
  weighted : Tendsto (fun j => ∫ x in Ω, pulse true a j (u x) * height u c x ^ 2) atTop (𝓝 p)

theorem ae_slices (Ω : Set (Point n)) (hu : Continuous u) :
    ∀ᵐ a ∂volume, ∀ᵐ x ∂volume.restrict Ω, u x ≠ a := by
  have hc := Measure.countable_meas_level_set_pos (μ := volume.restrict Ω) hu.measurable
  have he : ∀ᵐ a ∂volume, ¬ 0 < volume.restrict Ω {x | u x = a} := by
    rw [ae_iff]
    simpa only [not_not] using hc.measure_zero volume
  filter_upwards [he] with a ha
  rw [ae_iff]
  simpa only [ne_eq,not_not] using nonpos_iff_eq_zero.mp (le_of_not_gt ha)

theorem spots (hu : Continuous u) {P : Profile} {f : ℝ → ℝ} (hi : Integrable f)
    (hv : ∀ w : ℝ → ℝ, Continuous w → w 0 = 0 →
      (∫ x in Ω, w (u x)) = ∫ s in Ioo P.a P.b, w s * f s)
    (hw : ∀ w : ℝ → ℝ, Continuous w →
      (∫ x in Ω, w (u x) * height u c x ^ 2) = ∫ s in Ioo P.a P.b, w s * P.p s) :
    ∀ᵐ a ∂volume.restrict (Ioo P.a P.b), Spot Ω u c a (P.p a) (f a) := by
  have hz : ∀ᵐ a : ℝ ∂volume, a ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [pulse_interval true hi.locallyIntegrable P.a P.b,
    pulse_interval false hi.locallyIntegrable P.a P.b,
    pulse_interval true P.pc.locallyIntegrable P.a P.b,ae_restrict_of_ae hz,
    ae_restrict_of_ae (ae_slices Ω hu)] with a hl hr hw' ha hat
  have hm (L : Bool) : ∀ᶠ j in atTop, pulse L a j 0 = 0 := by
    filter_upwards [dilation (u := 2) (abs_pos.mpr ha)] with j hj
    apply pulse_off
    rw [Metric.mem_closedBall,Real.dist_eq,zero_sub,abs_neg,spanRad,not_le,
      div_lt_iff₀ (by positivity),mul_comm]
    exact hj
  refine ⟨hat,hl.congr' ?_,hr.congr' ?_,hw'.congr' ?_⟩
  · exact (hm true).mono fun j hj => (hv _ (pulse_cont true a j) hj).symm
  · exact (hm false).mono fun j hj => (hv _ (pulse_cont false a j) hj).symm
  exact Eventually.of_forall fun j => (hw _ (pulse_cont true a j)).symm

theorem Spot.thin (d : Spot Ω u c a p r) (ho : IsDomain Ω) (hu : Continuous u)
    {w : Point n → ℝ} (hw : Continuous w) :
    Tendsto (fun j => ∫ x in Ω, middle a j (u x) * w x) atTop (𝓝 0) := by
  have h := bounded_weight_limit (a := fun j x => middle a j (u x)) (c := 0)
    (b := 1) (int_compact ho hw)
    (fun j => ((middle_cont a j).comp hu).aestronglyMeasurable)
    (fun j x => by rw [abs_of_nonneg (middle_bounds _ _ _).1]; exact (middle_bounds _ _ _).2)
    (d.atomless.mono fun _ hx => middle_zero a hx)
  rwa [zero_mul] at h

end Henrot
#print axioms Henrot.spots
#print axioms Henrot.Spot.thin
end

/-! Remove the inner slab, the height regularization, then the tolerance,
in this order. There is no exchange of singular surface limits. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff

variable {n : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {c a p r y δ t : ℝ}
  (e : Eigen Ω u c) (b : Rounded Ω) (hu : ContDiff ℝ ∞ u)
  (hn : b.Neumann (1/√c) u)
  (d : Spot Ω u c a p r)
  (hl : (∫ x, height u c x ^ 2 ∂below Ω u c a) = y)
  (hr : (∫ x, height u c x ^ 2 ∂above Ω u c a) = 1-y)

def expense (Ω : Set (Point n)) (u : Point n → ℝ) (c y T : ℝ) (m : ℕ) :=
  coeff (-T)*(y+(∫ x in Ω, correction smoothGate (1/√c) T u m x)) +
  coeff T*((1-y)+(∫ x in Ω, correction smoothGate (1/√c) (-T) (fun y => -u y) m x))

include hu in
theorem expense_limit (ho : IsDomain Ω) (c y T : ℝ) :
    Tendsto (expense Ω u c y T) atTop (𝓝 (coeff (-T)*y+coeff T*(1-y))) := by
  have h₁ := ((tendsto_const_nhds (x := y)).add
    (correction_vanish (1/√c) T ho hu)).const_mul (coeff (-T))
  have h₂ := ((tendsto_const_nhds (x := 1-y)).add
    (correction_vanish (1/√c) (-T) ho hu.neg)).const_mul (coeff T)
  rw [add_zero] at h₁ h₂
  exact h₁.add h₂

include e b hu hn d hl hr
theorem remove_inner (T : ℝ) (m : ℕ) (hd : 0 < δ) (hm : 2 < ((m:ℝ)+1)*δ) (ht : 0 ≤ t) :
    0 ≤ expense Ω u c y T m + (2*δ^3+t^3/2)*r + 2*δ^3*r - (3*t/2)*p := by
  let h := 1/√c
  have hh : 0 < h := one_div_pos.mpr (sqrt_pos.mpr e.pos)
  have hw := d.thin e.domain hu.continuous (div_cont h (common_smooth h a T m hu))
  have he : Tendsto (fun j => ∫ x in Ω, remainder h a T m j u x) atTop (𝓝 0) := hw
  have hs := (((he.const_add (expense Ω u c y T m)).add
    (d.lower.const_mul (2*δ^3+t^3/2))).add (d.upper.const_mul (2*δ^3))).sub
      (d.weighted.const_mul (3*t/2))
  rw [add_zero] at hs
  apply ge_of_tendsto hs
  filter_upwards [slab_point h a T m e.domain hu hd hm ht] with j hj
  have h₁ : Continuous (fun x => pulse true a j (u x)) :=
    (pulse_cont true a j).comp hu.continuous
  have h₂ : Continuous (fun x => pulse false a j (u x)) :=
    (pulse_cont false a j).comp hu.continuous
  have hi := integrate_slab e.domain
    (div_cont h (blend_smooth h a T m j hu)) (allowance_cont h a T m j hu)
    (allowance_cont h (-a) (-T) m j hu.neg) (remainder_cont h a T m j hu)
    h₁ h₂ (h₁.mul ((z_cont h hu).pow 2)) (blend_out h a T m j b hh hu hn)
    (2*δ^3+t^3/2) (2*δ^3) (3*t/2) (by
      filter_upwards [ae_restrict_mem e.domain.2.1.measurableSet,
        local_equation e hu (Subset.rfl : Ω ⊆ Ω)] with x hx he'
      exact hj x hx he')
  have hL := allowance_bound a T m j e.pos e.domain hu
  have hR := allowance_bound (-a) (-T) m j e.pos e.domain hu.neg
  have hneg : height (fun x => -u x) c = height u c := by
    rw [←z_height e.pos,z_neg,z_height e.pos]
  rw [hl] at hL
  rw [neg_neg,below_neg e.pos,hneg,hr] at hR
  have h₃ : z h u = height u c := z_height e.pos u
  rw [h₃] at hi
  apply hi.trans
  exact sub_le_sub (add_le_add (add_le_add
    (add_le_add (add_le_add hL hR) le_rfl) le_rfl) le_rfl) le_rfl

theorem remove_height (T : ℝ) (hd : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ coeff (-T)*y+coeff T*(1-y) + (2*δ^3+t^3/2)*r + 2*δ^3*r - (3*t/2)*p := by
  have he := (((expense_limit hu e.domain c y T).add_const
    ((2*δ^3+t^3/2)*r)).add_const (2*δ^3*r)).sub_const ((3*t/2)*p)
  apply ge_of_tendsto he
  exact (dilation (u := 2) hd).mono fun m hm => remove_inner e b hu hn d hl hr T m hd hm ht

theorem volume_comparison (T : ℝ) (ht : 0 ≤ t) :
    0 ≤ t^3*r-3*t*p+2*(coeff (-T)*y+coeff T*(1-y)) := by
  let f := fun s : ℝ => t^3*r-3*t*p+2*(coeff (-T)*y+coeff T*(1-y)) + 8*s^3*r
  have hc : Continuous f := by unfold f; fun_prop
  have he : Tendsto f (𝓝[>] 0) (𝓝 (t^3*r-3*t*p+2*(coeff (-T)*y+coeff T*(1-y)))) := by
    simpa only [ContinuousWithinAt,f,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul,add_zero] using
      hc.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0)
  apply ge_of_tendsto he
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hs] with s hs'
  unfold f
  linarith only [remove_height e b hu hn d hl hr T hs' ht]

theorem sharp_volume (hp : 0 < p) (hy : 0 < y) (hy' : y < 1) :
    p^3 ≤ r * Phi y ^ 2 := by
  have hq := Phi_pos hy hy'
  have hs := volume_comparison e b hu hn d hl hr (contactT y)
    (show 0 ≤ Phi y / p by positivity)
  have he := Henrot.tangent (contactT y)
  have hT := T_between hy hy'
  have ha : angle (contactT y) = Henrot.T y := angle_of_level hT.1 hT.2
  rw [ha,Y_T] at he
  rw [show coeff (-contactT y)*y+coeff (contactT y)*(1-y) = Phi y from he] at hs
  have hv : 0 ≤ Phi y ^ 3*r - 3*Phi y*p^3 + 2*Phi y*p^3 := by
    convert mul_nonneg hs (show 0 ≤ p^3 by positivity) using 1
    field_simp
  apply le_of_mul_le_mul_left _ hq
  linarith only [hv]

end Henrot
#print axioms Henrot.remove_inner
#print axioms Henrot.sharp_volume
end
