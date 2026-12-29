import RegularInterface

/-!
# Compactly supported changes of coordinates preserving a smooth level function

Replace one transverse coordinate by the level function. In the resulting
chart G with local inverse H, translate the remaining coordinates by a
smoothly localized vector w. Use y + (H(G y + w) - H(G y)) for the global
formula. Outside the support, the two inverse evaluations agree without
any need for global smoothness of H. On the support, both arguments are
in the open set where H is a smooth local inverse.
-/

/-! ## Tangential Base -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {x : Point n} {p : Fin n}

theorem transverse (b : Rounded U) (hx : x ∈ frontier U) :
    ∃ p : Fin n, gradient b.F x p ≠ 0 := by
  by_contra! h
  apply b.regular hx
  ext v
  rw [grad_decomp]
  simp [h]

def chart (f : Point n → ℝ) (p : Fin n) (y : Point n) (i : Fin n) :=
  if i = p then f y else y i

theorem chart_smooth (hf : ContDiff ℝ ∞ f) (p : Fin n) :
    ContDiff ℝ ∞ (chart f p) := by
  apply contDiff_pi.2
  intro i
  by_cases hi : i = p
  · simpa only [chart,ite_eq_left hi] using hf
  · simp only [chart,ite_eq_right hi]
    exact contDiff_apply ℝ (fun _ => ℝ) i

theorem chart_regular (hf : ContDiff ℝ ∞ f) (hp : gradient f x p ≠ 0) :
    ∃ e : Point n ≃L[ℝ] Point n,
      HasFDerivAt (chart f p) (e : Point n →L[ℝ] Point n) x := by
  let L (i : Fin n) : Point n →L[ℝ] ℝ :=
    if i = p then fderiv ℝ f x else ContinuousLinearMap.proj i
  let A : Point n →L[ℝ] Point n := ContinuousLinearMap.pi L
  have hd : HasFDerivAt (chart f p) A x := by
    apply hasFDerivAt_pi''
    intro i
    change HasFDerivAt (fun y => chart f p y i) (L i) x
    by_cases hi : i = p
    · simp only [chart,L,ite_eq_left hi]
      exact (hf.differentiable (by simp) x).hasFDerivAt
    · simp only [chart,L,ite_eq_right hi]
      exact hasFDerivAt_apply i x
  have hk : LinearMap.ker A.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have he (i : Fin n) : L i v = 0 := congrFun hv i
    have hv' : v = v p • (Pi.single p 1 : Point n) := by
      ext i
      by_cases hi : i = p
      · subst i; simp
      · have hi' : v i = 0 := by simpa only [L,ite_eq_right hi,ContinuousLinearMap.proj_apply] using he i
        simp [hi,hi']
    have hz : fderiv ℝ f x v = 0 := by simpa only [L,ite_eq_left rfl] using he p
    rw [hv',map_smul,smul_eq_mul] at hz
    have hz' : v p = 0 := (mul_eq_zero.mp hz).resolve_right hp
    rw [hv',hz',zero_smul]
  exact ⟨ContinuousLinearEquiv.ofBijective A hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk),hd⟩

end Henrot.Extend
#print axioms Henrot.Extend.transverse
#print axioms Henrot.Extend.chart_regular
end

/-! ## Tangential Inverse -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {x : Point n} {p : Fin n}

theorem chart_inverse (hf : ContDiff ℝ ∞ f) (hp : gradient f x p ≠ 0) :
    ∃ H : Point n → Point n, (∀ᶠ y in 𝓝 x, H (chart f p y) = y) ∧
      ∀ᶠ q in 𝓝 (chart f p x), chart f p (H q) = q ∧ ContDiffAt ℝ ∞ H q := by
  obtain ⟨e,he⟩ := chart_regular hf hp
  have h : ContDiffAt ℝ ∞ (chart f p) x := (chart_smooth hf p).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let G := h.toOpenPartialHomeomorph (chart f p) he hn
  have hx : x ∈ G.source := h.mem_toOpenPartialHomeomorph_source he hn
  have hq : chart f p x ∈ G.target := h.image_mem_toOpenPartialHomeomorph_target he hn
  have hc : ContinuousAt G.symm (chart f p x) := (h.to_localInverse he hn).continuousAt
  have hg : Continuous (fun y => gradient f y p) :=
    (hf.continuous_fderiv hn).clm_apply continuous_const
  have hp' : ∀ᶠ y in 𝓝 x, gradient f y p ≠ 0 :=
    (isOpen_ne_fun hg continuous_const).mem_nhds hp
  have hh : ∀ᶠ q in 𝓝 (chart f p x), gradient f (G.symm q) p ≠ 0 := by
    have hleft : G.symm (chart f p x) = x := G.left_inv hx
    exact hc.eventually (hleft.symm ▸ hp')
  refine ⟨G.symm,?_,?_⟩
  · filter_upwards [G.open_source.mem_nhds hx] with y hy using G.left_inv hy
  filter_upwards [G.open_target.mem_nhds hq,hh] with q hq' hh'
  obtain ⟨d,hd⟩ := chart_regular hf hh'
  exact ⟨G.right_inv hq', G.contDiffAt_symm hq' hd (chart_smooth hf p).contDiffAt⟩

def displace (f : Point n → ℝ) (p : Fin n) (t y : Point n) :=
  chart f p y + chart (fun _ => 0) p t

theorem displace_smooth (hf : ContDiff ℝ ∞ f) (p : Fin n) :
    ContDiff ℝ ∞ (Function.uncurry (displace f p)) :=
  ((chart_smooth hf p).comp contDiff_snd).add ((chart_smooth contDiff_const p).comp contDiff_fst)

@[simp] theorem displace_zero (f : Point n → ℝ) (p : Fin n) (y : Point n) :
    displace f p 0 y = chart f p y := by
  unfold displace
  have h : chart (fun _ : Point n => 0) p 0 = 0 := by ext i; simp [chart]
  rw [h,add_zero]

end Henrot.Extend
#print axioms Henrot.Extend.chart_inverse
#print axioms Henrot.Extend.displace_smooth
end

/-! ## Tangential Tube -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {x : Point n} {p : Fin n}

structure Tube (f : Point n → ℝ) (p : Fin n) (x : Point n) where
  H : Point n → Point n
  ρ : ContDiffBump x
  left : ∀ y ∈ closedBall x ρ.rOut, H (chart f p y) = y
  right : ∀ t ∈ ball (0 : Point n) ρ.rOut, ∀ y ∈ closedBall x ρ.rOut,
    chart f p (H (displace f p t y)) = displace f p t y ∧
    ContDiffAt ℝ ∞ H (displace f p t y)

theorem tube_exists (hf : ContDiff ℝ ∞ f) (hp : gradient f x p ≠ 0) :
    Nonempty (Tube f p x) := by
  obtain ⟨H,h₁,h₂⟩ := chart_inverse hf hp
  have hz : Function.uncurry (displace f p) (0,x) = chart f p x := displace_zero _ _ _
  rw [← hz] at h₂
  have h₃ := (displace_smooth hf p).continuous.continuousAt.eventually h₂
  have hs : Tendsto Prod.snd (𝓝 ((0 : Point n),x)) (𝓝 x) := continuous_snd.continuousAt
  have h₄ : ∀ᶠ a in 𝓝 ((0 : Point n),x), H (chart f p a.2) = a.2 :=
    hs.eventually h₁
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h₄.and h₃)
  let ρ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨H,ρ,?_,?_⟩
  · intro y hy
    exact (hh (show ((0 : Point n),y) ∈ closedBall (0,x) r by
      rw [mem_closedBall,Prod.dist_eq]
      exact max_le (by simpa using hr.le) (mem_closedBall.mp hy))).1
  · intro t ht y hy
    exact (hh (show (t,y) ∈ closedBall (0,x) r by
      rw [mem_closedBall,Prod.dist_eq]
      exact max_le (mem_ball.mp ht).le (mem_closedBall.mp hy))).2

namespace Tube
variable (d : Tube f p x) {t y : Point n}

def transform (t y : Point n) := y +
  (d.H (displace f p (d.ρ y • t) y) - d.H (chart f p y))

theorem zero : d.transform 0 = id := by
  ext y i
  simp [transform]

theorem outside (t : Point n) (hy : y ∉ closedBall x d.ρ.rOut) : d.transform t y = y := by
  have h : d.ρ y = 0 := d.ρ.zero_of_le_dist
    (le_of_not_ge fun h => hy (mem_closedBall.mpr h))
  simp [transform,h]

theorem near (ht : t ∈ ball (0 : Point n) d.ρ.rOut) (y : Point n) :
    d.ρ y • t ∈ ball (0 : Point n) d.ρ.rOut := by
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg d.ρ.nonneg]
  rw [mem_ball,dist_zero_right] at ht
  exact (mul_le_of_le_one_left (norm_nonneg _) d.ρ.le_one).trans_lt ht

theorem transformed (ht : t ∈ ball (0 : Point n) d.ρ.rOut) (hy : y ∈ closedBall x d.ρ.rOut) :
    chart f p (d.transform t y) = displace f p (d.ρ y • t) y := by
  rw [transform,d.left y hy,← add_sub_assoc,add_sub_cancel_left]
  exact (d.right _ (d.near ht y) _ hy).1
end Tube

end Henrot.Extend
#print axioms Henrot.Extend.tube_exists
#print axioms Henrot.Extend.Tube.transformed
end

/-! ## Tangential Patch -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

namespace Tube
variable {x : Point n} {p : Fin n} (d : Tube f p x) {t y : Point n}

theorem smooth (hf : ContDiff ℝ ∞ f) (ht : t ∈ ball (0 : Point n) d.ρ.rOut) (y : Point n) :
    ContDiffAt ℝ ∞ (Function.uncurry d.transform) (t,y) := by
  by_cases hy : y ∈ closedBall x d.ρ.rOut
  · have hv : (0 : Point n) ∈ ball (0 : Point n) d.ρ.rOut := mem_ball_self d.ρ.rOut_pos
    have h₁ := (d.right _ (d.near ht y) _ hy).2
    have h₂ := (d.right _ hv _ hy).2
    rw [displace_zero] at h₂
    have h₃ : ContDiff ℝ ∞ (fun a : Point n × Point n => (d.ρ a.2 • a.1,a.2)) :=
      (((d.ρ.contDiff.comp contDiff_snd).smul contDiff_fst).prodMk contDiff_snd)
    have h₄ := (displace_smooth hf p).comp h₃
    have h₅ : ContDiff ℝ ∞ (fun a : Point n × Point n => chart f p a.2) :=
      (chart_smooth hf p).comp contDiff_snd
    exact contDiffAt_snd.add ((h₁.comp (t,y) h₄.contDiffAt).sub
      (h₂.comp (t,y) h₅.contDiffAt))
  · have he : Function.uncurry d.transform =ᶠ[𝓝 (t,y)] Prod.snd := by
      have ho : ∀ᶠ q in 𝓝 y, q ∉ closedBall x d.ρ.rOut :=
        isClosed_closedBall.isOpen_compl.mem_nhds hy
      have hs : Tendsto Prod.snd (𝓝 (t,y)) (𝓝 y) := continuous_snd.continuousAt
      filter_upwards [hs.eventually ho] with a ha using d.outside _ ha
    exact contDiffAt_snd.congr_of_eventuallyEq he

theorem preserve (ht : t ∈ ball (0 : Point n) d.ρ.rOut) (y : Point n) :
    f (d.transform t y) = f y := by
  by_cases hy : y ∈ closedBall x d.ρ.rOut
  · simpa [displace,chart]
      using congrFun (d.transformed ht hy) p
  rw [d.outside _ hy]

theorem translate {i : Fin n} (hi : i ≠ p) (ht : t ∈ ball (0 : Point n) d.ρ.rOut)
    (hy : y ∈ ball x d.ρ.rIn) : d.transform t y i = y i + t i := by
  have hy' := ball_subset_closedBall (ball_subset_ball d.ρ.rIn_lt_rOut.le hy)
  have he := congrFun (d.transformed ht hy') i
  rw [d.ρ.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul] at he
  simpa only [chart,displace,Pi.add_apply,ite_eq_right hi] using he
end Tube

theorem coordinates (b : Rounded U) {x : Point n} (hx : x ∈ frontier U) :
    ∃ T : Point n → Point n → Point n, ∃ p : Fin n, ∃ K V O : Set (Point n),
      IsCompact K ∧ IsOpen V ∧ (0 : Point n) ∈ V ∧ IsOpen O ∧ x ∈ O ∧ T 0 = id ∧
      (∀ t ∈ V, ∀ y, ContDiffAt ℝ ∞ (Function.uncurry T) (t,y)) ∧
      (∀ t ∈ V, ∀ y ∉ K, T t y = y) ∧
      (∀ t ∈ V, ∀ y, b.F (T t y) = b.F y) ∧
      (∀ i, i ≠ p → ∀ t ∈ V, ∀ y ∈ O, T t y i = y i + t i) := by
  obtain ⟨p,hp⟩ := transverse b hx
  obtain ⟨d⟩ := tube_exists b.smooth hp
  exact ⟨d.transform,p,closedBall x d.ρ.rOut,ball 0 d.ρ.rOut,ball x d.ρ.rIn,
    isCompact_closedBall _ _,isOpen_ball,mem_ball_self d.ρ.rOut_pos,isOpen_ball,
    mem_ball_self d.ρ.rIn_pos,d.zero,fun _ ht => d.smooth b.smooth ht,
    fun t _ _ hy => d.outside t hy,fun _ ht => d.preserve ht,
    fun _ hi _ ht _ hy => d.translate hi ht hy⟩

end Henrot.Extend
#print axioms Henrot.Extend.Tube.smooth
#print axioms Henrot.Extend.Tube.preserve
#print axioms Henrot.Extend.Tube.translate
#print axioms Henrot.Extend.coordinates
end
