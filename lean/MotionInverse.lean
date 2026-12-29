import SmallMoves

/-! Joint smoothness of the inverse family by the inverse function
theorem for (t,y) ↦ (t,T(t,y)). -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical

theorem inverse_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f g : E → E} {x : E}
    (h : ContDiffAt ℝ ∞ f x) (hi : Function.Injective (fderiv ℝ f x))
    (he : ∀ᶠ u in 𝓝 x, g (f u) = u) : ContDiffAt ℝ ∞ g (f x) := by
  have hs := (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ f x).toLinearMap)).mp hi
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
    ⟨hi,hs⟩).toContinuousLinearEquivOfContinuous (fderiv ℝ f x).continuous
  have hd : HasFDerivAt f (e : E →L[ℝ] E) x :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let H := h.toOpenPartialHomeomorph f hd hn
  have ht : f x ∈ H.target := h.image_mem_toOpenPartialHomeomorph_target hd hn
  have hl : H.symm (f x) = x := h.localInverse_apply_image hd hn
  have hc : ContinuousAt H.symm (f x) := H.symm.continuousAt ht
  rw [ContinuousAt,hl] at hc
  apply (h.to_localInverse hd hn).congr_of_eventuallyEq
  filter_upwards [H.open_target.mem_nhds ht,hc.eventually he] with y hy hh
  have hr : f (H.symm y) = y := H.right_inv hy
  rw [hr] at hh
  exact hh

variable {n : ℕ} {V : Set (Point n)} {T : Point n → Point n → Point n}

def total (T : Point n → Point n → Point n) (p : Point n × Point n) :=
  (p.1,T p.1 p.2)

theorem total_smooth (hr : Regular V T) {t : Point n} (ht : t ∈ V) (y : Point n) :
    ContDiffAt ℝ ∞ (total T) (t,y) := contDiffAt_fst.prodMk (hr t ht y)

theorem total_inj (hr : Regular V T) {t : Point n} (ht : t ∈ V) (h : Small (T t))
    (y : Point n) : Function.Injective (fderiv ℝ (total T) (t,y)) := by
  have hd := ((total_smooth hr ht y).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hr.slice ht).differentiable (by simp) y).hasFDerivAt
  have hz : HasFDerivAt (fun w : Point n => (t,w))
      ((0 : Point n →L[ℝ] Point n).prod (ContinuousLinearMap.id ℝ (Point n))) y :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := (hd.comp y (f := fun w => (t,w)) hz).unique
    ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk h₂)
  have h₀ (w : Point n × Point n) :
      (fderiv ℝ (total T) (t,y) w).1 = w.1 := by
    have h₁ := ((ContinuousLinearMap.fst ℝ (Point n) (Point n)).hasFDerivAt.comp (t,y) hd).unique
      (ContinuousLinearMap.fst ℝ (Point n) (Point n)).hasFDerivAt
    exact DFunLike.congr_fun h₁ w
  have h₃ (w : Point n × Point n) (hw : fderiv ℝ (total T) (t,y) w = 0) : w = 0 := by
    obtain ⟨a,c⟩ := w
    have ha := h₀ (a,c)
    rw [hw] at ha
    change 0 = a at ha
    subst a
    have hc : fderiv ℝ (total T) (t,y) (0,c) = (0,fderiv ℝ (T t) y c) :=
      DFunLike.congr_fun he c
    rw [hc] at hw
    have hq : fderiv ℝ (T t) y c = 0 := congrArg Prod.snd hw
    rw [h.kernel y c hq]
    rfl
  exact fun a c he' => sub_eq_zero.mp (h₃ (a-c) (by rw [map_sub,he',sub_self]))

def reverse (T : Point n → Point n → Point n) (t : Point n) :=
  Function.invFun (T t)

theorem reverse_regular (hv : IsOpen V) (hr : Regular V T)
    (hs : ∀ t ∈ V, Small (T t)) : Regular V (reverse T) := by
  have hb (t) (ht : t ∈ V) := small_bijective ((hr.slice ht).differentiable (by simp)) (hs _ ht)
  intro t ht y
  obtain ⟨z,rfl⟩ := (hb t ht).surjective y
  have he : ∀ᶠ p in 𝓝 (t,z), total (reverse T) (total T p) = p := by
    filter_upwards [continuousAt_fst.eventually (hv.mem_nhds ht)] with p hp
    exact Prod.ext rfl (Function.leftInverse_invFun (hb _ hp).injective p.2)
  have h := inverse_smooth (total_smooth hr ht z) (total_inj hr ht (hs t ht) z) he
  exact contDiffAt_snd.comp _ h

end Henrot.Slide
#print axioms Henrot.Slide.reverse_regular
end
