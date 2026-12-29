import MotionInverse

/-! A compactly supported level-preserving motion through the identity
gives all the hypotheses needed in the change of variables. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V K : Set (Point n)} {T : Point n → Point n → Point n}

theorem jac_control (ho : IsDomain U) (h₀ : 0 ∈ V) (hr : Regular V T) (hs : T 0 = id) :
    ∀ᶠ t in 𝓝 (0:Point n), ∀ y ∈ U, 1/2 ≤ jac T t y := by
  have h : ∀ᶠ t in 𝓝 (0:Point n), ∀ y ∈ closure U, 1/2 ≤ jac T t y := by
    apply ho.2.2.1.isCompact_closure.eventually_forall_of_forall_eventually
    intro y hy
    have hv : jac T 0 y = 1 := by
      rw [jac,hs,fderiv_id,ContinuousLinearMap.det]
      exact LinearMap.det_id
    have hh : (1:ℝ)/2 < Function.uncurry (jac T) (0,y) := by
      change (1:ℝ)/2 < jac T 0 y
      rw [hv]
      norm_num
    exact ((hr.jac_smooth _ _ h₀ _ hy).continuousAt.eventually (lt_mem_nhds hh)).mono
      (fun _ hz => le_of_lt hz)
  exact h.mono fun _ ht _ hy => ht _ (subset_closure hy)

theorem build_flow (b : Rounded U) (hv : IsOpen V) (h₀ : (0:Point n) ∈ V) (hK : IsCompact K)
    (hr : Regular V T) (hs : T 0 = id) (hc : ∀ t ∈ V, ∀ y ∉ K, T t y = y)
    (hf : ∀ t ∈ V, ∀ y, b.F (T t y) = b.F y) :
    ∃ W : Set (Point n), W ⊆ V ∧ ∃ P : Flow U W, P.T = T := by
  obtain ⟨A,hA,ha,ha₀⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hv.mem_nhds h₀) (motion_small hv h₀ hK hr hs hc))
  have hav : A ⊆ V := hA.trans inter_subset_left
  have hsmall : ∀ t ∈ A, Small (T t) := fun _ ht => (hA ht).2
  have hreg : Regular A T := fun _ ht => hr _ (hav ht)
  have hinv := reverse_regular ha hreg hsmall
  have hbij (t) (ht : t ∈ A) :=
    small_bijective ((hreg.slice ht).differentiable (by simp)) (hsmall t ht)
  have hl (t) (ht : t ∈ A) : Function.LeftInverse (reverse T t) (T t) :=
    Function.leftInverse_invFun (hbij t ht).injective
  have hh (t) (ht : t ∈ A) : Function.RightInverse (reverse T t) (T t) :=
    Function.rightInverse_invFun (hbij t ht).surjective
  have hrev : reverse T 0 = id := by
    funext y
    simpa only [hs,id_eq] using hl _ ha₀ y
  obtain ⟨W,hW,hw,hw₀⟩ := _root_.mem_nhds_iff.mp (inter_mem (ha.mem_nhds ha₀)
    (inter_mem (jac_control b.domain ha₀ hreg hs) (jac_control b.domain ha₀ hinv hrev)))
  have hwa : W ⊆ A := hW.trans inter_subset_left
  have hmo (t) (ht : t ∈ W) (y) : T t y ∈ U ↔ y ∈ U := by
    rw [b.set,Set.mem_ofPred_eq,Set.mem_ofPred_eq,hf _ (hav (hwa ht))]
  refine ⟨W,hwa.trans hav,⟨T,reverse T,hw,hw₀,fun _ ht => hreg _ (hwa ht),
    fun _ ht => hinv _ (hwa ht),hs,hrev,fun _ ht => hl _ (hwa ht),fun _ ht => hh _ (hwa ht),
    fun t ht _ hy => (hmo t ht _).mpr hy,?_,fun _ ht => (hW ht).2.1,fun _ ht => (hW ht).2.2⟩,rfl⟩
  intro t ht y hy
  apply (hmo _ ht _).mp
  rwa [hh _ (hwa ht) _]

end Henrot.Slide
#print axioms Henrot.Slide.jac_control
#print axioms Henrot.Slide.build_flow
end
