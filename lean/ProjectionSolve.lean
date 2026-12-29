import Change

/-! A local graph inversion theorem. L(t) converts a transported jet
to the jet of the transported scalar. R(t) transports the weak equation.
The two constraints are complementary at t=0. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph
open scoped ContDiff InnerProductSpace Classical
variable {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def perp (K : Set H) : Submodule ℝ H where
  carrier := {x | ∀ v ∈ K, ⟪x,v⟫_ℝ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y h₁ h₂ v hv
    rw [inner_add_left,h₁ v hv,h₂ v hv,zero_add]
  smul_mem' := by
    intro c x h v hv
    rw [real_inner_smul_left,h v hv,mul_zero]

theorem projector (K : Set H) : ∃ P : H →L[ℝ] H,
    (∀ y ∈ K, P y = 0) ∧ (∀ y, (∀ z ∈ K, ⟪y,z⟫_ℝ = 0) → P y = y) := by
  have hc : IsClosed (perp K : Set H) := by
    change IsClosed {x | ∀ v ∈ K, ⟪x,v⟫_ℝ = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
  let : CompleteSpace (perp K) := hc.completeSpace_coe
  refine ⟨(perp K).subtypeL.comp (perp K).orthogonalProjectionOnto,?_,?_⟩
  · intro y hy
    have hh : y ∈ (perp K)ᗮ := (Submodule.mem_orthogonal _ _).mpr fun v hv => hv y hy
    rw [ContinuousLinearMap.comp_apply,(Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hh),map_zero]
  · exact fun y hy => (Submodule.starProjection_eq_self_iff (K := perp K)).mpr hy

theorem solve_near_zero {V : Set E} (hv : IsOpen V) (hv₀ : (0:E) ∈ V)
    (K : Set H) (L R : E → H →L[ℝ] H) (B : E → Z →L[ℝ] H)
    (hl : ∀ t ∈ V, ContDiffAt ℝ ∞ L t) (hr : ∀ t ∈ V, ContDiffAt ℝ ∞ R t)
    (hb : ∀ t ∈ V, ContDiffAt ℝ ∞ B t) (hl₀ : L 0 = 1) (hr₀ : R 0 = 1) :
    ∃ W : Set E, IsOpen W ∧ 0 ∈ W ∧ W ⊆ V ∧
      ∃ F : E → Z →L[ℝ] H, (∀ t ∈ W, ContDiffAt ℝ ∞ F t) ∧
        ∀ t ∈ W, ∀ y : H, ∀ z : Z, L t y ∈ K →
          (∀ w ∈ K, ⟪R t y,w⟫_ℝ = ⟪B t z,w⟫_ℝ) → y = F t z := by
  obtain ⟨P,hp,hq⟩ := projector K
  let Q : H →L[ℝ] H := 1 - P
  let A := fun t => P.comp (L t) + Q.comp (R t)
  have ha : ∀ t ∈ V, ContDiffAt ℝ ∞ A t := fun t ht =>
    (contDiffAt_const.clm_comp (hl t ht)).add (contDiffAt_const.clm_comp (hr t ht))
  have ha₀ : A 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [A,Q,hl₀,hr₀,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,sub_apply]
    abel
  have ha' : ContinuousOn A V := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  let W := V ∩ A ⁻¹' {a | IsUnit a}
  have hw : IsOpen W := ha'.isOpen_inter_preimage hv Units.isOpen
  have h₀ : 0 ∈ W := ⟨hv₀,show IsUnit (A 0) from ha₀.symm ▸ isUnit_one⟩
  refine ⟨W,hw,h₀,inter_subset_left,fun t => (Ring.inverse (A t)).comp (Q.comp (B t)),?_,?_⟩
  · intro t ht
    have h₁ : IsUnit (A t) := ht.2
    have h₂ : ContDiffAt ℝ ∞ Ring.inverse (A t) := contDiffAt_ringInverse ℝ h₁.unit
    exact (h₂.comp t (ha t ht.1)).clm_comp (contDiffAt_const.clm_comp (hb t ht.1))
  · intro t ht y z hy hz
    have h₁ : P (R t y - B t z) = R t y - B t z :=
      hq _ fun w hw' => by rw [inner_sub_left,hz w hw',sub_self]
    have h₂ : Q (R t y - B t z) = 0 := by
      rw [show Q = 1-P from rfl,sub_apply,ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,h₁,sub_self]
    have h₃ : A t y = Q (B t z) := by
      rw [map_sub,sub_eq_zero] at h₂
      unfold A
      rw [add_apply,ContinuousLinearMap.comp_apply,
        hp _ hy,zero_add,ContinuousLinearMap.comp_apply,h₂]
    change y = Ring.inverse (A t) (Q (B t z))
    rw [←h₃]
    change y = (Ring.inverse (A t) * A t) y
    rw [Ring.inverse_mul_cancel _ (show IsUnit (A t) from ht.2)]
    rfl

end Henrot.Slide
#print axioms Henrot.Slide.solve_near_zero
end
