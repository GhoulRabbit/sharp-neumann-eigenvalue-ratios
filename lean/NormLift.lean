import FirstMinimum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Attainment of the norm of an inclusion from compactness after
finitely many applications of its normal operator. -/
noncomputable section
namespace Henrot.Lift
open Real Set Filter Topology ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (S : E →L[ℝ] F)

def normal : E →L[ℝ] E := S† ∘L S

omit [CompleteSpace E] [CompleteSpace F] in
theorem extremizing (hn : ∃ u, S u ≠ 0) :
    ∃ x : ℕ → E, (∀ j, ‖x j‖ = 1) ∧ Tendsto (fun j => ‖S (x j)‖) atTop (𝓝 ‖S‖) := by
  let A := {t : ℝ | ∃ x : E, ‖x‖ = 1 ∧ ‖S x‖ = t}
  obtain ⟨u,hu⟩ := hn
  have hp : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hu (by rw [h,map_zero]))
  have hA : A.Nonempty := ⟨_,‖u‖⁻¹ • u,by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp],rfl⟩
  have hB : ∀ t ∈ A, t ≤ ‖S‖ := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [hx,mul_one] using S.le_opNorm x
  have hD : BddAbove A := ⟨_,hB⟩
  have hC : sSup A = ‖S‖ := by
    apply le_antisymm (csSup_le hA hB)
    obtain ⟨t,ht⟩ := hA
    obtain ⟨v,hv,rfl⟩ := ht
    have hz : 0 ≤ sSup A :=
      (norm_nonneg (S v)).trans (le_csSup hD ⟨v,hv,rfl⟩)
    exact opNorm_le_of_unit_norm hz fun x hx => le_csSup hD ⟨x,hx,rfl⟩
  obtain ⟨t,_,ht,hs⟩ := exists_seq_tendsto_sSup hA hD
  choose x hx he using hs
  rw [hC] at ht
  exact ⟨x,hx,by simp_rw [he]; exact ht⟩

theorem defect (x : E) (h : ‖x‖ = 1) :
    ‖normal S x - (‖S‖^2) • x‖^2 ≤ ‖S‖^4 - ‖S‖^2 * ‖S x‖^2 := by
  have hb : ‖normal S x‖ ≤ ‖S‖ * ‖S x‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using! (S†).le_opNorm (S x)
  have ha : ⟪normal S x,x⟫_ℝ = ‖S x‖^2 := by
    rw [normal,comp_apply,adjoint_inner_left,real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real,real_inner_smul_right,ha,norm_smul,h,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem power_defect (x : ℕ → E) (hx : ∀ j, ‖x j‖ = 1)
    (ht : Tendsto (fun j => ‖S (x j)‖) atTop (𝓝 ‖S‖)) (m : ℕ) :
    Tendsto (fun j => (normal S)^[m] (x j) - (‖S‖^2)^m • x j) atTop (𝓝 0) := by
  let a := ‖S‖^2
  have h₁ : Tendsto (fun j => normal S (x j) - a • x j) atTop (𝓝 0) := by
    have hh : Tendsto (fun j => ‖S‖^4 - ‖S‖^2 * ‖S (x j)‖^2) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := ‖S‖^4)).sub
        (tendsto_const_nhds (x := ‖S‖^2) |>.mul (ht.pow 2)) using 2
      ring
    have hb := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun j => sq_nonneg _) (fun j => defect S (x j) (hx j))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hb.sqrt
  induction m with
  | zero => simp
  | succ m ih =>
    have h₂ := ((normal S).continuous.tendsto 0).comp ih
    have h₃ := h₂.add (tendsto_const_nhds (x := a^m) |>.smul h₁)
    simp only [Function.comp_def, map_zero,smul_zero,add_zero] at h₃
    refine h₃.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [map_sub,map_smul,smul_sub,smul_smul,Function.iterate_succ_apply',pow_succ]
    change _ - a^m • normal S (x j) + (a^m • normal S (x j) - (a^m*a) • x j) = _
    abel

theorem attainment (hn : ∃ u, S u ≠ 0) (m : ℕ)
    (hc : ∀ x : ℕ → E, (∀ j, ‖x j‖ = 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : F,
        Tendsto (fun j => S ((normal S)^[m] (x (φ j)))) atTop (𝓝 v)) :
    ∃ u : E, ‖u‖ = 1 ∧ ‖S u‖ = ‖S‖ ∧ normal S u = ‖S‖^2 • u := by
  have hs : S ≠ 0 := by
    intro hz
    obtain ⟨u,hu⟩ := hn
    exact hu (by rw [hz]; rfl)
  have hp : 0 < ‖S‖ := norm_pos_iff.mpr hs
  let a := ‖S‖^2
  have ha : a ≠ 0 := (sq_pos_of_pos hp).ne'
  obtain ⟨x,hx,ht⟩ := extremizing S hn
  obtain ⟨φ,hφ,v,hv⟩ := hc x hx
  let z := x ∘ φ
  have hz (j) : ‖z j‖ = 1 := hx _
  have h₀ : Tendsto (fun j => ‖S (z j)‖) atTop (𝓝 ‖S‖) := ht.comp hφ.tendsto_atTop
  have h₁ := (S.continuous.tendsto 0).comp (power_defect S z hz h₀ m)
  simp only [Function.comp_def,map_sub,map_smul,map_zero] at h₁
  have h₂ : Tendsto (fun j => S (z j)) atTop (𝓝 ((a^m)⁻¹ • v)) := by
    have h := tendsto_const_nhds (x := (a^m)⁻¹) |>.smul (hv.sub h₁)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    change (a^m)⁻¹ • (S ((normal S)^[m] (z j)) - (S ((normal S)^[m] (z j)) - a^m • S (z j))) = S (z j)
    rw [sub_sub_cancel,inv_smul_smul₀ (pow_ne_zero m ha)]
  let u := a⁻¹ • (S†) ((a^m)⁻¹ • v)
  have h₃ : Tendsto (fun j => normal S (z j) - a • z j) atTop (𝓝 0) := by
    simpa only [Function.iterate_one,pow_one] using power_defect S z hz h₀ 1
  have h₄ : Tendsto z atTop (𝓝 u) := by
    have h := tendsto_const_nhds (x := a⁻¹) |>.smul
      (((S†).continuous.tendsto _ |>.comp h₂).sub h₃)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    change a⁻¹ • (normal S (z j) - (normal S (z j) - a • z j)) = z j
    rw [sub_sub_cancel,inv_smul_smul₀ ha]
  refine ⟨u,tendsto_nhds_unique h₄.norm ?_,tendsto_nhds_unique
    ((S.continuous.tendsto u |>.comp h₄).norm) h₀,?_⟩
  · simp_rw [hz]
    exact tendsto_const_nhds
  · apply sub_eq_zero.mp
    exact tendsto_nhds_unique (((normal S).continuous.tendsto _ |>.comp h₄).sub
      (tendsto_const_nhds (x := a) |>.smul h₄)) h₃

end Henrot.Lift
#print axioms Henrot.Lift.attainment
end
