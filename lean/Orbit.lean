import NormLift
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Density of the initial values of infinite backward orbits of the
normal operator in its range. Successive preimages are corrected with
a geometric error. The argument does not require the spectral theorem. -/
noncomputable section
namespace Henrot.Lift
open Real Set Filter Topology ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (S : E →L[ℝ] F)

def orbits : Submodule ℝ (ℕ → E) where
  carrier := {z | ∀ j, normal S (z (j+1)) = z j}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy j
    simp only [Pi.add_apply,map_add,hx j,hy j]
  smul_mem' := by
    intro r x hx j
    simp only [Pi.smul_apply,map_smul,hx j]

instance completeOrbits : CompleteSpace (orbits S) := by
  have h : IsClosed (orbits S : Set (ℕ → E)) := by
    change IsClosed {z : ℕ → E | ∀ j, normal S (z (j+1)) = z j}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_eq ((normal S).continuous.comp (continuous_apply _)) (continuous_apply _)
  exact h.completeSpace_coe

theorem orbit_step (q : orbits S) (j : ℕ) : normal S (q.val (j+1)) = q.val j :=
  q.property j

theorem contract (hs : ‖S‖ ≤ 1) (x y : E) :
    dist (normal S x) (normal S y) ≤ dist x y := by
  have hh : ‖normal S‖ ≤ 1 := by
    rw [normal,norm_adjoint_comp_self]
    nlinarith only [norm_nonneg S,hs]
  rw [dist_eq_norm,←map_sub,dist_eq_norm]
  exact ((normal S).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hh)

theorem contract_pow (hs : ‖S‖ ≤ 1) (m : ℕ) (x y : E) :
    dist ((normal S)^[m] x) ((normal S)^[m] y) ≤ dist x y := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (contract S hs _ _).trans ih

theorem advance (hs : ‖S‖ ≤ 1) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, dist (normal S x) (normal S (normal S y)) < ε := by
  let M := LinearMap.range (normal S).toLinearMap
  let V := M.topologicalClosure
  let : CompleteSpace V := M.isClosed_topologicalClosure.completeSpace_coe
  let p : E := V.orthogonalProjectionOnto x
  have hv : normal S (x-p) ∈ V := M.le_topologicalClosure ⟨x-p,rfl⟩
  have hh : ⟪normal S (x-p),x-p⟫_ℝ = 0 :=
    Submodule.sub_starProjection_mem_orthogonal (K := V) x _ hv
  rw [normal,comp_apply,adjoint_inner_left,real_inner_self_eq_norm_sq] at hh
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have he : normal S x = normal S p := by
    apply sub_eq_zero.mp
    rw [←map_sub,normal,comp_apply,hz,map_zero]
  have hp : p ∈ closure (M : Set E) := (V.orthogonalProjectionOnto x).property
  obtain ⟨z,⟨y,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hp ε hε
  refine ⟨y,?_⟩
  rw [he]
  exact (contract S hs p _).trans_lt h

theorem approximate (hs : ‖S‖ ≤ 1) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : orbits S, dist (normal S x) (w.val 0) ≤ ε := by
  choose next hnext using fun (j : ℕ) (y : E) =>
    advance S hs y (show 0 < ε / 2 / (2:ℝ)^j by positivity)
  let v : ℕ → E := Nat.rec x next
  let f := fun (k j : ℕ) => (normal S)^[j] (normal S (v (k+j)))
  have hd (k j : ℕ) : dist (f k j) (f k (j+1)) ≤ ε / 2 / (2:ℝ)^j := by
    unfold f
    rw [Function.iterate_succ_apply,←Nat.add_assoc]
    refine (contract_pow S hs j _ _).trans ((hnext (k+j) (v (k+j))).le.trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  choose q hq using fun k => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (hd k))
  have h (k : ℕ) : normal S (q (k+1)) = q k := by
    have t₁ := ((normal S).continuous.tendsto _).comp (hq (k+1))
    have t₂ := (hq k).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique t₁
    refine t₂.congr' (Eventually.of_forall fun j => ?_)
    change f k (j+1) = normal S (f (k+1) j)
    unfold f
    rw [Function.iterate_succ_apply',show k+(j+1)=k+1+j by omega]
  exact ⟨⟨q,h⟩,dist_le_of_le_geometric_two_of_tendsto₀ (hd 0) (hq 0)⟩

end Henrot.Lift
#print axioms Henrot.Lift.advance
#print axioms Henrot.Lift.approximate
end

/-! A Baire category argument converts a qualitative condition on
infinite backward orbits into compactness after finite iteration. -/
noncomputable section
namespace Henrot.Lift
open Real Set Filter Topology ContinuousLinearMap
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (S : E →L[ℝ] F)

def extend (q : orbits S) : orbits S :=
  ⟨fun j => Nat.casesOn j (normal S (q.val 0)) q.val, by
    intro j
    cases j with
    | zero => rfl
    | succ j => exact orbit_step S q j⟩

theorem extend_zero (q : orbits S) (m : ℕ) :
    ((extend S)^[m] q).val 0 = (normal S)^[m] (q.val 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ih]
    rfl

theorem extend_bound (hs : ‖S‖ ≤ 1) (q : orbits S) (hq : ‖q.val 0‖ ≤ 2)
    (m : ℕ) : ∀ j ≤ m, ‖((extend S)^[m] q).val j‖ ≤ 2 := by
  induction m with
  | zero =>
    intro j hj
    rw [show j=0 by omega]
    exact hq
  | succ m ih =>
    intro j hj
    rw [Function.iterate_succ_apply']
    cases j with
    | zero =>
      change ‖normal S (((extend S)^[m] q).val 0)‖ ≤ 2
      have h := contract S hs (((extend S)^[m] q).val 0) 0
      rw [map_zero,dist_zero_right,dist_zero_right] at h
      exact h.trans (ih 0 (Nat.zero_le m))
    | succ j => exact ih j (by omega)

theorem orb_neighborhood (p : orbits S) (U : Set (orbits S)) (h : U ∈ 𝓝 p) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q : orbits S, (∀ j ≤ m, ‖q.val j‖ ≤ 2) →
      p + δ • q ∈ U := by
  by_contra! hh
  let r := fun j : ℕ => (1:ℝ)/(j+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose q hq hn using fun j => hh j (r j) (by unfold r; positivity)
  have hz : Tendsto (fun j => r j • q j) atTop (𝓝 (0 : orbits S)) := by
    rw [tendsto_subtype_rng,tendsto_pi_nhds]
    intro k
    change Tendsto (fun j => r j • (q j).val k) atTop (𝓝 (0:E))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun j => ‖r j‖ * 2) atTop (𝓝 0) := by
      simpa only [norm_zero,zero_mul] using hr.norm.mul (tendsto_const_nhds (x := (2:ℝ)))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hq j k hj) (norm_nonneg _)
  have ht := (tendsto_const_nhds (x := p)).add hz
  rw [add_zero] at ht
  exact (ht.eventually h).exists.elim fun j hj => hn j hj

theorem orb_limit (hs : ‖S‖ ≤ 1) (K : Set F) (hc : IsClosed K)
    (p : orbits S) (m : ℕ) (δ : ℝ)
    (hh : ∀ q : orbits S, (∀ j ≤ m, ‖q.val j‖ ≤ 2) → S ((p + δ • q).val 0) ∈ K)
    (x : E) (hx : ‖x‖ = 1) :
    S (p.val 0) + δ • S ((normal S)^[m+1] x) ∈ K := by
  let r := fun j : ℕ => (1:ℝ)/(j+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose q hq using fun j => approximate S hs x (show 0 < r j by unfold r; positivity)
  have ht : Tendsto (fun j => (q j).val 0) atTop (𝓝 (normal S x)) :=
    tendsto_const_nhds.congr_dist (squeeze_zero (fun _ => dist_nonneg) hq hr)
  have hb : ‖normal S x‖ ≤ 1 := by
    simpa only [map_zero,dist_zero_right,hx] using contract S hs x 0
  have h₀ := ht.norm.eventually (gt_mem_nhds (lt_of_le_of_lt hb (by norm_num : (1:ℝ)<2)))
  have h₁ := (((S.continuous.comp ((normal S).continuous.iterate m)).tendsto _).comp ht)
  have h₂ := (tendsto_const_nhds (x := S (p.val 0))).add
    ((tendsto_const_nhds (x := δ)).smul h₁)
  rw [Function.iterate_succ_apply]
  apply hc.mem_of_tendsto h₂
  filter_upwards [h₀] with j hj
  have h := hh _ (extend_bound S hs (q j) hj.le m)
  change S (p.val 0 + δ • (((extend S)^[m] (q j)).val 0)) ∈ K at h
  rw [map_add,map_smul,extend_zero] at h
  exact h

theorem orbit_max (hs : ‖S‖ ≤ 1) (hn : ∃ u, S u ≠ 0)
    (K : ℕ → Set F) (hc : ∀ j, IsCompact (K j))
    (hh : ∀ q : orbits S, ∃ j, S (q.val 0) ∈ K j) :
    ∃ u : E, ‖u‖ = 1 ∧ ‖S u‖ = ‖S‖ ∧ normal S u = ‖S‖^2 • u := by
  let hu : (uniformity (orbits S)).IsCountablyGenerated := by
    change (Filter.comap (fun t : orbits S × orbits S => (t.1.val,t.2.val))
      (uniformity (ℕ → E))).IsCountablyGenerated
    infer_instance
  let D := fun j => {q : orbits S | S (q.val 0) ∈ K j}
  have hd (j) : IsClosed (D j) := (hc j).isClosed.preimage
    (S.continuous.comp ((continuous_apply 0).comp continuous_subtypeVal))
  have he : ⋃ j, D j = univ := by
    apply eq_univ_of_forall
    intro q
    exact mem_iUnion.mpr (hh q)
  obtain ⟨j,p,hp⟩ := nonempty_interior_of_iUnion_of_closed hd he
  obtain ⟨m,δ,hδ,h⟩ := orb_neighborhood S p (D j) (mem_interior_iff_mem_nhds.mp hp)
  apply attainment S hn (m+1)
  intro x hx
  obtain ⟨v,_,φ,hφ,ht⟩ := (hc j).tendsto_subseq
    (fun k => orb_limit S hs (K j) (hc j).isClosed p m δ h (x k) (hx k))
  refine ⟨φ,hφ,δ⁻¹ • (v-S (p.val 0)),?_⟩
  have h₁ := (tendsto_const_nhds (x := δ⁻¹)).smul
    (ht.sub (tendsto_const_nhds (x := S (p.val 0))))
  apply h₁.congr'
  filter_upwards with k
  simp only [Function.comp_apply,add_sub_cancel_left,inv_smul_smul₀ hδ.ne']

end Henrot.Lift
#print axioms Henrot.Lift.orb_neighborhood
#print axioms Henrot.Lift.orbit_max
end
