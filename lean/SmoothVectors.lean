import SobolevSpace
import Orbit

/-! A qualitative elliptic regularity condition on all backward
Neumann chains. No quantitative estimate is included. -/
noncomputable section
namespace Henrot.Graph
open Real Set Filter Topology MeasureTheory
open scoped InnerProduct InnerProductSpace ContDiff
variable {n : ℕ} {Ω : Set (Point n)} (ho : IsDomain Ω)

/-- Each term of a backward chain solves the shifted Neumann problem
with the next term as right-hand side. Only regularity of the first
term is required. -/
def SmoothVectors : Prop := ∀ q : ℕ → center ho,
  (∀ j, Shift ho (q (j+1)) (q j)) →
  ∃ f : Point n → ℝ, ContDiff ℝ ∞ f ∧ Represents ho (q 0) f (gradient f)

theorem shift_normal {a b : center ho} (h : Lift.normal (view ho) a = b) :
    Shift ho a b := by
  subst b
  intro z
  exact ContinuousLinearMap.adjoint_inner_left (view ho) z _

theorem smooth_control {z : center ho} {u : Point n → ℝ} (hf : ContDiff ℝ ∞ u)
    (hh : Represents ho z u (gradient u)) : ∃ j : ℕ, LipControl (view ho z) (j:ℝ) := by
  have hc := ho.2.2.1.isCompact_closure
  letI : CompactSpace (↥(closure Ω)) := isCompact_iff_compactSpace.mp hc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨j,hj⟩ := exists_nat_ge (max B C)
  let f : Wall Ω := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => u x.val,hf.continuous.comp continuous_subtype_val⟩
  refine ⟨j,f,?_,fun x => ?_,fun x y => ?_⟩
  · filter_upwards [hh.value] with x hx
    exact fun _ => hx
  · rw [←Real.norm_eq_abs]
    exact (hB x x.property).trans ((le_max_left B C).trans hj)
  · change dist (u x.val) (u y.val) ≤ (j:ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    exact ho.2.2.2.closure.norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => hf.differentiable (by simp) t)
      (fun t ht => (hC t ht).trans ((le_max_right B C).trans hj)) y.property x.property

include ho in
theorem compact_control (j : ℕ) :
    IsCompact (closure {v : Scalar Ω | LipControl v (j:ℝ)}) := by
  apply IsSeqCompact.isCompact
  intro x hx
  let r := fun i : ℕ => (1:ℝ)/(i+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hy hd using fun i =>
    Metric.mem_closure_iff.mp (hx i) (r i) (by unfold r; positivity)
  obtain ⟨φ,hφ,v,ht⟩ := precompact ho y hy
  have hm := isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun i => subset_closure (hy (φ i)))
  refine ⟨v,hm,φ,hφ,ht.congr_dist ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ (hr.comp hφ.tendsto_atTop)
  intro i
  rw [dist_comm]
  exact (hd (φ i)).le

theorem view_norm : ‖view ho‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact PiLp.norm_apply_le z.val none

theorem norm_attained (hn : 0 < n) (d : SmoothVectors ho) :
    ∃ z, ‖z‖ = 1 ∧ ‖view ho z‖ = ‖view ho‖ ∧
      Lift.normal (view ho) z = ‖view ho‖^2 • z := by
  apply Lift.orbit_max (view ho) (view_norm ho) (nonzero ho hn)
    (fun j => closure {v : Scalar Ω | LipControl v (j:ℝ)}) (compact_control ho)
  intro q
  obtain ⟨f,hf,hh⟩ := d q.val (fun j => shift_normal ho (Lift.orbit_step _ q j))
  obtain ⟨j,hj⟩ := smooth_control ho hf hh
  exact ⟨j,subset_closure hj⟩

theorem linear_scalar {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (r : ℝ) (u : E) :
    A (r • u) = r • A u := A.map_smul r u

theorem linear_pos {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (h : ∃ u, A u ≠ 0) :
    0 < ‖A‖ := by
  apply norm_pos_iff.mpr
  obtain ⟨z,hz⟩ := h
  intro he
  exact hz (by rw [he]; rfl)


theorem smooth_mode (d : SmoothVectors ho) {z : center ho} {a : ℝ} (ha : 0 < a)
    (h : Lift.normal (view ho) z = a • z) :
    ∃ f : Point n → ℝ, ContDiff ℝ ∞ f ∧ Represents ho z f (gradient f) := by
  let q := fun j : ℕ => (a^j)⁻¹ • z
  have hq (j) : Shift ho (q (j+1)) (q j) := by
    apply shift_normal
    unfold q
    rw [linear_scalar,h,smul_smul,pow_succ,mul_inv, mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
  have hd := d q hq
  simpa only [q,pow_zero,inv_one,one_smul] using hd

theorem minimum (hn : 0 < n) (d : SmoothVectors ho) : ∃ f, Minimum Ω f := by
  have hp : 0 < ‖view ho‖ := linear_pos (view ho) (nonzero ho hn)
  obtain ⟨z,hz,hv,he⟩ := norm_attained ho hn d
  let u : center ho := ‖view ho‖⁻¹ • z
  have hu : ‖view ho u‖ = 1 := by
    unfold u
    rw [linear_scalar,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hp,hv,inv_mul_cancel₀ hp.ne']
  have hnrm : ‖view ho‖^2 * ‖u‖^2 = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hp,hz,mul_one,←mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
  have he' : Lift.normal (view ho) u = ‖view ho‖^2 • u := by
    unfold u
    rw [linear_scalar,he,smul_comm]
  obtain ⟨f,hf,hr⟩ := smooth_mode ho d (sq_pos_of_pos hp) he'
  have hm : mass Ω f = 1 := by rw [←mass_rep hr.value,hu,one_pow]
  have hc : (∫ x in Ω, f x) = 0 := (integral_congr_ae hr.value.symm).trans (decode ho u).2
  refine ⟨f,hf,hc,hm,?_⟩
  intro v g hw hc'
  obtain ⟨w,hw'⟩ := encode ho hw hc'
  have hb := pow_le_pow_left₀ (norm_nonneg _) ((view ho).le_opNorm w) 2
  rw [mass_rep hw'.value,mul_pow,magnitude ho hw'] at hb
  rw [magnitude ho hr,hm] at hnrm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  nlinarith only [hb,congrArg (fun t : ℝ => t * mass Ω v) hnrm]

end Henrot.Graph
namespace Henrot
open Set
variable {n k : ℕ} {Ω : Set (Point n)}

/-- The analytic hypothesis concerns regularity of weak shifted
Neumann solutions. Neither a spectral value nor the existence of an
extremizer occurs in its definition. -/
def SmoothNeumannVectors (n : ℕ) : Prop :=
  ∀ (U : Set (Point n)) (b : Rounded U), 0 < n → Graph.SmoothVectors b.domain

theorem minimum_of_smooth_vectors (hr : SmoothNeumannVectors n) : MinimumExists n :=
  fun U b hn => Graph.minimum b.domain hn (hr U b hn)

theorem henrot_of_smooth_vectors (hn : 0 < n) (hr : SmoothNeumannVectors n)
    (ho : IsDomain Ω) (hk : 0 < k) : HenrotBound Ω k :=
  henrot_of_minimum hn (minimum_of_smooth_vectors hr) ho hk

end Henrot
#print axioms Henrot.Graph.compact_control
#print axioms Henrot.Graph.norm_attained
#print axioms Henrot.Graph.smooth_mode
#print axioms Henrot.Graph.minimum
#print axioms Henrot.henrot_of_smooth_vectors
end
