import UniformFamily

/-! Multiplication on L² by compactly supported coefficients. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Euclid Graph
open scoped ContDiff Classical
variable {n : ℕ} {U K : Set (Point n)} [CompactSpace ↥K]

def extendZero (a : C(↥K,ℝ)) : Point n → ℝ :=
  Function.extend Subtype.val (⇑a) (fun _ => 0)

omit [CompactSpace ↥K] in
theorem extend_eq (a : C(↥K,ℝ)) {y : Point n} (hy : y ∈ K) :
    extendZero a y = a ⟨y,hy⟩ :=
  Subtype.val_injective.extend_apply (⇑a) (fun _ => 0) ⟨y,hy⟩

omit [CompactSpace ↥K] in
theorem extend_off (a : C(↥K,ℝ)) {y : Point n} (hy : y ∉ K) :
    extendZero a y = 0 :=
  Function.extend_apply' _ _ _ (fun ⟨z,h⟩ => hy (h ▸ z.property))

theorem extend_le (a : C(↥K,ℝ)) (y : Point n) : ‖extendZero a y‖ ≤ ‖a‖ := by
  by_cases hy : y ∈ K
  · rw [extend_eq a hy]
    exact a.norm_coe_le_norm _
  rw [extend_off a hy,norm_zero]
  exact norm_nonneg _

theorem extend_mem (a : C(↥K,ℝ)) (u : Scalar U) :
    MemLp (fun y => extendZero a y * u y) 2 (volume.restrict U) := by
  have hm : Measurable (extendZero a) :=
    (MeasurableEmbedding.subtype_coe ((isCompact_iff_compactSpace.mpr
      (inferInstance : CompactSpace ↥K)).measurableSet)).measurable_extend
        a.continuous.measurable measurable_const
  apply ((Lp.memLp u).const_mul ‖a‖).mono (hm.aestronglyMeasurable.mul (Lp.memLp u).1)
  refine Eventually.of_forall fun y => ?_
  change ‖extendZero a y * u y‖ ≤ ‖‖a‖ * u y‖
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg a)]
  exact mul_le_mul_of_nonneg_right (extend_le a y) (norm_nonneg (u y))

def raw (a : C(↥K,ℝ)) (u : Scalar U) : Scalar U := (extend_mem a u).toLp _

theorem raw_coe (a : C(↥K,ℝ)) (u : Scalar U) :
    ⇑(raw a u) =ᵐ[volume.restrict U] fun y => extendZero a y * u y :=
  (extend_mem a u).coeFn_toLp

def bilinear (K U : Set (Point n)) [CompactSpace ↥K] :
    C(↥K,ℝ) →ₗ[ℝ] Scalar U →ₗ[ℝ] Scalar U :=
  LinearMap.mk₂ ℝ raw
    (fun a b u => by
      apply Lp.ext
      filter_upwards [raw_coe (a+b) u,raw_coe a u,raw_coe b u,
        Lp.coeFn_add (raw a u) (raw b u)] with y h₁ h₂ h₃ h₄
      simp only [h₄,Pi.add_apply,h₁,h₂,h₃]
      by_cases hy : y ∈ K
      · simp only [extend_eq _ hy,ContinuousMap.add_apply,add_mul]
      · simp only [extend_off _ hy,zero_mul,zero_add])
    (fun c a u => by
      apply Lp.ext
      filter_upwards [raw_coe (c • a) u,raw_coe a u,Lp.coeFn_smul c (raw a u)]
        with y h₁ h₂ h₃
      simp only [h₃,Pi.smul_apply,h₁,h₂,smul_eq_mul]
      by_cases hy : y ∈ K
      · simp only [extend_eq _ hy,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
      · simp only [extend_off _ hy,zero_mul,mul_zero])
    (fun a u v => by
      apply Lp.ext
      filter_upwards [raw_coe a (u+v),raw_coe a u,raw_coe a v,Lp.coeFn_add u v,
        Lp.coeFn_add (raw a u) (raw a v)] with y h₁ h₂ h₃ h₄ h₅
      simp only [h₅,Pi.add_apply,h₁,h₂,h₃,h₄,mul_add])
    (fun c a u => by
      apply Lp.ext
      filter_upwards [raw_coe a (c • u),raw_coe a u,Lp.coeFn_smul c (raw a u),
        Lp.coeFn_smul c u] with y h₁ h₂ h₃ h₄
      simp only [h₃,Pi.smul_apply,h₁,h₂,h₄,smul_eq_mul,mul_left_comm])

def mult (K U : Set (Point n)) [CompactSpace ↥K] :
    C(↥K,ℝ) →L[ℝ] Scalar U →L[ℝ] Scalar U :=
  (bilinear K U).mkContinuous₂ 1 fun a u => by
    rw [one_mul]
    change ‖raw a u‖ ≤ _
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [raw_coe a u] with y hy
    rw [hy,norm_mul]
    exact mul_le_mul_of_nonneg_right (extend_le a y) (norm_nonneg _)

theorem mult_coe (a : C(↥K,ℝ)) (u : Scalar U) :
    ⇑(mult K U a u) =ᵐ[volume.restrict U] fun y => extendZero a y * u y :=
  raw_coe a u

end Henrot.Slide
#print axioms Henrot.Slide.mult_coe
end
