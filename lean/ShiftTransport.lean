import MovedJets

/-! Pulling back the weak equation on the complete domain. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff InnerProductSpace Classical
variable {n : ℕ} {U V : Set (Point n)} {u v f : Point n → ℝ} {z w : JetSpace U}

theorem inner_formula (hw : Pulled id f w) {a : Point n → ℝ} {g : Fin n → Point n → ℝ}
    (ha : ⇑(z none) =ᵐ[volume.restrict U] a)
    (hg : ∀ i, ⇑(z (some i)) =ᵐ[volume.restrict U] g i) :
    ⟪z,w⟫_ℝ = (∫ y in U, a y * f y) + (∫ y in U, ∑ i, g i y * D 1 i f y) := by
  have hi (i : Fin n) : Integrable (fun y => g i y * D 1 i f y) (volume.restrict U) :=
    ((Lp.memLp _).ae_eq (hg i)).integrable_mul ((Lp.memLp _).ae_eq (hw.der i))
  rw [PiLp.inner_apply,Fintype.sum_option,inner_rep ha hw.val,
    integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => inner_rep (hg i) (hw.der i))

namespace Flow
variable (P : Flow U V) (ho : IsDomain U) {t : Point n}

theorem R_pairing (ht : t ∈ V) (hz : Pulled (P.T t) u z) (hw : Pulled id f w)
    (hf : ContDiffOn ℝ ∞ f U) :
    ⟪P.R ho t z,w⟫_ℝ =
      (∫ y in U, u y * (f ∘ P.S t) y) +
        (∫ y in U, ∑ i, D 1 i u y * D 1 i (f ∘ P.S t) y) := by
  have ha : ⇑(P.R ho t z none) =ᵐ[volume.restrict U]
      fun y => jac P.T t y * u (P.T t y) := by
    rw [R,block_zero]
    filter_upwards [weight_coe ho (P.smoothT.jac_smooth _) ht (z none),hz.val] with y hy h
    rw [hy,h]
    rfl
  rw [inner_formula hw ha (P.R_data ho ht hz)]
  congr 1
  · rw [P.integral ho ht (fun y => u y * (f ∘ P.S t) y)]
    simp only [Function.comp_apply,P.left t ht _,mul_assoc]
  · rw [P.integral ho ht (fun y => ∑ i, D 1 i u y * D 1 i (f ∘ P.S t) y)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.2.1.measurableSet] with y hy
    have he (k) : D 1 k (f ∘ P.S t) (P.T t y) =
        ∑ i, D 1 i f y * D 1 k (fun z => P.S t z i) (P.T t y) := by
      have h' := P.flip.coord_comp ho.2.1 hf ht (P.forward _ ht hy) k
      change D 1 k (f ∘ P.S t) _ =
        ∑ i, D 1 i f (P.S t (P.T t y)) * D 1 k (fun z => P.S t z i) (P.T t y) at h'
      rwa [P.left _ ht _] at h'
    simp only [he,N,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem B_pairing (ht : t ∈ V) {d : Scalar U}
    (hd : ⇑d =ᵐ[volume.restrict U] v ∘ P.T t) (hw : Pulled id f w) :
    ⟪P.B ho t d,w⟫_ℝ = ∫ y in U, v y * (f ∘ P.S t) y := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  have hs (i : Option (Fin n)) : P.B ho t d i =
      if i = none then weight ho (jac P.T) t d else 0 :=
    take_put none i _
  have ha : ⇑(weight ho (jac P.T) t d) =ᵐ[volume.restrict U]
      fun y => jac P.T t y * v (P.T t y) := by
    filter_upwards [weight_coe ho (P.smoothT.jac_smooth _) ht d,hd] with y hy h
    rw [hy,h]
    rfl
  simp only [hs,ite_true,reduceCtorEq,ite_false,inner_zero_left,Finset.sum_const_zero,add_zero]
  rw [inner_rep ha hw.val,P.integral ho ht (fun y => v y * (f ∘ P.S t) y)]
  simp only [Function.comp_apply,id_eq,P.left t ht _,mul_assoc]

theorem constraint (ht : t ∈ V) (hz : Pulled (P.T t) u z) {d : Scalar U}
    (hd : ⇑d =ᵐ[volume.restrict U] v ∘ P.T t) (h : EqWeak U u v) :
    ∀ w ∈ ClassGraph U, ⟪P.R ho t z,w⟫_ℝ = ⟪P.B ho t d,w⟫_ℝ := by
  rintro w ⟨f,hf,hw⟩
  rw [P.R_pairing ho ht hz hw hf,P.B_pairing ho ht hd hw]
  exact h _ (P.flip.classic_pull ho ht (hw.classic hf))

end Flow
end Henrot.Slide
#print axioms Henrot.Slide.Flow.constraint
end
