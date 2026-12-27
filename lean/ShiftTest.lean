import LocalRegularity

/-! Interior shifted equations in scalar form. The centering restriction
disappears and both derivatives are placed on the compact test. -/
noncomputable section
namespace Henrot.Wave
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {φ : Point n → ℝ}

theorem D_support (i : Fin n) : tsupport (D 1 i φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  apply support_fderiv_subset ℝ
  intro h
  exact hx (by rw [D,h]; rfl)

theorem D_test (h : test Ω φ) (i : Fin n) : test Ω (D 1 i φ) :=
  ⟨D_infty 1 i h.1,(h.2.1.fderiv_apply ℝ (axis 1 i)),(D_support i).trans h.2.2⟩

theorem lap_test (h : test Ω φ) : test Ω (lap 1 φ) := by
  have hs : tsupport (lap 1 φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hh
    apply hx
    apply Finset.sum_eq_zero
    intro i _
    exact Classical.byContradiction fun hn =>
      hh (D_support i (D_support i (subset_tsupport _ hn)))
  exact ⟨ContDiff.sum fun i _ => (D_test (D_test h i) i).1,
    (show IsCompact (tsupport φ) from h.2.1).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans h.2.2⟩

def Series (Ω : Set (Point n)) (u : ℕ → Point n → ℝ) : Prop :=
  (∀ j, MemLp (u j) 2 (volume.restrict Ω)) ∧
  ∀ (j : ℕ) (φ : Point n → ℝ), test Ω φ →
    (∫ x in Ω, u j x * φ x) - (∫ x in Ω, u j x * lap 1 φ x) =
      ∫ x in Ω, u (j+1) x * φ x

variable (ho : IsDomain Ω)

include ho in
theorem shift_derivatives {f : Point n → ℝ} {g : Point n → Point n}
    (hf : IsH1 Ω f g) (h : test Ω φ) :
    (∫ x in Ω, ∑ i, g x i * gradient φ x i) = -(∫ x in Ω, f x * lap 1 φ x) := by
  have hi (i : Fin n) : Integrable (fun x => g x i * D 1 i φ x) (volume.restrict Ω) :=
    (hf.2.1 i).integrable_mul (cont_memL2 ho.2.2.1 (D_test h i).1.continuous)
  have hj (i : Fin n) : Integrable (fun x => f x * D 1 i (D 1 i φ) x) (volume.restrict Ω) :=
    hf.1.integrable_mul (cont_memL2 ho.2.2.1 (D_test (D_test h i) i).1.continuous)
  have hgrad (x : Point n) (i : Fin n) : gradient φ x i = D 1 i φ x := by
    rw [D,axis,one_smul];rfl
  simp only [hgrad,lap,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => hi i),integral_finset_sum _ (fun i _ => hj i),
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : (∫ x in Ω, f x * D 1 i (D 1 i φ) x) = -(∫ x in Ω, g x i * D 1 i φ x) := by
    simpa only [D,axis,one_smul] using hf.2.2 _ (D_test h i) i
  rw [h₁,neg_neg]

include ho in
theorem const_series : Series Ω (fun _ _ => 1) := by
  refine ⟨fun _ => (constant_H1 ho).1,fun j φ hφ => ?_⟩
  have h := shift_derivatives ho (constant_H1 ho) hφ
  simp only [zero_mul,Finset.sum_const_zero,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at h
  rw [h,sub_zero]

open Graph

theorem uncenter {a b : center ho} (h : Shift ho a b)
    {f : Point n → ℝ} {g : Point n → Point n} (hf : IsH1 Ω f g) :
    (∫ x in Ω, view ho b x * f x) + (∫ x in Ω, ∑ i, grad ho b x i * g x i) =
      ∫ x in Ω, view ho a x * f x := by
  obtain ⟨m,hm,hc⟩ := hf.center ho
  have hv (z : center ho) :
      (∫ x in Ω, view ho z x * (f x+m)) = ∫ x in Ω, view ho z x * f x := by
    have hi : Integrable (fun x => view ho z x * f x) (volume.restrict Ω) :=
      (decode ho z).1.1.integrable_mul hf.1
    simp only [mul_add]
    rw [integral_add hi (((decode ho z).1.integrable ho).mul_const m),integral_mul_const,
      (decode ho z).2,zero_mul,add_zero]
  have ht := shift_test ho h hm hc
  rw [hv,hv] at ht
  exact ht

theorem graph_series (q : ℕ → center ho) (h : ∀ j, Shift ho (q (j+1)) (q j)) :
    Series Ω (fun j => view ho (q j)) := by
  refine ⟨fun j => (decode ho (q j)).1.1,fun j φ hφ => ?_⟩
  have h₁ := restriction_H1 ho.2.2.1 (hφ.1.differentiable (by simp))
    (hφ.1.continuous_fderiv (by simp))
  have h₂ := uncenter ho (h j) h₁
  rw [shift_derivatives ho (decode ho (q j)).1 hφ,←sub_eq_add_neg] at h₂
  exact h₂

end Henrot.Wave
#print axioms Henrot.Wave.shift_derivatives
#print axioms Henrot.Wave.const_series
#print axioms Henrot.Wave.graph_series
end
