import FlatGreen

/-! Even reflection of the scalar shifted equations through a wall. -/
noncomputable section
namespace Henrot.Patch
open Real Set Filter Topology MeasureTheory Metric Euclid Graph
open scoped ContDiff
variable {n : ℕ} {Ω W : Set (Point n)} {x : Point n} {φ : Point n → ℝ}
  (P : Patch Ω x) (ho : IsDomain Ω) (hw : W ⊆ ball x P.r)

include ho hw in
theorem shift_derivatives {f : Point n → ℝ} {g : Point n → Point n}
    (hf : IsH1 Ω f g) (h : test W φ) :
    (∫ y in Ω, ∑ i, g y i * gradient (P.E φ) y i) = -(∫ y in Ω, f y * lap 1 (P.E φ) y) := by
  have hd (i : Fin n) := D_infty 1 i (P.E_smooth h.1)
  have hi (i : Fin n) : Integrable (fun y => g y i * D 1 i (P.E φ) y) (volume.restrict Ω) :=
    (hf.2.1 i).integrable_mul (cont_memL2 ho.2.2.1 (hd i).continuous)
  have hj (i : Fin n) : Integrable (fun y => f y * D 1 i (D 1 i (P.E φ)) y) (volume.restrict Ω) :=
    hf.1.integrable_mul (cont_memL2 ho.2.2.1 (D_infty 1 i (hd i)).continuous)
  have hgrad (y : Point n) (i : Fin n) : gradient (P.E φ) y i = D 1 i (P.E φ) y := by
    rw [D,axis,one_smul];rfl
  simp only [hgrad,lap,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hj i),
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.transfer ho hf i (hd i) ((Wave.D_support i).trans (P.E_support hw h))
    (P.E_linear hw h i),neg_neg]

open scoped Classical

def extend (f : Point n → ℝ) (y : Point n) := Ω.indicator f y + Ω.indicator f (P.R y)

include ho in
theorem extend_L2 {f : Point n → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (P.extend f) 2 volume := by
  have hi := (memLp_indicator_iff_restrict ho.2.1.measurableSet.nullMeasurableSet).mpr hf
  exact hi.add (hi.comp_measurePreserving P.R_preserving)

theorem test_integral (h : test W φ) (a : Point n → ℝ) :
    (∫ y in W, a y * φ y) = ∫ y, a y * φ y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [show φ y = 0 from Classical.byContradiction fun hn => hy (h.2.2 (subset_tsupport _ hn)),mul_zero]

include ho in
theorem extend_integral (hW : IsDomain W) {f : Point n → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (h : test W φ) :
    (∫ y in W, P.extend f y * φ y) = ∫ y in Ω, f y * P.E φ y := by
  have hi := (memLp_indicator_iff_restrict ho.2.1.measurableSet.nullMeasurableSet).mpr hf
  have ht := cont_memL2 hW.2.2.1 h.1.continuous
  have h₁ : Integrable (fun y => Ω.indicator f y * φ y) (volume.restrict W) :=
    (hi.restrict W).integrable_mul ht
  have h₂ : Integrable (fun y => Ω.indicator f (P.R y) * φ y) (volume.restrict W) :=
    ((hi.comp_measurePreserving P.R_preserving).restrict W).integrable_mul ht
  have h₃ : Integrable (fun y => f y * φ y) (volume.restrict Ω) :=
    hf.integrable_mul (cont_memL2 ho.2.2.1 h.1.continuous)
  have h₄ : Integrable (fun y => f y * φ (P.R y)) (volume.restrict Ω) :=
    hf.integrable_mul (cont_memL2 ho.2.2.1 (h.1.continuous.comp P.R_smooth.continuous))
  simp only [extend,add_mul,E,mul_add]
  rw [integral_add h₁ h₂,integral_add h₃ h₄,test_integral h (Ω.indicator f),
    test_integral h (fun y => Ω.indicator f (P.R y)),
    ←P.R_preserving.integral_comp P.R_embedding (fun y => Ω.indicator f (P.R y) * φ y)]
  simp only [P.R_R,←indicator_mul_left,integral_indicator ho.2.1.measurableSet]
  have he (y : Point n) : Ω.indicator f y * φ (P.R y) = Ω.indicator (fun z => f z * φ (P.R z)) y := by
    by_cases hy : y ∈ Ω <;> simp [hy]
  simp only [he,integral_indicator ho.2.1.measurableSet]

include hw in
theorem extend_series (hW : IsDomain W) (q : ℕ → center ho)
    (h : ∀ j, Shift ho (q (j+1)) (q j)) :
    Wave.Series W (fun j => P.extend (view ho (q j))) := by
  have hi (j : ℕ) := (decode ho (q j)).1
  refine ⟨fun j => (P.extend_L2 ho (hi j).1).restrict W,fun j ψ hψ => ?_⟩
  rw [P.extend_integral ho hW (hi j).1 hψ,P.extend_integral ho hW (hi j).1 (Wave.lap_test hψ),
    P.extend_integral ho hW (hi (j+1)).1 hψ]
  have hs := P.E_smooth hψ.1
  have h₁ := restriction_H1 ho.2.2.1 (hs.differentiable (by simp))
    (hs.continuous_fderiv (by simp))
  have h₂ := Wave.uncenter ho (h j) h₁
  rw [P.shift_derivatives ho hw (hi j) hψ,←sub_eq_add_neg,P.lap_E hψ.1] at h₂
  exact h₂

end Henrot.Patch
#print axioms Henrot.Patch.extend_integral
#print axioms Henrot.Patch.extend_series
end
