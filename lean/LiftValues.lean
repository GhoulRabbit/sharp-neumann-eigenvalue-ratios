import LiftDeriv

/-! Pointwise identification of all strong derivatives by truncation. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)} {f : Point n → Point n → ℝ}
    {z : Point n → Scalar U}

theorem assemble_axis {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : Fin n → H) (i : Fin n) : assemble g (axis 1 i) = g i := by
  rw [assemble_apply,axis,one_smul,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zero_smul]
  · simp

theorem derivative_model (b : Rounded U) (hv : IsOpen V) (hj : Joint V U f)
    (hz : Models V z f) (hs : ∀ t ∈ V, ContDiffAt ℝ ∞ z t) (i : Fin n) :
    Models V (fun t => fderiv ℝ z t (axis 1 i)) (time i f) := by
  intro t ht
  let d := fderiv ℝ z t (axis 1 i)
  have he (m : ℕ) : cut b m d = liftC b m (pack (K b m) (time i f) t) := by
    have h₁ := (cut b m).hasFDerivAt.comp t ((hs t ht).differentiableAt (by simp)).hasFDerivAt
    have h₂ := (liftC b m).hasFDerivAt.comp t ((hj.mono (K_sub b m)).pack_deriv hv ht)
    have hh : (cut b m ∘ z) =ᶠ[𝓝 t] (liftC b m ∘ pack (K b m) f) := by
      filter_upwards [hv.mem_nhds ht] with u hu
      exact cut_model b m hj hz hu
    have hd := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq hh)) (axis 1 i)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,diffPack,assemble_axis] at hd
    exact hd
  have hall (m : ℕ) : ∀ᵐ y ∂volume.restrict U, y ∈ K b m → d y = time i f t y := by
    have hu : ⇑(Graph.unit b.domain) =ᵐ[volume.restrict U] (fun _ => (1:ℝ)) :=
      (constant_H1 b.domain).1.coeFn_toLp
    have ha := cut_coe b m d
    rw [he] at ha
    filter_upwards [ha,mult_coe (pack (K b m) (time i f) t) (Graph.unit b.domain),hu] with
      y h₁ h₂ h₃ hy
    rw [indicator_of_mem hy] at h₁
    rw [h₃,mul_one,extend_eq _ hy,((hj.time_smooth i).mono (K_sub b m)).pack_eq ht] at h₂
    exact h₁.symm.trans h₂
  filter_upwards [ae_all_iff.mpr hall,ae_restrict_mem b.domain.2.1.measurableSet] with y hy hy'
  rw [b.set] at hy'
  obtain ⟨m,hm⟩ := (smoothGate.limit _ (sub_pos.mpr (show b.F y < 1 from hy'))).exists
  exact hy m (subset_tsupport _ (show gateFun m (1-b.F y) ≠ 0 from ne_of_eq_of_ne hm.1 one_ne_zero))

def Good (V U : Set (Point n)) (f : Point n → Point n → ℝ) : Prop :=
  Joint V U f ∧ ∃ z : Point n → Scalar U, Models V z f ∧ ∀ t ∈ V, ContDiffAt ℝ ∞ z t

theorem Good.time_good (b : Rounded U) (hv : IsOpen V) (h : Good V U f) (i : Fin n) :
    Good V U (time i f) := by
  obtain ⟨hj,z,hz,hs⟩ := h
  exact ⟨hj.time_smooth i,_,derivative_model b hv hj hz hs i,
    fun t ht => ((hs t ht).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const⟩

theorem Good.mem (h : Good V U f) {t : Point n} (ht : t ∈ V) :
    MemLp (f t) 2 (volume.restrict U) := by
  obtain ⟨_,z,hz,_⟩ := h
  exact (Lp.memLp (z t)).ae_eq (hz t ht)

end Henrot.Slide
#print axioms Henrot.Slide.derivative_model
#print axioms Henrot.Slide.Good.time_good
end
