import InteriorPDE

/-! In a chart that translates all coordinates except one, differentiating
the transported gradient gives the tangential rows of its Hessian. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V O W : Set (Point n)} {p : Fin n} {f : Point n → ℝ}

def Slides (P : Flow U V) (O : Set (Point n)) (p : Fin n) : Prop :=
  ∀ k, k ≠ p → ∀ t ∈ V, ∀ y ∈ U ∩ O, P.T t y k = y k + t k

namespace Flow
variable (P : Flow U V) (b : Rounded U)
    (hs : Slides P O p) (hw : IsOpen W) (hsub : W ⊆ V)

def coeff (p i : Fin n) := time i (fun t y => P.T t y p)

include hs in
theorem tangential_coeff {i k : Fin n} (hk : k ≠ p) {t y : Point n} (ht : t ∈ V)
    (hy : y ∈ U ∩ O) : P.coeff k i t y = if i = k then 1 else 0 := by
  have he : (fun s => P.T s y k) =ᶠ[𝓝 t] fun s => y k + s k := by
    filter_upwards [P.openV.mem_nhds ht] with s h
    exact hs k hk _ h _ hy
  rw [coeff,(P.smoothT.coord U k).time_eq ht hy.1,D_congr 1 i he,D,
    ((hasFDerivAt_apply (𝕜 := ℝ) k t).const_add (y k)).fderiv]
  change axis 1 i k = _
  simp [axis,Pi.single_apply,eq_comm]

include b hs hw hsub

theorem row (hf : ContDiffOn ℝ ∞ f U) (hz : Seen W U O (fun t => f ∘ P.T t))
    (i : Fin n) (hi : i ≠ p) :
    Seen W U O (fun t y =>
      D 1 i f (P.T t y) + P.coeff p i t y * D 1 p f (P.T t y)) := by
  apply (hz.diff b hw i).congr
  intro t ht y hy
  have hv := hsub ht
  unfold dir
  rw [←(P.joint_comp b.domain.2.1 hf).time_eq hv hy.1,
    P.dir_comp b.domain.2.1 hf hv hy.1]
  let g := fun k => P.coeff k i t y * D 1 k f (P.T t y)
  change (∑ k, g k) = _
  rw [←Finset.sum_erase_add _ g (Finset.mem_univ p)]
  congr 1
  rw [Finset.sum_eq_single i]
  · unfold g
    rw [P.tangential_coeff hs hi hv hy,ite_eq_left rfl,one_mul]
  · intro k hk hki
    unfold g
    rw [P.tangential_coeff hs (Finset.mem_erase.mp hk).1 hv hy,
      ite_eq_right (Ne.symm hki),zero_mul]
  · exact fun h => (h (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)).elim

theorem hessian (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ k, Seen W U O (fun t => D 1 k f ∘ P.T t))
    (ht : Seen W U O (fun t => lap 1 f ∘ P.T t)) :
    ∀ i j, Seen W U O (fun t => D 1 i (D 1 j f) ∘ P.T t) := by
  refine normal_solve b.domain hw p (c := P.coeff p)
    (X := fun i j t => D 1 i (D 1 j f) ∘ P.T t) ?_ ?_ ht ?_
  · exact fun i t ht' => (P.smoothT.coord (closure U) p).time_smooth i t (hsub ht')
  · intro t ht' y hy i
    exact D_comm 1 p i (hf.contDiffAt (b.domain.2.1.mem_nhds (P.forward _ (hsub ht') hy.1)))
  · intro i hi j
    exact P.row b hs hw hsub (D_on b.domain.2.1 hf j) (hz j) i hi

end Flow
end Henrot.Slide
#print axioms Henrot.Slide.Flow.hessian
end
