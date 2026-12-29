import NormalSolve

/-! Classical differentiation of the shifted equation on the open set. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U : Set (Point n)} {f g : Point n → ℝ}

theorem lap_derivative (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {y : Point n} (hy : y ∈ U) (i : Fin n) :
    D 1 i (lap 1 f) y = lap 1 (D 1 i f) y := by
  have hm := ho.mem_nhds hy
  have h := hf.contDiffAt hm
  unfold lap
  rw [D_sum 1 i (g := fun j => D 1 j (D 1 j f)) (fun j =>
    D_diff 1 j (D_smooth 1 j h))]
  apply Finset.sum_congr rfl
  intro j _
  rw [D_comm 1 i j (D_smooth 1 j h)]
  apply D_congr
  filter_upwards [hm] with z hz
  exact D_comm 1 i j (hf.contDiffAt (ho.mem_nhds hz))

theorem partials_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : List (Fin n)) :
    ContDiffOn ℝ ∞ (partials f L) U := by
  induction L with
  | nil => exact hf
  | cons i L ih => exact D_on ho ih i

theorem partials_equation (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (he : ∀ y ∈ U, lap 1 f y = f y - g y)
    (L : List (Fin n)) : ∀ y ∈ U,
      lap 1 (partials f L) y = partials f L y - partials g L y := by
  induction L with
  | nil => exact he
  | cons i L ih =>
    intro y hy
    have h₁ := partials_smooth ho hf L
    have h₂ := partials_smooth ho hg L
    have hm := ho.mem_nhds hy
    have hd : lap 1 (partials f L) =ᶠ[𝓝 y] (fun z => partials f L z + -partials g L z) := by
      filter_upwards [hm] with z hz
      exact (ih _ hz).trans (sub_eq_add_neg _ _)
    rw [partials,partials,←lap_derivative ho h₁ hy,D_congr 1 i hd,
      D_add 1 i ((h₁.contDiffAt hm).differentiableAt (by simp))
        ((h₂.contDiffAt hm).differentiableAt (by simp)).fun_neg,D_neg,sub_eq_add_neg]

end Henrot.Slide
#print axioms Henrot.Slide.partials_equation
end
