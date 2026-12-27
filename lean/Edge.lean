import Interior

/-! Reduction to the local regularity of the scalar component of
a shifted Neumann chain at boundary points alone. -/
noncomputable section
namespace Henrot
open Set MeasureTheory Graph
open scoped ContDiff
variable {n k : ℕ} {Ω : Set (Point n)}

def ChartAt (Ω : Set (Point n)) (f : Point n → ℝ) (x : Point n) : Prop :=
  ∃ V : Set (Point n), IsOpen V ∧ x ∈ V ∧
    ∃ g : Point n → ℝ, ContDiffOn ℝ ∞ g V ∧
      ∀ᵐ y ∂volume.restrict Ω, y ∈ V → f y = g y

def BoundaryRegularity (n : ℕ) : Prop :=
  ∀ (U : Set (Point n)) (b : Rounded U), 0 < n →
    ∀ q : ℕ → center b.domain, (∀ j, Shift b.domain (q (j+1)) (q j)) →
      ∀ x ∈ frontier U, ChartAt U (view b.domain (q 0)) x

theorem local_of_boundary (h : BoundaryRegularity n) : LocalRegularity n := by
  intro U b hn q hq x hx
  by_cases hu : x ∈ U
  · exact Wave.interior b (Wave.graph_series b.domain q hq) 0 x hu
  exact h U b hn q hq x ⟨hx,fun hi => hu (interior_subset hi)⟩

theorem henrot_of_boundary_regularity (hn : 0 < n) (h : BoundaryRegularity n)
    (ho : IsDomain Ω) (hk : 0 < k) : HenrotBound Ω k :=
  henrot_of_local_regularity hn (local_of_boundary h) ho hk

end Henrot
#print axioms Henrot.local_of_boundary
#print axioms Henrot.henrot_of_boundary_regularity
end
