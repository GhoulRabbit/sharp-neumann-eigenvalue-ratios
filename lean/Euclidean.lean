import MakeFlow
import HenrotCoordinates
import HenrotExtension

/-! The upper bound in Theorem 1.1 for every Euclidean convex domain.
The min-max values here include the zero mode at index zero. -/
noncomputable section
namespace Henrot
open Set MeasureTheory Slide
variable {n k : ℕ} {Ω : Set (Point n)}

theorem sliding (U : Set (Point n)) (b : Rounded U) : Sliding U := by
  intro x hx
  obtain ⟨T,p,K,V,O,hK,hV,h₀,hO,hx',hs,hr,hc,hf,ht⟩ := Extend.coordinates b hx
  obtain ⟨W,hw,P,hP⟩ := build_flow b hV h₀ hK hr hs hc hf
  refine ⟨W,O,hO,hx',P,p,?_⟩
  intro i hi t h y hy
  rw [hP]
  exact ht i hi t (hw h) y hy.2

theorem full_boundary (n : ℕ) : BoundaryRegularity n :=
  Slide.boundary sliding (Extend.extension n)

theorem first_mode (n : ℕ) : SmoothFirst n :=
  smooth_first_of_minimum (minimum_of_smooth_vectors fun U b hn =>
    Graph.smooth_vectors b (local_of_boundary (full_boundary n) U b hn))

theorem henrot (hn : 0 < n) (ho : IsDomain Ω) (hk : 0 < k) :
    neumann Ω k ≤ (k : ℝ)^2 * neumann Ω 1 :=
  henrot_of_smooth_first hn (first_mode n) ho hk

end Henrot
#print axioms Henrot.sliding
#print axioms Henrot.full_boundary
#print axioms Henrot.first_mode
#print axioms Henrot.henrot
end
