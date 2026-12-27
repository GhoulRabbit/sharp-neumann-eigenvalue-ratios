import FlatBoundary

/-! Analytic interface for extension after interior and tangential estimates. -/
noncomputable section
namespace Henrot
open Set MeasureTheory Euclid
open scoped ContDiff

variable {n : ℕ}

def partials (f : Point n → ℝ) : List (Fin n) → Point n → ℝ
  | [] => f
  | i :: L => D 1 i (partials f L)

def AllOrders (U : Set (Point n)) (f : Point n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ L : List (Fin n), MemLp (partials f L) 2 (volume.restrict U)

def Extension (n : ℕ) : Prop :=
  ∀ (U : Set (Point n)), Rounded U → 0 < n →
    ∀ (f : Point n → ℝ), AllOrders U f →
      ∀ x ∈ frontier U, ChartAt U f x

theorem allOrders_start {U : Set (Point n)} {f : Point n → ℝ}
    (h : AllOrders U f) : MemLp f 2 (volume.restrict U) :=
  h.2 []

end Henrot
#print axioms Henrot.allOrders_start
end
