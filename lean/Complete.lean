import Nondegenerate

/-! Genuine min-max values in arbitrary positive dimension. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n k : ℕ} {Ω : Set (Point n)}

theorem first_positive (hn : 0 < n) (ho : IsDomain Ω) : 0 < neumann Ω 1 := by
  obtain ⟨d,h⟩ := rounded_exhaustion ho
  choose v he hv using fun j => first_mode n (d.U j) (h j).some hn
  have hne := first_available ho (d.inside 0) (he 0)
  obtain ⟨D,hD,hb⟩ := radius_bound ho d.p
  obtain ⟨r,hr,hr',ha⟩ := comparison_scale n D 1
  obtain ⟨i,hi⟩ := (d.deep ho hr hr').exists
  have hc : 0 < transferCost n r D 1 := by unfold transferCost; positivity
  by_contra! hn'
  let L := min 1 (neumann (d.U i) 1 / (2 * transferCost n r D 1))
  have hl : 0 < L := lt_min zero_lt_one (div_pos (he i).pos (by positivity))
  obtain ⟨j,hj,hj'⟩ := ((d.deep ho hr hr').and
    (d.first_eventual ho.2.1 hne (hn'.trans_lt hl))).exists
  let t : SmoothTrial (d.U j) 1 (neumann (d.U j) 1) := by
    simpa using trial_from_eigen (h j).some (he j) (hv j) (show 0 < 1 by decide)
  have hw := double_transfer ho (d.domain j) (d.domain i) (d.inside j) (d.inside i)
    (d.center_in j) hr hr' hD hb hj hi ha (he j).pos.le (hj'.trans (min_le_left _ _)) t
  have hu : neumann (d.U i) 1 ≤ _ :=
    csInf_le (show BddBelow (admissibleBounds (d.U i) 1) from ⟨0,fun _ h => h.1⟩) hw
  have h₂ := (le_div_iff₀ (by positivity : 0 < 2 * transferCost n r D 1)).mp
    (hj'.trans (min_le_right _ _))
  linarith only [hu,h₂,(he i).pos]

theorem trials_exist (hn : 0 < n) (ho : IsDomain Ω) (hk : 0 < k) :
    (admissibleBounds Ω k).Nonempty := by
  obtain ⟨d,h⟩ := rounded_exhaustion ho
  choose v he hv using fun j => first_mode n (d.U j) (h j).some hn
  have hne := first_available ho (d.inside 0) (he 0)
  obtain ⟨D,hD,hb⟩ := radius_bound ho d.p
  obtain ⟨r,hr,hr',ha⟩ := comparison_scale n D ((k:ℝ)^2 * (neumann Ω 1 + 1))
  obtain ⟨j,hj,hj'⟩ := ((d.deep ho hr hr').and
    (d.first_eventual ho.2.1 hne (lt_add_one _))).exists
  exact ⟨_,double_transfer ho (d.domain j) ho (d.inside j) (Subset.rfl)
    (d.center_in j) hr hr' hD hb hj (hj.trans (d.inside j)) ha
    (mul_nonneg (sq_nonneg _) (he j).pos.le) (mul_le_mul_of_nonneg_left hj' (sq_nonneg _))
    (trial_from_eigen (h j).some (he j) (hv j) hk)⟩

theorem henrot_ratio (hn : 0 < n) (ho : IsDomain Ω) (hk : 0 < k) :
    neumann Ω k / neumann Ω 1 ≤ (k:ℝ)^2 :=
  (div_le_iff₀ (first_positive hn ho)).mpr (henrot hn ho hk)

/-- The hypotheses expanded. -/
theorem euclidean_bound {Ω : Set (Fin n → ℝ)} (hn : 0 < n) (hne : Ω.Nonempty)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω) (hk : 0 < k) :
    (admissibleBounds Ω k).Nonempty ∧ 0 < neumann Ω 1 ∧
    neumann Ω k ≤ (k:ℝ)^2 * neumann Ω 1 ∧ neumann Ω k / neumann Ω 1 ≤ (k:ℝ)^2 := by
  have h : IsDomain Ω := ⟨hne,ho,hb,hc⟩
  exact ⟨trials_exist hn h hk,first_positive hn h,henrot hn h hk,henrot_ratio hn h hk⟩

end Henrot
#print axioms Henrot.first_positive
#print axioms Henrot.trials_exist
#print axioms Henrot.henrot_ratio
#print axioms Henrot.euclidean_bound
end
