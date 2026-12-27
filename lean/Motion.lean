import LiftValues

/-! Scalar coefficients up to the wall act smoothly on L² families. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)} {a f g : Point n → Point n → ℝ}
    {z w : Point n → Scalar U}

def weight (ho : IsDomain U) (a : Point n → Point n → ℝ) (t : Point n) :
    Scalar U →L[ℝ] Scalar U :=
  letI : CompactSpace ↥(closure U) := isCompact_iff_compactSpace.mp ho.2.2.1.isCompact_closure
  mult (closure U) U (pack (closure U) a t)

theorem weight_coe (ho : IsDomain U) (ha : Joint V (closure U) a)
    {t : Point n} (ht : t ∈ V) (u : Scalar U) :
    ⇑(weight ho a t u) =ᵐ[volume.restrict U] fun y => a t y * u y := by
  letI : CompactSpace ↥(closure U) := isCompact_iff_compactSpace.mp ho.2.2.1.isCompact_closure
  filter_upwards [mult_coe (pack (closure U) a t) u,ae_restrict_mem ho.2.1.measurableSet]
    with y hh hy
  unfold weight
  rw [hh,extend_eq _ (subset_closure hy),ha.pack_eq ht]

theorem weight_smooth (ho : IsDomain U) (hv : IsOpen V) (ha : Joint V (closure U) a)
    {t : Point n} (ht : t ∈ V) : ContDiffAt ℝ ∞ (weight ho a) t := by
  letI : CompactSpace ↥(closure U) := isCompact_iff_compactSpace.mp ho.2.2.1.isCompact_closure
  exact (mult (closure U) U).contDiff.contDiffAt.comp t (ha.pack_smooth hv ht)

theorem Models.mul (ho : IsDomain U) (ha : Joint V (closure U) a)
    (hz : Models V z f) :
    Models V (fun s => weight ho a s (z s)) (fun s y => a s y * f s y) := by
  intro t ht
  filter_upwards [weight_coe ho ha ht (z t),hz t ht] with y h₁ h₂
  rw [h₁,h₂]

theorem Models.add (hz : Models V z f) (hw : Models V w g) :
    Models V (fun s => z s + w s) (fun s y => f s y + g s y) := by
  intro t ht
  filter_upwards [Lp.coeFn_add (z t) (w t),hz t ht,hw t ht] with y h₁ h₂ h₃
  simp only [h₁,Pi.add_apply,h₂,h₃]

theorem Models.zero : Models V (fun _ => (0:Scalar U)) (fun _ _ => 0) :=
  fun _ _ => Lp.coeFn_zero _ _ _

theorem Models.sum {ι : Type*} {r : ι → Point n → Scalar U}
    {φ : ι → Point n → Point n → ℝ} (I : Finset ι) (h : ∀ i, Models V (r i) (φ i)) :
    Models V (fun s => ∑ i ∈ I, r i s) (fun s y => ∑ i ∈ I, φ i s y) := by
  induction I using Finset.induction_on with
  | empty => simpa using (Models.zero (V := V) (U := U))
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem Good.mul (ho : IsDomain U) (hv : IsOpen V)
    (ha : Joint V (closure U) a) (h : Good V U f) :
    Good V U (fun s y => a s y * f s y) := by
  obtain ⟨hj,z,hz,hs⟩ := h
  exact ⟨fun t ht y hy => (ha t ht y (subset_closure hy)).mul (hj t ht y hy),
    _,hz.mul ho ha,fun t ht => (weight_smooth ho hv ha ht).clm_apply (hs t ht)⟩

theorem Good.add (hf : Good V U f) (hg : Good V U g) :
    Good V U (fun s y => f s y + g s y) := by
  obtain ⟨hj,z,hz,hs⟩ := hf
  obtain ⟨hk,w,hw,ht⟩ := hg
  exact ⟨fun t h y hy => (hj t h y hy).add (hk t h y hy),_,hz.add hw,
    fun t h => (hs t h).add (ht t h)⟩

theorem Good.sub (hf : Good V U f) (hg : Good V U g) :
    Good V U (fun s y => f s y - g s y) := by
  obtain ⟨hj,z,hz,hs⟩ := hf
  obtain ⟨hk,w,hw,ht⟩ := hg
  refine ⟨fun t h y hy => (hj t h y hy).sub (hk t h y hy),fun s => z s - w s,?_,
    fun t h => (hs t h).sub (ht t h)⟩
  intro t h
  filter_upwards [Lp.coeFn_sub (z t) (w t),hz t h,hw t h] with y h₁ h₂ h₃
  simp only [h₁,Pi.sub_apply,h₂,h₃]

end Henrot.Slide
#print axioms Henrot.Slide.weight_smooth
#print axioms Henrot.Slide.Good.mul
end
