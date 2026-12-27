import InnerValues

/-! The scalar chain is classical in the open set. Its variational
identity still sees the boundary through all finite-energy smooth tests. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U : Set (Point n)}

def EqWeak (U : Set (Point n)) (u v : Point n → ℝ) : Prop :=
  ∀ f, Classic U f →
    (∫ y in U, u y * f y) + (∫ y in U, ∑ i, D 1 i u y * D 1 i f y) =
      ∫ y in U, v y * f y

structure Chain (U : Set (Point n)) (u : ℕ → Point n → ℝ) : Prop where
  finite : ∀ j, Classic U (u j)
  weak : ∀ j, EqWeak U (u j) (u (j+1))
  pde : ∀ j, ∀ y ∈ U, lap 1 (u j) y = u j y - u (j+1) y

variable (b : Rounded U)
include b in
theorem weak_implies_pde {f v : Point n → ℝ} (hf : Classic U f) (hv : Classic U v)
    (hw : EqWeak U f v) : ∀ y ∈ U, lap 1 f y = f y - v y := by
  have h₁ (i : Fin n) := D_on b.domain.2.1 hf.smooth i
  have h₂ (i : Fin n) := D_on b.domain.2.1 (h₁ i) i
  have hl : ContDiffOn ℝ ∞ (lap 1 f) U := ContDiffOn.sum (fun i _ => h₂ i)
  have he : lap 1 f =ᵐ[volume.restrict U] fun y => f y - v y := by
    apply equivalence_interior b hl (hf.value.sub hv.value)
    intro φ hφ
    have hm := cont_memL2 b.domain.2.2.1 hφ.1.continuous
    have hc : Classic U φ := ⟨hφ.1.contDiffOn,hm,
      fun i => cont_memL2 b.domain.2.2.1 (D_infty 1 i hφ.1).continuous⟩
    have hf' : Integrable (fun y => f y*φ y) (volume.restrict U) := hf.value.integrable_mul hm
    have hv' : Integrable (fun y => v y*φ y) (volume.restrict U) := hv.value.integrable_mul hm
    have hi (i : Fin n) : Integrable (fun y => D 1 i (D 1 i f) y * φ y)
        (volume.restrict U) := int_compact b.domain (truncated b.domain.2.1 (h₂ i) hφ).continuous
    have hj (i : Fin n) : Integrable (fun y => D 1 i f y * D 1 i φ y) (volume.restrict U) :=
      (hf.slope i).integrable_mul (hc.slope i)
    have h := hw φ hc
    rw [integral_finset_sum _ (fun i _ => hj i)] at h
    simp only [Pi.sub_apply,sub_mul,lap,Finset.sum_mul]
    rw [integral_finset_sum _ (fun i _ => hi i),integral_sub hf' hv']
    have hh (i : Fin n) := derivative_test b (h₁ i) hφ i
    simp_rw [hh,Finset.sum_neg_distrib] at h
    linarith only [h]
  exact fun _ hy => Measure.eqOn_open_of_ae_eq he b.domain.2.1 hl.continuousOn
    (hf.smooth.continuousOn.sub hv.smooth.continuousOn) hy

theorem chain_exists (q : ℕ → center b.domain)
    (h : ∀ j, Shift b.domain (q (j+1)) (q j)) :
    ∃ u, Chain U u ∧ ∀ j, ⇑(view b.domain (q j)) =ᵐ[volume.restrict U] u j := by
  have hd := Wave.graph_series b.domain q h
  choose u hs he using fun j => smooth_scalar b hd j
  have hg (j : ℕ) (i : Fin n) :
      D 1 i (u j) =ᵐ[volume.restrict U] fun y => grad b.domain (q j) y i := by
    have hi := (decode b.domain (q j)).1
    apply equivalence_interior b (D_on b.domain.2.1 (hs j) i) (hi.2.1 i)
    intro φ hφ
    have h₁ : (∫ y in U, view b.domain (q j) y * D 1 i φ y) =
        -(∫ y in U, grad b.domain (q j) y i * φ y) := by
      simpa only [D,axis,one_smul] using hi.2.2 _ hφ i
    rw [←neg_inj,←derivative_test b (hs j) hφ i,←h₁]
    apply integral_congr_ae
    filter_upwards [he j] with y hy
    rw [hy]
  have hc (j : ℕ) : Classic U (u j) :=
    ⟨hs j,((decode b.domain (q j)).1.1).ae_eq (he j),fun i =>
      ((decode b.domain (q j)).1.2.1 i).ae_eq (hg j i).symm⟩
  have hw (j : ℕ) : EqWeak U (u j) (u (j+1)) := by
    intro f hf
    have h₁ (k : ℕ) : (∫ y in U, view b.domain (q k) y * f y) = ∫ y in U, u k y * f y := by
      apply integral_congr_ae
      filter_upwards [he k] with y hy
      rw [hy]
    have h₂ := Wave.uncenter b.domain (h j) (hf.weak b)
    rw [h₁,h₁] at h₂
    refine Eq.trans (congrArg (_ + ·) ?_) h₂
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (hg j)] with y hy
    exact Finset.sum_congr rfl fun i _ => by rw [hy i]
  exact ⟨u,⟨hc,hw,fun j => weak_implies_pde b (hc j) (hc (j+1)) (hw j)⟩,he⟩

end Henrot.Slide
#print axioms Henrot.Slide.weak_implies_pde
#print axioms Henrot.Slide.chain_exists
end
