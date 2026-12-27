import ClassicalChain

/-! Transport the values and original derivatives separately.
Applying L recovers the ordinary jet after composition. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)} {f : Point n → ℝ} {z : JetSpace U}

structure Pulled (T : Point n → Point n) (f : Point n → ℝ) (z : JetSpace U) : Prop where
  val : ⇑(z none) =ᵐ[volume.restrict U] f ∘ T
  der : ∀ i, ⇑(z (some i)) =ᵐ[volume.restrict U] D 1 i f ∘ T

def ClassGraph (U : Set (Point n)) : Set (JetSpace U) :=
  {z | ∃ f, ContDiffOn ℝ ∞ f U ∧ Pulled id f z}

theorem Pulled.classic (h : Pulled id f z) (hs : ContDiffOn ℝ ∞ f U) : Classic U f :=
  ⟨hs,(Lp.memLp _).ae_eq h.val,fun i => (Lp.memLp _).ae_eq (h.der i)⟩

theorem sum_rep {u : Fin n → Scalar U} {g : Fin n → Point n → ℝ}
    (h : ∀ i, ⇑(u i) =ᵐ[volume.restrict U] g i) :
    ⇑(∑ i, u i) =ᵐ[volume.restrict U] fun y => ∑ i, g i y := by
  have he := Models.sum (V := univ) (r := fun i _ => u i) (φ := fun i _ => g i)
    Finset.univ (fun i _ _ => h i)
  exact he 0 (mem_univ _)

namespace Flow
variable (P : Flow U V) (ho : IsDomain U) {t : Point n}

include ho in
theorem pull (ht : t ∈ V) (hf : Classic U f) :
    ∃ z : JetSpace U, Pulled (P.T t) f z ∧ ‖z none‖^2 ≤ 2 * mass U f := by
  obtain ⟨h₁,h₂⟩ := P.comp_bound ho ht hf.smooth.continuousOn hf.value
  have h₃ (i) := (P.comp_bound ho ht (D_on ho.2.1 hf.smooth i).continuousOn (hf.slope i)).1
  let y : JetSpace U := (WithLp.equiv 2 _).symm (fun k : Option (Fin n) =>
    k.elim (h₁.toLp _) (fun i => (h₃ i).toLp _))
  have h : Pulled (P.T t) f y := ⟨h₁.coeFn_toLp,fun i => (h₃ i).coeFn_toLp⟩
  exact ⟨y,h,(mass_rep h.val).trans_le h₂⟩

theorem L_data (ht : t ∈ V) (hs : ContDiffOn ℝ ∞ f U)
    (hz : Pulled (P.T t) f z) : Pulled id (f ∘ P.T t) (P.L ho t z) := by
  constructor
  · rw [L,block_zero]
    exact hz.val
  · intro i
    rw [L,block_some]
    let g := fun k y => P.M i k t y * D 1 k f (P.T t y)
    refine EventuallyEq.trans (sum_rep (g := g) ?_) ?_
    · intro k
      filter_upwards [weight_coe ho (P.M_smooth i k) ht (z (some k)),hz.der k] with y h₁ h₂
      rw [h₁,h₂]
      rfl
    · filter_upwards [ae_restrict_mem ho.2.1.measurableSet] with y hy
      change (∑ k, g k y) = D 1 i (f ∘ P.T t) y
      rw [P.coord_comp ho.2.1 hs ht hy]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem L_graph (ht : t ∈ V) (hs : ContDiffOn ℝ ∞ f U) (hz : Pulled (P.T t) f z) :
    P.L ho t z ∈ ClassGraph U :=
  ⟨_,hs.comp (P.smoothT.slice ht).contDiffOn (P.forward _ ht),P.L_data ho ht hs hz⟩

include ho in
theorem classic_pull (ht : t ∈ V) (hf : Classic U f) : Classic U (f ∘ P.T t) := by
  obtain ⟨y,hy,_⟩ := P.pull ho ht hf
  exact (P.L_data ho ht hf.smooth hy).classic
    (hf.smooth.comp (P.smoothT.slice ht).contDiffOn (P.forward _ ht))

theorem R_data (ht : t ∈ V) (hz : Pulled (P.T t) f z) (i : Fin n) :
    ⇑(P.R ho t z (some i)) =ᵐ[volume.restrict U] fun y =>
      ∑ k, P.N i k t y * D 1 k f (P.T t y) := by
  rw [R,block_some]
  apply sum_rep
  intro k
  filter_upwards [weight_coe ho (P.N_smooth i k) ht (z (some k)),hz.der k] with y h₁ h₂
  rw [h₁,h₂]
  rfl

end Flow
end Henrot.Slide
#print axioms Henrot.Slide.Flow.L_graph
#print axioms Henrot.Slide.Flow.classic_pull
#print axioms Henrot.Slide.Flow.R_data
end
