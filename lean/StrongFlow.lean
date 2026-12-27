import ShiftTransport

/-! Smooth dependence of the pullback in L² through the projected graph
equations. Both values and all first derivatives are included. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff InnerProductSpace Classical
variable {n : ℕ} {U V : Set (Point n)}

theorem complete_jet (U : Set (Point n)) : CompleteSpace (JetSpace U) := by
  let e : JetSpace U ≃ᵤ (Option (Fin n) → Scalar U) :=
    ⟨WithLp.equiv 2 _,PiLp.uniformContinuous_equiv 2 _,PiLp.uniformContinuous_equiv_symm 2 _⟩
  exact e.completeSpace_iff.mpr inferInstance

namespace Flow
variable (P : Flow U V) (ho : IsDomain U) {u : ℕ → Point n → ℝ}

def velocity (i : Fin n) (t : Point n) : JetSpace U →L[ℝ] Scalar U :=
  ∑ k, (weight ho (time i (fun s y => P.T s y k)) t).comp (take U (some k))

theorem velocity_smooth (i : Fin n) {t : Point n} (ht : t ∈ V) :
    ContDiffAt ℝ ∞ (P.velocity ho i) t := by
  apply ContDiffAt.sum
  intro k _
  exact (weight_smooth ho P.openV ((P.smoothT.coord _ k).time_smooth i) ht).clm_comp contDiffAt_const

theorem velocity_val {f : Point n → ℝ} (hf : ContDiffOn ℝ ∞ f U) {t : Point n}
    (ht : t ∈ V) {z : JetSpace U} (hz : Pulled (P.T t) f z) (i : Fin n) :
    ⇑(P.velocity ho i t z) =ᵐ[volume.restrict U] time i (fun s => f ∘ P.T s) t := by
  rw [velocity,ContinuousLinearMap.sum_apply]
  let g := fun k y => time i (fun s x => P.T s x k) t y * D 1 k f (P.T t y)
  refine EventuallyEq.trans (sum_rep (g := g) ?_) ?_
  · intro k
    filter_upwards [weight_coe ho ((P.smoothT.coord _ k).time_smooth i) ht (z (some k)),
      hz.der k] with y h₁ h₂
    exact h₁.trans (congrArg (_ * ·) h₂)
  · filter_upwards [ae_restrict_mem ho.2.1.measurableSet] with y hy
    exact (P.dir_comp ho.2.1 hf ht hy i).symm

include ho in
theorem raw_jets (d : Chain U u) :
    ∃ z : ℕ → Point n → JetSpace U, ∀ j, ∀ t ∈ V,
      Pulled (P.T t) (u j) (z j t) ∧ ‖z j t none‖^2 ≤ 2 * mass U (u j) := by
  choose z h using fun j t (ht : t ∈ V) => P.pull ho ht (d.finite j)
  refine ⟨fun j t => if ht : t ∈ V then z j t ht else 0,fun j t ht => ?_⟩
  simpa only [dif_pos ht] using h j t ht

set_option maxHeartbeats 600000 in
include ho in
theorem strong (b : Rounded U) (d : Chain U u) :
    ∃ W : Set (Point n), IsOpen W ∧ 0 ∈ W ∧ W ⊆ V ∧
      ∀ j, Good W U (fun t => u j ∘ P.T t) ∧
        ∀ i, Good W U (fun t => D 1 i (u j) ∘ P.T t) := by
  letI := complete_jet U
  obtain ⟨W,hw,h₀,hsub,F,hF,hsolve⟩ := solve_near_zero P.openV P.base (ClassGraph U)
    (P.L ho) (P.R ho) (P.B ho) (P.L_smooth ho) (P.R_smooth ho) (P.B_smooth ho)
    (P.L_start ho) (P.R_start ho)
  obtain ⟨z,hz⟩ := P.raw_jets ho d
  let v := fun j t => z j t none
  have he (j) (t) (ht : t ∈ W) : z j t = F t (v (j+1) t) := by
    have hv := hsub ht
    have hy := (hz j t hv).1
    exact hsolve t ht _ _ (P.L_graph ho hv (d.finite j).smooth hy)
      (P.constraint ho hv hy (hz (j+1) t hv).1.val (d.weak j))
  have hv (j) : Models W (v j) (fun t => u j ∘ P.T t) :=
    fun t ht => (hz j t (hsub ht)).1.val
  have hj (j) : Joint W U (fun t => u j ∘ P.T t) :=
    fun t ht => P.joint_comp ho.2.1 (d.finite j).smooth t (hsub ht)
  have hb (j) : ∃ B ≥ (0:ℝ), ∀ t ∈ W, ‖v j t‖ ≤ B := by
    refine ⟨√(2 * mass U (u j)),sqrt_nonneg _,fun t ht => ?_⟩
    exact le_sqrt_of_sq_le (hz j t (hsub ht)).2
  let op := fun i t => (P.velocity ho i t).comp (F t)
  have hop : ∀ i, ∀ t ∈ W, ContDiffAt ℝ ∞ (op i) t := fun i t ht =>
    (P.velocity_smooth ho i (hsub ht)).clm_comp (hF t ht)
  have hder (j i) : Models W (fun t => op i t (v (j+1) t)) (time i (fun t => u j ∘ P.T t)) := by
    intro t ht
    dsimp only [op]
    rw [ContinuousLinearMap.comp_apply,←he j t ht]
    exact P.velocity_val ho (d.finite j).smooth (hsub ht) (hz j t (hsub ht)).1 i
  refine ⟨W,hw,h₀,hsub,?_⟩
  have hs := bootstrap b hw v _ hj hv hb op hop hder
  intro j
  refine ⟨⟨hj j,v j,hv j,hs j⟩,fun i => ?_⟩
  refine ⟨fun t ht => P.joint_comp ho.2.1 (D_on ho.2.1 (d.finite j).smooth i) t
    (hsub ht),fun t => take U (some i) (F t (v (j+1) t)),?_,?_⟩
  · intro t ht
    dsimp only
    rw [←he j t ht]
    exact (hz j t (hsub ht)).1.der i
  · exact fun t ht => (take U (some i)).contDiff.contDiffAt.comp t
      ((hF t ht).clm_apply (hs (j+1) t ht))

end Flow
end Henrot.Slide
#print axioms Henrot.Slide.Flow.strong
end
