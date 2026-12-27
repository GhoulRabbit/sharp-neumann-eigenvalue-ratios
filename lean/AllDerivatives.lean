import SlideRows

/-! All spatial derivatives are locally square integrable up to any
wall admitting a smooth system of tangential slides. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V O W : Set (Point n)} {p : Fin n} {u : ℕ → Point n → ℝ}

theorem Flow.orders (P : Flow U V) (b : Rounded U) (d : Chain U u)
    (hs : Slides P O p) (ho : IsOpen O) (L : List (Fin n)) (j : ℕ) :
    MemLp (partials (u j) L) 2 (volume.restrict (U ∩ O)) := by
  obtain ⟨W,hw,h₀,hsub,hg⟩ := P.strong b.domain b d
  have he (M : List (Fin n)) : ∀ k,
      Seen W U O (fun t => partials (u k) M ∘ P.T t) ∧
      ∀ i, Seen W U O (fun t => D 1 i (partials (u k) M) ∘ P.T t) := by
    induction M with
    | nil =>
      exact fun k => ⟨(hg k).1.seen O,fun i => ((hg k).2 i).seen O⟩
    | cons i M ih =>
      intro k
      have h₁ := (d.finite k).smooth
      have h₂ := (d.finite (k+1)).smooth
      have ht : Seen W U O (fun t => lap 1 (partials (u k) M) ∘ P.T t) := by
        apply ((ih k).1.sub (ih (k+1)).1).congr
        intro t ht y hy
        exact (partials_equation b.domain.2.1 h₁ h₂ (d.pde k) M _
          (P.forward t (hsub ht) hy.1)).symm
      exact ⟨(ih k).2 i,fun r => P.hessian b hs hw hsub
        (partials_smooth b.domain.2.1 h₁ M) (ih k).2 ht r i⟩
  simpa only [P.startT,Function.comp_id] using (he L j).1.mem b.domain.2.1 ho h₀

def Sliding (U : Set (Point n)) : Prop :=
  ∀ x ∈ frontier U, ∃ V O : Set (Point n), IsOpen O ∧ x ∈ O ∧
    ∃ P : Flow U V, ∃ p, Slides P O p

theorem all_orders (b : Rounded U) (d : Chain U u) (hs : Sliding U) (j : ℕ) :
    AllOrders U (u j) := by
  refine ⟨(d.finite j).smooth,fun L => ?_⟩
  let f := partials (u j) L
  have hc : ContinuousOn f U := (partials_smooth b.domain.2.1 (d.finite j).smooth L).continuousOn
  have hloc : LocallyIntegrableOn (fun y => f y ^ 2) (closure U) (volume.restrict U) := by
    intro x hx
    by_cases h : x ∈ U
    · obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (b.domain.2.1.mem_nhds h)
      exact ⟨closedBall x r,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),
        ((hc.mono hr').pow 2).integrableOn_compact (isCompact_closedBall _ _)⟩
    obtain ⟨V,O,ho,hx',P,p,hp⟩ := hs x ⟨hx,fun hi => h (interior_subset hi)⟩
    refine ⟨O,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx'),?_⟩
    rw [IntegrableOn,Measure.restrict_restrict ho.measurableSet,inter_comm]
    exact (P.orders b d hp ho L j).integrable_sq
  have h := hloc.integrableOn_isCompact b.domain.2.2.1.isCompact_closure
  rw [IntegrableOn,Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_self_of_subset_right subset_closure] at h
  exact (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable b.domain.2.1.measurableSet)).mpr h

theorem boundary (hs : ∀ U : Set (Point n), Rounded U → Sliding U)
    (he : Extension n) : BoundaryRegularity n := by
  intro U b hn q hq x hx
  obtain ⟨u,d,h⟩ := chain_exists b q hq
  obtain ⟨V,hv,hy,g,hg,h₁⟩ := he U b hn (u 0) (all_orders b d (hs U b) 0) x hx
  refine ⟨V,hv,hy,g,hg,?_⟩
  filter_upwards [h 0,h₁] with y ha hb hy'
  exact ha.trans (hb hy')

end Henrot.Slide
#print axioms Henrot.Slide.Flow.orders
#print axioms Henrot.Slide.all_orders
#print axioms Henrot.Slide.boundary
end
