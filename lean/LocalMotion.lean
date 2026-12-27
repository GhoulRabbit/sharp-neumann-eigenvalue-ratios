import StrongFlow

/-! Local closure properties of smooth L² families. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V O : Set (Point n)} {f g a : Point n → Point n → ℝ}

def Seen (V U O : Set (Point n)) (f : Point n → Point n → ℝ) : Prop :=
  ∃ g, Good V U g ∧ ∀ t ∈ V, ∀ y ∈ U ∩ O, g t y = f t y

theorem Good.seen (h : Good V U f) (O : Set (Point n)) : Seen V U O f :=
  ⟨f,h,fun _ _ _ _ => rfl⟩

theorem Seen.congr (h : Seen V U O f)
    (he : ∀ t ∈ V, ∀ y ∈ U ∩ O, f t y = g t y) : Seen V U O g := by
  obtain ⟨w,hw,hh⟩ := h
  exact ⟨w,hw,fun t ht y hy => (hh t ht y hy).trans (he t ht y hy)⟩

theorem Seen.mul (ho : IsDomain U) (hv : IsOpen V) (ha : Joint V (closure U) a)
    (h : Seen V U O f) : Seen V U O (fun t y => a t y * f t y) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨_,hw.mul ho hv ha,fun t ht y hy => congrArg (_ * ·) (he t ht y hy)⟩

theorem Seen.add (hf : Seen V U O f) (hg : Seen V U O g) :
    Seen V U O (fun t y => f t y + g t y) := by
  obtain ⟨w,hw,he⟩ := hf
  obtain ⟨z,hz,hq⟩ := hg
  exact ⟨_,hw.add hz,fun t ht y hy => congrArg₂ (· + ·) (he _ ht _ hy) (hq _ ht _ hy)⟩

theorem Seen.sub (hf : Seen V U O f) (hg : Seen V U O g) :
    Seen V U O (fun t y => f t y - g t y) := by
  obtain ⟨w,hw,he⟩ := hf
  obtain ⟨z,hz,hq⟩ := hg
  exact ⟨_,hw.sub hz,fun t ht y hy => congrArg₂ (· - ·) (he _ ht _ hy) (hq _ ht _ hy)⟩

theorem Seen.sum {ι : Type*} (I : Finset ι) {w : ι → Point n → Point n → ℝ}
    (h : ∀ i ∈ I, Seen V U O (w i)) :
    Seen V U O (fun t y => ∑ i ∈ I, w i t y) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Good.seen ⟨fun _ _ _ _ => contDiffAt_const,_,Models.zero,
      fun _ _ => contDiffAt_const⟩ _
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

def dir (i : Fin n) (f : Point n → Point n → ℝ) (t y : Point n) :=
  D 1 i (fun s => f s y) t

theorem Seen.diff (b : Rounded U) (hv : IsOpen V) (h : Seen V U O f) (i : Fin n) :
    Seen V U O (dir i f) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨_,hw.time_good b hv i,fun t ht y hy => ?_⟩
  rw [hw.1.time_eq ht hy.1]
  apply D_congr
  filter_upwards [hv.mem_nhds ht] with s hs
  exact he _ hs _ hy

theorem Seen.mem (ho : IsOpen U) (hO : IsOpen O) (h : Seen V U O f)
    {t : Point n} (ht : t ∈ V) : MemLp (f t) 2 (volume.restrict (U ∩ O)) := by
  obtain ⟨w,hw,he⟩ := h
  have hi := (hw.mem ht).mono_measure (Measure.restrict_mono
    (show U ∩ O ⊆ U from inter_subset_left) (le_refl _))
  exact hi.ae_eq ((ae_restrict_mem (ho.inter hO).measurableSet).mono (he t ht))

end Henrot.Slide
#print axioms Henrot.Slide.Seen.diff
#print axioms Henrot.Slide.Seen.mem
end
