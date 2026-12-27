import NormTesting

/-! Smooth families on a fixed compact set, in the uniform norm. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric Euclid
open scoped ContDiff Classical
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

def assemble (g : Fin n → H) : Point n →L[ℝ] H :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).smulRight (g i)

theorem assemble_apply (g : Fin n → H) (w : Point n) :
    assemble g w = ∑ i, w i • g i := by
  rw [assemble,ContinuousLinearMap.sum_apply]
  rfl

theorem assemble_contDiffAt {g : Fin n → Point n → H} {t : Point n} {k : WithTop ℕ∞}
    (h : ∀ i, ContDiffAt ℝ k (g i) t) :
    ContDiffAt ℝ k (fun u => assemble fun i => g i u) t := by
  apply ContDiffAt.sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ (Point n) H)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)).contDiff.contDiffAt.comp t (h i)

variable {V K : Set (Point n)} {f : Point n → Point n → ℝ}

def Joint (V K : Set (Point n)) (f : Point n → Point n → ℝ) : Prop :=
  ∀ t ∈ V, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (t,y)

def time (i : Fin n) (f : Point n → Point n → ℝ) (t y : Point n) :=
  fderiv ℝ (Function.uncurry f) (t,y) (axis 1 i,0)

def space (i : Fin n) (f : Point n → Point n → ℝ) (t y : Point n) :=
  fderiv ℝ (Function.uncurry f) (t,y) (0,axis 1 i)

theorem Joint.time_smooth (h : Joint V K f) (i : Fin n) : Joint V K (time i f) :=
  fun t ht y hy => ((h t ht y hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Joint.space_smooth (h : Joint V K f) (i : Fin n) : Joint V K (space i f) :=
  fun t ht y hy => ((h t ht y hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Joint.time_eq (h : Joint V K f) {t y : Point n} (ht : t ∈ V) (hy : y ∈ K) (i : Fin n) :
    time i f t y = D 1 i (fun s => f s y) t := by
  let G := fun s : Point n => (s,y)
  have hg : HasFDerivAt G ((ContinuousLinearMap.id ℝ (Point n)).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
  have hd := ((h t ht y hy).differentiableAt (by simp)).hasFDerivAt.comp t (f := G) hg
  change _ = fderiv ℝ (Function.uncurry f ∘ G) t _
  rw [hd.fderiv]
  rfl

theorem Joint.space_eq (h : Joint V K f) {t y : Point n} (ht : t ∈ V) (hy : y ∈ K) (i : Fin n) :
    space i f t y = D 1 i (f t) y := by
  have hd := ((h t ht y hy).differentiableAt (by simp)).hasFDerivAt.comp y
    ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  change _ = fderiv ℝ (Function.uncurry f ∘ Prod.mk t) y _
  rw [hd.fderiv]
  rfl

theorem Joint.deriv (h : Joint V K f) {t y : Point n} (ht : t ∈ V) (hy : y ∈ K) :
    HasFDerivAt (fun u => f u y) (assemble fun i => time i f t y) t := by
  have hd : DifferentiableAt ℝ (fun s => f s y) t :=
    ((h t ht y hy).differentiableAt (by simp)).comp t (f := fun s => (s,y))
      (differentiableAt_id.prodMk (differentiableAt_const y))
  suffices he : assemble (fun i => time i f t y) = fderiv ℝ (fun s => f s y) t by
    rw [he]
    exact hd.hasFDerivAt
  ext w
  rw [assemble_apply,grad_decomp]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.time_eq ht hy,smul_eq_mul,mul_comm,D,axis,one_smul]
  rfl

def pack (K : Set (Point n)) (f : Point n → Point n → ℝ) (t : Point n) : C(↥K,ℝ) :=
  if h : ContinuousOn (f t) K then ⟨fun y => f t y.val,continuousOn_iff_continuous_restrict.mp h⟩ else 0

theorem Joint.pack_eq (h : Joint V K f) {t : Point n} (ht : t ∈ V) (y : ↥K) :
    pack K f t y = f t y.val := by
  have hc : ContinuousOn (f t) K := by
    intro z hz
    exact ((h t ht z hz).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  rw [pack,dif_pos hc]
  rfl

theorem Joint.pack_cont (h : Joint V K f) : ContinuousOn (pack K f) V := by
  rw [continuousOn_iff_continuous_restrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  have he : Function.uncurry (fun t : ↥V => fun y : ↥K => pack K f t y) =
      Function.uncurry f ∘ fun p => (p.1.val,p.2.val) :=
    funext fun p => h.pack_eq p.1.property p.2
  change Continuous (Function.uncurry (fun t : ↥V => fun y : ↥K => pack K f t y))
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (h _ p.1.property _ p.2.property).continuousAt.comp
    (f := fun q : ↥V × ↥K => (q.1.val,q.2.val))
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousAt

end Henrot.Slide
#print axioms Henrot.Slide.Joint.deriv
#print axioms Henrot.Slide.Joint.pack_cont
end
