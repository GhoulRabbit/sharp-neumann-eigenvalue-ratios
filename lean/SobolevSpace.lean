import NormLift

/-! A Hilbert realization of the centered weak H¹ space.
The first component is the scalar function and the other components
are the distributional partial derivatives. -/
noncomputable section
namespace Henrot.Graph
open Real Set Filter Topology MeasureTheory
open scoped InnerProduct InnerProductSpace ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {g : Point n → Point n}

abbrev Scalar (Ω : Set (Point n)) := Lp ℝ 2 (volume.restrict Ω)
abbrev JetSpace (Ω : Set (Point n)) := PiLp 2 (fun _ : Option (Fin n) => Scalar Ω)

theorem inner_rep {x y : Scalar Ω} {u v : Point n → ℝ}
    (hx : ⇑x =ᵐ[volume.restrict Ω] u) (hy : ⇑y =ᵐ[volume.restrict Ω] v) :
    ⟪x,y⟫_ℝ = ∫ t in Ω, u t * v t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hy] with t h₁ h₂
  simp only [h₁,h₂,RCLike.inner_apply',conj_trivial]

theorem mass_rep {x : Scalar Ω} (hx : ⇑x =ᵐ[volume.restrict Ω] u) :
    ‖x‖^2 = mass Ω u := by
  rw [←real_inner_self_eq_norm_sq,inner_rep hx hx]
  simp only [mass,pow_two]

variable (ho : IsDomain Ω)

def unit : Scalar Ω := (constant_H1 ho).1.toLp _
def sample {φ : Point n → ℝ} (hφ : test Ω φ) : Scalar Ω :=
  (cont_memL2 ho.2.2.1 hφ.1.continuous).toLp _
def slope {φ : Point n → ℝ} (hφ : test Ω φ) (i : Fin n) : Scalar Ω :=
  (cont_memL2 ho.2.2.1
    ((hφ.1.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := (Pi.single i 1 : Point n))))).toLp _

def center : Submodule ℝ (JetSpace Ω) where
  carrier := {z | ⟪z none,unit ho⟫_ℝ = 0 ∧
    ∀ φ, ∀ hφ : test Ω φ, ∀ i, ⟪z none,slope ho hφ i⟫_ℝ =
      -⟪z (some i),sample ho hφ⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨?_,fun φ hφ i => ?_⟩
    · simp only [PiLp.add_apply,inner_add_left,hx.1,hy.1,add_zero]
    · simp only [PiLp.add_apply,inner_add_left,hx.2 φ hφ i,hy.2 φ hφ i,neg_add]
  smul_mem' := by
    intro c x hx
    refine ⟨?_,fun φ hφ i => ?_⟩
    · simp only [PiLp.smul_apply,real_inner_smul_left,hx.1,mul_zero]
    · simp only [PiLp.smul_apply,real_inner_smul_left,hx.2 φ hφ i,mul_neg]

theorem closed : IsClosed (center ho : Set (JetSpace Ω)) := by
  have ev (i : Option (Fin n)) : Continuous fun z : JetSpace Ω => z i :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Option (Fin n) => Scalar Ω) i).continuous
  change IsClosed ({z : JetSpace Ω | ⟪z none,unit ho⟫_ℝ = 0} ∩
    {z : JetSpace Ω | ∀ φ, ∀ hφ : test Ω φ, ∀ i, ⟪z none,slope ho hφ i⟫_ℝ =
      -⟪z (some i),sample ho hφ⟫_ℝ})
  apply IsClosed.inter (isClosed_eq ((ev _).inner continuous_const)
    continuous_const)
  simp only [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((ev _).inner continuous_const)
      ((ev _).inner continuous_const).neg

instance complete : CompleteSpace (center ho) := by
  let e : JetSpace Ω ≃ᵤ (Option (Fin n) → Scalar Ω) :=
    ⟨WithLp.equiv 2 _,PiLp.uniformContinuous_equiv 2 _,PiLp.uniformContinuous_equiv_symm 2 _⟩
  letI : CompleteSpace (JetSpace Ω) := e.completeSpace_iff.mpr inferInstance
  exact (closed ho).completeSpace_coe

def view : center ho →L[ℝ] Scalar Ω :=
  (PiLp.proj 2 (fun _ : Option (Fin n) => Scalar Ω) none).comp (center ho).subtypeL

structure Represents (z : center ho) (u : Point n → ℝ) (g : Point n → Point n) : Prop where
  value : ⇑(view ho z) =ᵐ[volume.restrict Ω] u
  grad : ∀ i, ⇑(z.val (some i)) =ᵐ[volume.restrict Ω] (fun x => g x i)

theorem encode (hu : IsH1 Ω u g) (hc : (∫ x in Ω, u x) = 0) :
    ∃ z : center ho, Represents ho z u g := by
  let x : JetSpace Ω := (WithLp.equiv 2 _).symm (fun i : Option (Fin n) =>
    i.elim (hu.1.toLp u) (fun j => (hu.2.1 j).toLp _))
  have h₀ : ⇑(x none) =ᵐ[volume.restrict Ω] u := hu.1.coeFn_toLp
  have h₁ (i) : ⇑(x (some i)) =ᵐ[volume.restrict Ω] (fun t => g t i) :=
    (hu.2.1 i).coeFn_toLp
  have hh : x ∈ center ho := by
    refine ⟨?_,fun φ hφ i => ?_⟩
    · unfold unit
      rw [inner_rep h₀ (constant_H1 ho).1.coeFn_toLp]
      simpa only [mul_one] using hc
    · unfold slope sample
      rw [inner_rep h₀ (MemLp.coeFn_toLp _),inner_rep (h₁ i) (MemLp.coeFn_toLp _)]
      exact hu.2.2 φ hφ i
  exact ⟨⟨x,hh⟩,h₀,h₁⟩

theorem magnitude {z : center ho} (h : Represents ho z u g) :
    ‖z‖^2 = mass Ω u + energy Ω g := by
  change ‖z.val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  have h₀ : ‖z.val none‖^2 = mass Ω u := mass_rep h.value
  rw [h₀]
  congr 1
  have hi (i : Fin n) : MemLp (fun x => g x i) 2 (volume.restrict Ω) :=
    (Lp.memLp _).ae_eq (h.grad i)
  unfold energy
  rw [integral_finset_sum _ (fun i _ => (hi i).integrable_sq)]
  exact Finset.sum_congr rfl fun i _ => mass_rep (h.grad i)

end Henrot.Graph
#print axioms Henrot.Graph.closed
#print axioms Henrot.Graph.encode
#print axioms Henrot.Graph.magnitude
end

/-! A uniform Lipschitz bound on the closure gives precompactness in L². -/
noncomputable section
namespace Henrot.Graph
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ContDiff
variable {n : ℕ} {Ω : Set (Point n)}

abbrev Wall (Ω : Set (Point n)) := BoundedContinuousFunction (↥(closure Ω)) ℝ

def ExtendsTo (v : Scalar Ω) (f : Wall Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, ∀ hx : x ∈ closure Ω, v x = f ⟨x,hx⟩

def LipControl (v : Scalar Ω) (C : ℝ) : Prop :=
  ∃ f : Wall Ω, ExtendsTo v f ∧ (∀ x, |f x| ≤ C) ∧
    ∀ x y, dist (f x) (f y) ≤ C * dist x y

variable (ho : IsDomain Ω)

theorem dist_le {v w : Scalar Ω} {f g : Wall Ω}
    (hv : ExtendsTo v f) (hw : ExtendsTo w g) :
    dist v w ≤ dist f g * ‖unit ho‖ := by
  rw [dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hone : ⇑(unit ho) =ᵐ[volume.restrict Ω] (fun _ => (1:ℝ)) :=
    (constant_H1 ho).1.coeFn_toLp
  filter_upwards [ae_restrict_mem ho.2.1.measurableSet,hv,hw,Lp.coeFn_sub v w,hone]
    with x hx hvx hwx hs h₀
  rw [hs,Pi.sub_apply,hvx (subset_closure hx),hwx (subset_closure hx),h₀,norm_one,mul_one,
    ←dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist _

include ho in
theorem precompact {C : ℝ} (v : ℕ → Scalar Ω) (h : ∀ j, LipControl (v j) C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, Tendsto (fun j => v (φ j)) atTop (𝓝 w) := by
  letI : CompactSpace (↥(closure Ω)) := isCompact_iff_compactSpace.mp ho.2.2.1.isCompact_closure
  choose f he hb hl using h
  have hc : IsCompact (closure (range f)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc
    · rintro _ x ⟨j,rfl⟩
      exact abs_le.mp (hb j x)
    · apply Metric.equicontinuous_of_continuity_modulus (fun t => C*t)
      · simpa only [mul_zero,id_eq] using
          ((tendsto_const_nhds (x := C)).mul (tendsto_id (x := 𝓝 (0:ℝ))))
      rintro x y ⟨_,j,rfl⟩
      exact hl j x y
  obtain ⟨w,_,φ,hφ,ht⟩ := hc.tendsto_subseq (fun j => subset_closure (mem_range_self j))
  refine ⟨φ,hφ,cauchySeq_tendsto_of_complete ?_⟩
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have h₁ := cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq
  have h₂ := h₁.mul (tendsto_const_nhds (x := ‖unit ho‖))
  rw [zero_mul] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => dist_nonneg) (fun j => dist_le ho (he (φ j.1)) (he (φ j.2)))

end Henrot.Graph
#print axioms Henrot.Graph.precompact
end

/-! The normal operator of the centered graph inclusion is the weak
shifted Neumann resolvent. Its iterated ranges define the regularity
properties used below. -/
noncomputable section
namespace Henrot.Graph
open Real Set Filter Topology MeasureTheory
open scoped InnerProduct InnerProductSpace ContDiff
variable {n : ℕ} {Ω : Set (Point n)} (ho : IsDomain Ω)

def grad (z : center ho) (x : Point n) (i : Fin n) : ℝ := z.val (some i) x

theorem decode (z : center ho) :
    IsH1 Ω (view ho z) (grad ho z) ∧ (∫ x in Ω, view ho z x) = 0 := by
  have h : ⟪view ho z,unit ho⟫_ℝ = 0 ∧ ∀ φ, ∀ hφ : test Ω φ, ∀ i,
      ⟪view ho z,slope ho hφ i⟫_ℝ = -⟪z.val (some i),sample ho hφ⟫_ℝ := z.property
  constructor
  · refine ⟨Lp.memLp _,fun i => Lp.memLp (z.val (some i)),fun φ hφ i => ?_⟩
    have he := h.2 φ hφ i
    unfold slope sample at he
    rw [inner_rep (x := view ho z) EventuallyEq.rfl (MemLp.coeFn_toLp _),
      inner_rep (x := z.val (some i)) EventuallyEq.rfl (MemLp.coeFn_toLp _)] at he
    exact he
  have he := h.1
  unfold unit at he
  rw [inner_rep (x := view ho z) EventuallyEq.rfl (MemLp.coeFn_toLp _)] at he
  simpa only [mul_one] using he

def Shift (a b : center ho) : Prop :=
  ∀ z : center ho, ⟪b,z⟫_ℝ = ⟪view ho a,view ho z⟫_ℝ

theorem shift_test {a b : center ho} (h : Shift ho a b) {u : Point n → ℝ}
    {g : Point n → Point n} (hu : IsH1 Ω u g) (hc : (∫ x in Ω, u x) = 0) :
    (∫ x in Ω, view ho b x * u x) + (∫ x in Ω, ∑ i, grad ho b x i * g x i) =
      ∫ x in Ω, view ho a x * u x := by
  obtain ⟨z,hz⟩ := encode ho hu hc
  have he : ⟪b.val,z.val⟫_ℝ = ⟪view ho a,view ho z⟫_ℝ := h z
  rw [PiLp.inner_apply,Fintype.sum_option,
    inner_rep (x := view ho a) EventuallyEq.rfl hz.value] at he
  change ⟪view ho b,view ho z⟫_ℝ + (∑ i, ⟪b.val (some i),z.val (some i)⟫_ℝ) = _ at he
  rw [inner_rep (x := view ho b) EventuallyEq.rfl hz.value] at he
  have hi (i : Fin n) : Integrable (fun x => grad ho b x i * g x i) (volume.restrict Ω) :=
    ((decode ho b).1.2.1 i).integrable_mul (hu.2.1 i)
  rw [←he,integral_finset_sum _ (fun i _ => hi i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    (inner_rep (x := b.val (some i)) EventuallyEq.rfl (hz.grad i)).symm

theorem nonzero (hn : 0 < n) : ∃ z, view ho z ≠ 0 := by
  let i : Fin n := ⟨0,hn⟩
  let u : Point n → ℝ := fun x => x i
  have hu : ContDiff ℝ ∞ u := contDiff_apply ℝ ℝ i
  obtain ⟨m,hm,hc⟩ := (restriction_H1 ho.2.2.1 (hu.differentiable (by simp))
    (hu.continuous_fderiv (by simp))).center ho
  obtain ⟨z,hz⟩ := encode ho hm hc
  refine ⟨z,fun he => ?_⟩
  have h₀ : mass Ω (fun x => u x+m) = 0 := by
    rw [←mass_rep hz.value,he,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have h (x : Point n) (hx : x ∈ Ω) : x i + m = 0 := by
    by_contra h'
    exact Euclid.boundary_zero ho ((hu.continuous.add continuous_const).pow 2)
      (subset_closure hx) (fun _ _ => sq_nonneg _) h₀ (sq_pos_of_ne_zero h')
  obtain ⟨x,hx⟩ := ho.1
  have ht : Tendsto (fun t : ℝ => x + t • (Pi.single i 1 : Point n)) (𝓝[>] 0) (𝓝 x) := by
    simpa only [ContinuousWithinAt,id_eq,zero_smul,add_zero] using
      ((continuous_const (y := x)).add (continuous_id.smul
        (continuous_const (y := (Pi.single i 1 : Point n))))).continuousAt.continuousWithinAt
        (s := Ioi (0:ℝ)) (x := 0)
  obtain ⟨t,ht,hp⟩ := ((ht.eventually (ho.2.1.eventually_mem hx)).and self_mem_nhdsWithin).exists
  have hd := h _ ht
  simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at hd
  exact (show 0 < t from hp).ne' (by linarith only [hd,h x hx])

end Henrot.Graph
#print axioms Henrot.Graph.decode
#print axioms Henrot.Graph.shift_test
#print axioms Henrot.Graph.nonzero
end
