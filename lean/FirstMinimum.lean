import Henrot

/-! A centered Rayleigh minimizer gives the first variational value.
The Euler equation below is tested against all functions with weak
square-integrable derivatives. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ} {Ω : Set (Point n)} {u v : Point n → ℝ}
  {g q : Point n → Point n}

theorem IsH1.integrable (hu : IsH1 Ω u g) (ho : IsDomain Ω) :
    Integrable u (volume.restrict Ω) := by
  letI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ho.2.2.1.measure_lt_top⟩
  exact hu.1.integrable (by norm_num)

theorem IsH1.axpy (hu : IsH1 Ω u g) (hv : IsH1 Ω v q) (ho : IsDomain Ω) (t : ℝ) :
    IsH1 Ω (fun x => u x+t*v x) (fun x i => g x i+t*q x i) := by
  refine ⟨hu.1.add (hv.1.const_mul t),fun i =>
    (hu.2.1 i).add ((hv.2.1 i).const_mul t),?_⟩
  intro φ hφ i
  let w := fun x => fderiv ℝ φ x (Pi.single i 1)
  have hw : MemLp w 2 (volume.restrict Ω) := cont_memL2 ho.2.2.1
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h₀ := cont_memL2 ho.2.2.1 hφ.1.continuous
  have h₁ : Integrable (fun x => u x * w x) (volume.restrict Ω) := hu.1.integrable_mul hw
  have h₂ : Integrable (fun x => v x * w x) (volume.restrict Ω) := hv.1.integrable_mul hw
  have h₃ : Integrable (fun x => g x i * φ x) (volume.restrict Ω) := (hu.2.1 i).integrable_mul h₀
  have h₄ : Integrable (fun x => q x i * φ x) (volume.restrict Ω) := (hv.2.1 i).integrable_mul h₀
  simp only [add_mul,mul_assoc]
  rw [integral_add h₁ (h₂.const_mul t),integral_add h₃ (h₄.const_mul t),
    integral_const_mul,integral_const_mul]
  unfold w
  rw [hu.2.2 φ hφ i,hv.2.2 φ hφ i]
  ring

theorem constant_H1 (ho : IsDomain Ω) :
    IsH1 Ω (fun _ => 1) (fun _ _ => 0) := by
  have hc := chain_H1 (F := fun _ => 1) (D := fun _ => 0)
    ho.2.2.1 (u := fun _ => (0:ℝ)) contDiff_const
    (fun t => hasDerivAt_const t (1:ℝ)) continuous_const
  simpa only [zero_mul] using hc

theorem IsH1.center (hv : IsH1 Ω v q) (ho : IsDomain Ω) :
    ∃ m : ℝ, IsH1 Ω (fun x => v x+m) q ∧ (∫ x in Ω, (v x+m)) = 0 := by
  let M := ∫ _x in Ω, (1:ℝ)
  let m := -(∫ x in Ω, v x) / M
  refine ⟨m,?_,?_⟩
  · simpa only [mul_one,mul_zero,add_zero] using hv.axpy (constant_H1 ho) ho m
  have h₁ := Euclid.int_compact ho (continuous_const (y := (1:ℝ)))
  have h₂ := integral_add (hv.integrable ho) (h₁.const_mul m)
  rw [integral_const_mul] at h₂
  simp only [mul_one] at h₂
  rw [h₂]
  change (∫ x in Ω, v x) + (-(∫ x in Ω, v x) / M)*M = 0
  rw [div_mul_cancel₀ _ (show M ≠ 0 from (volume_pos ho).ne'),add_neg_cancel]

theorem IsH1.mass_expand (hu : IsH1 Ω u g) (hv : IsH1 Ω v q) (t : ℝ) :
    mass Ω (fun x => u x+t*v x) =
      mass Ω u + 2*t*(∫ x in Ω, u x*v x) + t^2*mass Ω v := by
  have hi : Integrable (fun x => u x*v x) (volume.restrict Ω) := hu.1.integrable_mul hv.1
  have he (x : Point n) : (u x+t*v x)^2 = u x^2 + 2*t*(u x*v x)+t^2*v x^2 := by ring
  unfold mass
  simp_rw [he]
  rw [integral_add (Integrable.add'' hu.square (hi.const_mul _)) (hv.square.const_mul _),
    integral_add hu.square (hi.const_mul _),integral_const_mul,integral_const_mul]

theorem IsH1.energy_expand (hu : IsH1 Ω u g) (hv : IsH1 Ω v q) (t : ℝ) :
    energy Ω (fun x i => g x i+t*q x i) =
      energy Ω g + 2*t*(∫ x in Ω, ∑ i, g x i*q x i) + t^2*energy Ω q := by
  have hi (i : Fin n) : Integrable (fun x => g x i*q x i) (volume.restrict Ω) :=
    (hu.2.1 i).integrable_mul (hv.2.1 i)
  have h₁ := integrable_finset_sum Finset.univ fun i _ => (hu.2.1 i).integrable_sq
  have h₂ := integrable_finset_sum Finset.univ fun i _ => hi i
  have h₃ := integrable_finset_sum Finset.univ fun i _ => (hv.2.1 i).integrable_sq
  have he (x : Point n) (i : Fin n) : (g x i+t*q x i)^2 =
      (g x i)^2 + 2*t*(g x i*q x i)+t^2*(q x i)^2 := by ring
  unfold energy
  simp only [he,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [integral_add (h₁.add'' (h₂.const_mul _)) (h₃.const_mul _),
    integral_add h₁ (h₂.const_mul _),integral_const_mul,integral_const_mul]

theorem first_variation {A B : ℝ} (h : ∀ t : ℝ, 0 ≤ 2*t*A+t^2*B) : A = 0 := by
  let q := 1+|B|
  have hq : 0 < q := by unfold q; positivity
  have hs : B < 2*q := by unfold q; linarith only [le_abs_self B,abs_nonneg B]
  have hh : 0 ≤ A^2*(B-2*q) := by
    convert mul_nonneg (h (-A/q)) (sq_nonneg q) using 1
    field_simp
    ring
  by_contra hn
  exact not_lt.mpr hh (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) (sub_neg.mpr hs))

end Henrot
#print axioms Henrot.IsH1.axpy
#print axioms Henrot.IsH1.energy_expand
#print axioms Henrot.first_variation
end

/-! Positivity, Euler variation and identification of the variational
index. The input is a smooth representative attaining a single centered
quadratic minimum, with no PDE, trace, or comparison of spectrum assumed. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {u v : Point n → ℝ}
  {g q : Point n → Point n}

structure Minimum (Ω : Set (Point n)) (u : Point n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  centered : (∫ x in Ω, u x) = 0
  unit : mass Ω u = 1
  least : ∀ f g, IsH1 Ω f g → (∫ x in Ω, f x) = 0 →
    energy Ω (gradient u)*mass Ω f ≤ energy Ω g

theorem two_centered (ho : IsDomain Ω) {F : LineTrial n}
    {G : Parameters 1 → Point n → Point n} (hf : ∀ w, IsH1 Ω (F w) (G w)) :
    ∃ w, w ≠ 0 ∧ (∫ x in Ω, F w x) = 0 := by
  let a := ∫ x in Ω, F (pair 1 0) x
  let b := ∫ x in Ω, F (pair 0 1) x
  by_cases ha : a = 0
  · exact ⟨pair 1 0,by simp [pair],ha⟩
  have hw : pair b (-a) ≠ 0 := by
    intro hw
    exact (neg_ne_zero.mpr ha) (congrArg (fun w : Parameters 1 => w.2 0) hw)
  refine ⟨pair b (-a),hw,?_⟩
  have he (x : Point n) :
      F (pair b (-a)) x = b*F (pair 1 0) x + (-a)*F (pair 0 1) x := by
    conv_lhs => rw [pair_expansion (pair b (-a)),map_add,map_smul,map_smul]
    rfl
  simp_rw [he]
  rw [integral_add (((hf _).integrable ho).const_mul _) (((hf _).integrable ho).const_mul _),
    integral_const_mul,integral_const_mul]
  change b*a+(-a)*b = 0
  ring

namespace Minimum
variable (ho : IsDomain Ω) (d : Minimum Ω u)
include ho d

theorem regular : IsH1 Ω u (gradient u) :=
  restriction_H1 ho.2.2.1 (d.smooth.differentiable (by simp)) (d.smooth.continuous_fderiv (by simp))

theorem positive : 0 < energy Ω (gradient u) := by
  have hg : ∀ x, 0 ≤ gradEnergy u x := gradEnergy_nn u
  have hc : Continuous (gradEnergy u) := gradEnergy_cont (d.smooth.of_le (by simp))
  by_contra! hn
  have hz : (∫ x in Ω, gradEnergy u x) = 0 := le_antisymm hn (integral_nonneg hg)
  have he (x : Point n) (hx : x ∈ Ω) : fderivWithin ℝ u Ω x = 0 := by
    have h₀ : gradEnergy u x ≤ 0 := le_of_not_gt
      (Euclid.boundary_zero ho hc (subset_closure hx) (fun _ _ => hg _) hz)
    have h₁ (i : Fin n) : gradient u x i = 0 := by
      have hi : (gradient u x i)^2 ≤ gradEnergy u x :=
        Finset.single_le_sum (f := fun i => (gradient u x i)^2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hi.trans h₀) (sq_nonneg _))
    rw [fderivWithin_of_isOpen ho.2.1 hx]
    apply ContinuousLinearMap.ext
    intro y
    simp only [grad_decomp,h₁,zero_mul,Finset.sum_const_zero,ContinuousLinearMap.zero_apply]
  obtain ⟨p,hp⟩ := ho.1
  have hm : mass Ω u = ∫ x in Ω, u p * u x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.2.1.measurableSet] with x hx
    have h := ho.2.2.2.is_const_of_fderivWithin_eq_zero
      (d.smooth.differentiable (by simp)).differentiableOn he hx hp
    rw [h,pow_two]
  rw [d.unit,integral_const_mul,d.centered,mul_zero] at hm
  exact one_ne_zero hm

theorem stationary (hv : IsH1 Ω v q) (hh : (∫ x in Ω, v x) = 0) :
    (∫ x in Ω, ∑ i, gradient u x i * q x i) =
       energy Ω (gradient u) * ∫ x in Ω, u x*v x := by
  have h₁ := d.regular ho
  apply sub_eq_zero.mp
  apply first_variation (B := energy Ω q - energy Ω (gradient u)*mass Ω v)
  intro t
  have hz : (∫ x in Ω, (u x+t*v x)) = 0 := by
    rw [integral_add (h₁.integrable ho) ((hv.integrable ho).const_mul _),
      integral_const_mul,hh,d.centered,mul_zero,add_zero]
  have h := d.least _ _ (h₁.axpy hv ho t) hz
  rw [h₁.mass_expand hv,h₁.energy_expand hv,d.unit] at h
  linarith only [h]

theorem euler : WeakEigen Ω u (energy Ω (gradient u)) := by
  intro f g hf
  obtain ⟨m,hm,hh⟩ := hf.center ho
  have h := d.stationary ho hm hh
  have hi : Integrable (fun x => u x*f x) (volume.restrict Ω) :=
    (d.regular ho).1.integrable_mul hf.1
  simp_rw [mul_add] at h
  rw [integral_add hi (((d.regular ho).integrable ho).mul_const _),integral_mul_const,d.centered,
    zero_mul,add_zero] at h
  exact h

theorem eigen : Eigen Ω u (energy Ω (gradient u)) :=
  ⟨ho,d.positive ho,d.smooth.of_le (by simp),d.euler ho,d.unit⟩

theorem below_first : energy Ω (gradient u) ≤ neumann Ω 1 := by
  apply le_csInf (first_available ho subset_rfl (d.eigen ho))
  intro L hL
  obtain ⟨_,F,G,h,hp,he⟩ := hL
  obtain ⟨w,hw,hc⟩ := two_centered ho h
  exact le_of_mul_le_mul_right ((d.least _ _ (h w) hc).trans (he w)) (hp w hw)

omit ho in
theorem identifies (b : Rounded Ω) : energy Ω (gradient u) = neumann Ω 1 := by
  apply le_antisymm (d.below_first b.domain)
  simpa only [Nat.cast_one,one_pow,one_mul] using
    henrot_eigen b (d.eigen b.domain) d.smooth (k := 1) zero_lt_one

end Minimum

def MinimumExists (n : ℕ) : Prop :=
  ∀ U : Set (Point n), Rounded U → 0 < n → ∃ f, Minimum U f

theorem smooth_first_of_minimum (input : MinimumExists n) : SmoothFirst n := by
  intro U b hn
  obtain ⟨f,hf⟩ := input U b hn
  exact ⟨f,by rw [←hf.identifies b]; exact hf.eigen b.domain,hf.smooth⟩

theorem henrot_of_minimum {k : ℕ} (hn : 0 < n) (input : MinimumExists n)
    (ho : IsDomain Ω) (hk : 0 < k) : HenrotBound Ω k :=
  henrot_of_smooth_first hn (smooth_first_of_minimum input) ho hk

end Henrot
#print axioms Henrot.Minimum.positive
#print axioms Henrot.Minimum.euler
#print axioms Henrot.Minimum.identifies
#print axioms Henrot.henrot_of_minimum
end
