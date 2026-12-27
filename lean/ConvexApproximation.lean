import CharacteristicField
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Sign of the exterior normal derivative of the gradient length.
Differentiate the Neumann condition along a boundary curve. Convexity
enters only through supporting half-spaces, which force the normal
variation to have nonnegative pairing with the curve velocity. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {x : Point n} {u : Point n → ℝ} {K : Set (Point n)}

def supports (K : Set (Point n)) (x N : Point n) :=
  ∀ y ∈ K, ∑ i, (y i - x i) * N i ≤ 0

theorem supports_mono {x y m k : Point n} (hx : x ∈ K) (hy : y ∈ K)
    (hm : supports K x m) (hk : supports K y k) :
    0 ≤ ∑ i, (y i - x i) * (k i - m i) := by
  have h : (∑ i, (y i - x i) * (k i - m i)) =
      -(∑ i, (x i-y i)*k i) - ∑ i, (y i - x i)*m i := by
    rw [←Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  linarith only [hm y hy,hk x hx]

theorem normal_variation {γ N : ℝ → Point n} {v d : Point n}
    (hg : HasDerivAt γ v 0) (hn : HasDerivAt N d 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ K ∧ supports K (γ t) (N t)) :
    0 ≤ ∑ i, v i * d i := by
  have ht : Tendsto (fun t => ∑ i, (t⁻¹*(γ t i - γ 0 i)) * (t⁻¹*(N t i - N 0 i)))
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i, v i * d i)) := by
    apply tendsto_finset_sum
    intro i _
    simpa only [zero_add,smul_eq_mul] using
      ((hasDerivAt_pi.mp hg i).tendsto_slope_zero_right.mul
        (hasDerivAt_pi.mp hn i).tendsto_slope_zero_right)
  apply ge_of_tendsto ht
  have hs' := hs.self_of_nhds
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht'
  have hp := supports_mono hs'.1 ht'.1 hs'.2 ht'.2
  convert mul_nonneg (sq_nonneg t⁻¹) hp using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (h : ℝ)

def velocity (u : Point n → ℝ) (x : Point n) := ∑ i, D h i u x • axis h i
def normalD (u : Point n → ℝ) (x N : Point n) := ∑ i, D h i u x * N i

theorem velocity_eq (u : Point n → ℝ) (x : Point n) (i : Fin n) :
    velocity h u x i = h * D h i u x := by
  simp [velocity,axis,Finset.sum_apply,Pi.single_apply,mul_comm]

structure NormalCurve (K : Set (Point n)) (u : Point n → ℝ) (x m : Point n) where
  γ : ℝ → Point n
  N : ℝ → Point n
  d : Point n
  start : γ 0 = x
  normal : N 0 = m
  path : HasDerivAt γ (velocity h u x) 0
  turn : HasDerivAt N d 0
  convex : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ K ∧ supports K (γ t) (N t)
  neumann : ∀ᶠ t in 𝓝 (0:ℝ), normalD h u (γ t) (N t) = 0

theorem gradient_velocity (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) (i : Fin n) :
    fderiv ℝ (D h i u) x (velocity h u x) = z h u x * D h i (z h u) x := by
  rw [velocity,map_sum,D_radial h i hu hz,radial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul]
  change D h j u x * D h j (D h i u) x = z h u x * (D h i (D h j u) x * (D h j u x / z h u x))
  rw [D_comm h j i hu]
  field_simp
  ring

theorem normal_identity {m : Point n} (C : NormalCurve h K u x m)
    (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) :
    z h u x * normalD h (z h u) x m + ∑ i, D h i u x * C.d i = 0 := by
  have hd (i : Fin n) : HasDerivAt (fun t => D h i u (C.γ t))
      (z h u x * D h i (z h u) x) 0 := by
    have hh : HasFDerivAt (D h i u) (fderiv ℝ (D h i u) x) (C.γ 0) := by
      rw [C.start]; exact (D_diff h i hu).hasFDerivAt
    rw [← gradient_velocity h hu hz]
    exact hh.comp_hasDerivAt 0 C.path
  have hd' := HasDerivAt.sum (u := Finset.univ) fun i _ =>
    (hd i).mul (hasDerivAt_pi.mp C.turn i)
  have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0] fun t => ∑ i, D h i u (C.γ t) * C.N t i :=
    C.neumann.mono fun _ hy => hy.symm
  have hz' := (hd'.congr_of_eventuallyEq he).unique (hasDerivAt_const _ (0:ℝ))
  rw [←hz',normalD,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [C.start,C.normal]
  ring

theorem normal_nonpos {m : Point n} (C : NormalCurve h K u x m)
    (hh : 0 < h) (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) :
    normalD h u x m = 0 ∧ normalD h (z h u) x m ≤ 0 := by
  have hn := normal_variation C.path C.turn C.convex
  simp_rw [velocity_eq,mul_assoc] at hn
  rw [← Finset.mul_sum] at hn
  have h₁ := nonneg_of_mul_nonneg_right hn hh
  have h₂ := normal_identity h C hu hz
  refine ⟨by simpa only [C.start,C.normal] using C.neumann.self_of_nhds,?_⟩
  exact nonpos_of_mul_nonpos_right (by linarith only [h₁,h₂] :
    z h u x * normalD h (z h u) x m ≤ 0) hz

end Henrot.Euclid
#print axioms Henrot.Euclid.normal_variation
#print axioms Henrot.Euclid.normal_nonpos
end

/-! The regularized field on a sublevel region. We prove the exact
cutoff derivative and the two boundary traces before using any integral
identity. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology
open scoped ContDiff
variable {n : ℕ} {x : Point n} {u : Point n → ℝ} (h : ℝ) (f : Family)
  (g : Gate) (m : ℕ)

def Y (u : Point n → ℝ) : Vector n :=
  fun i y => g.χ m (z h u y) * X h f u i y

theorem Y_zero (u : Point n → ℝ) :
    ∃ δ > (0:ℝ), ∀ y, z h u y ≤ δ → ∀ i, Y h f g m u i y = 0 := by
  obtain ⟨δ,hd,he⟩ := g.small m
  exact ⟨δ,hd,fun y hy i => by rw [Y,he _ hy,zero_mul]⟩

theorem X_dot (x N : Point n) (u : Point n → ℝ) :
    dot (X h f u) N x =
      U f u (z h u) x * normalD h u x N +
      W f u (z h u) x * normalD h (z h u) x N := by
  unfold dot X normalD
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem Y_dot (x N : Point n) (u : Point n → ℝ) :
    dot (Y h f g m u) N x = g.χ m (z h u x) * dot (X h f u) N x := by
  unfold dot Y
  simp only [mul_assoc,Finset.mul_sum]

theorem exterior {K : Set (Point n)} {N : Point n}
    (C : NormalCurve h K u x N) (hh : 0 < h)
    (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) :
    0 ≤ dot (Y h f g m u) N x := by
  have hn := normal_nonpos h C hh hu hz
  rw [Y_dot,X_dot,hn.1,mul_zero,zero_add]
  exact mul_nonneg (g.mem m _).1 (exterior_flux hz hn.2)

theorem e_normal (hz : 0 < z h u x) : normalD h u x (e h u x) = z h u x := by
  unfold normalD e
  simp only [←mul_div_assoc,←pow_two,←Finset.sum_div]
  change sq h u x / z h u x = _
  rw [←zz]
  field_simp
  exact pow_two _

theorem level (hx : u x = f.a) (hz : 0 < z h u x) :
    dot (Y h f g m u) (e h u x) x =
      g.χ m (z h u x) * flux f.a (z h u x) (tan (f.θ (z h u x)))
        (normalD h (z h u) x (e h u x)) := by
  rw [Y_dot,X_dot,e_normal h hz]
  unfold flux U W tangent Family.slope
  rw [hx,f.trace hz]

theorem radial_corr (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) :
    dot (X h f u) (fun i => D h i (z h u) x) x =
      z h u x * (jet h f u x).radialFlux (z h u x) := by
  rw [X_dot]
  change U f u (z h u) x * mix h u (z h u) x +
      W f u (z h u) x * (∑ i, D h i (z h u) x * D h i (z h u) x) = _
  simp only [←pow_two]
  change U f u (z h u) x * mix h u (z h u) x + W f u (z h u) x * sq h (z h u) x = _
  rw [mix_uz h hu hz,sq_z h hu hz]
  unfold U W G Jet.radialFlux
  simp only [jet]
  ring

theorem div_Y (hu : ContDiffAt ℝ ∞ u x) (hp : (u x,z h u x) ∈ f.interiorDomain) :
    div h (Y h f g m u) x = g.χ m (z h u x) * div h (X h f u) x +
      (z h u x * deriv (g.χ m) (z h u x)) * (jet h f u x).radialFlux (z h u x) := by
  have hv := (z_smooth h hu hp.2).differentiableAt (by simp)
  have hg := ((g.smooth m).differentiable le_rfl (z h u x)).hasDerivAt.comp_hasFDerivAt
    x hv.hasFDerivAt
  have hd : div h (Y h f g m u) x = g.χ m (z h u x) * div h (X h f u) x +
      deriv (g.χ m) (z h u x) * dot (X h f u) (fun i => D h i (z h u) x) x := by
    unfold div Y dot
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [D_mul h i (u := fun y => g.χ m (z h u y)) hg.differentiableAt (field_diff h f hu hp i)]
    have he : D h i (fun y => g.χ m (z h u y)) x =
        deriv (g.χ m) (z h u x) * D h i (z h u) x := by
      change fderiv ℝ (g.χ m ∘ z h u) x _ = _
      rw [hg.fderiv]; rfl
    rw [he]
    ring
  rw [hd,radial_corr h f hu hp.2]
  ring

end Henrot.Euclid
#print axioms Henrot.Euclid.exterior
#print axioms Henrot.Euclid.level
#print axioms Henrot.Euclid.div_Y
end

/-! Local C¹ extension of every component of the gated field across
the level, through regular boundary points and across the critical set. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology
open scoped ContDiff

def Extends {n : ℕ} (K : Set (Point n)) (u : Point n → ℝ) (a : ℝ) (P : Vector n) :=
  ∀ x ∈ K, u x ≤ a → ∀ i, ∃ w : Point n → ℝ, ContDiffAt ℝ 1 w x ∧
    ∀ᶠ y in 𝓝 x, u y ≤ a → P i y = w y

variable {n : ℕ} {u : Point n → ℝ} (h : ℝ) (f : Family)
  (g : Gate) (m : ℕ)

theorem smooth_C : ContDiff ℝ ∞ C := by
  unfold C A angle
  simp only [div_eq_mul_inv]
  have ha := (contDiff_arctan (n := ∞)).add (contDiff_const (c := π*2⁻¹))
  exact ((((contDiff_const.add (contDiff_id.pow 2)).mul ha).add contDiff_id).mul
    contDiff_const).sub (contDiff_id.mul smooth_B)

theorem Y_extends (K : Set (Point n)) (hu : ContDiff ℝ ∞ u) :
    Extends K u f.a (Y h f g m u) := by
  intro x _ hx i
  by_cases hz : 0 < z h u x
  · have hp : (u x,z h u x) ∈ f.Domain := ⟨hx,hz⟩
    obtain ⟨q,hq,he,_⟩ := f.extension hp
    let w := fun y => tan (q (u y,z h u y))
    have hq' : q (u x,z h u x) = f.φ (u x,z h u x) := he.self_of_nhds hp
    have hc : cos (q (u x,z h u x)) ≠ 0 := by
      rw [hq']; exact (cos_pos_of_mem_Ioo (f.φ_range hp)).ne'
    have hv := z_smooth h hu.contDiffAt hz
    have hs := hu.contDiffAt.prodMk hv
    have hqx : ContDiffAt ℝ ∞ (fun y => q (u y,z h u y)) x := hq.comp x hs
    have hw : ContDiffAt ℝ ∞ w x := (contDiffAt_tan (n := ∞) |>.mpr hc).comp x (f := fun y => q (u y,z h u y)) hqx
    have ha := smooth_C.contDiffAt.comp x hw
    have hb := smooth_B.contDiffAt.comp x hw
    have hF : ContDiffAt ℝ ∞ (fun y => F (u y) (z h u y) (w y)) x := by
      unfold F
      simp only [div_eq_mul_inv]
      exact (ha.mul hv).add ((hu.contDiffAt.mul hb).mul contDiffAt_const)
    have hG : ContDiffAt ℝ ∞ (fun y => G (z h u y) (w y)) x := by
      unfold G
      simp only [div_eq_mul_inv]
      exact (hv.neg.mul hb).mul contDiffAt_const
    have h₁ := ((hF.mul (D_smooth h i hu.contDiffAt)).add
      (hG.mul (D_smooth h i hv))).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    have h₂ := (g.smooth m).contDiffAt.comp x (hv.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
    refine ⟨_,h₂.mul h₁,?_⟩
    filter_upwards [hs.continuousAt.preimage_mem_nhds he,
      hv.continuousAt.preimage_mem_nhds (lt_mem_nhds hz)] with y hy hy' hya
    have hw' : w y = tangent f u (z h u) y := congrArg tan (hy ⟨hya,hy'⟩)
    simp only [Y,X,U,W,hw',Function.comp_apply]
  · obtain ⟨δ,hδ,hY⟩ := Y_zero h f g m u
    refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards [(z_cont h hu).continuousAt.preimage_mem_nhds
      (gt_mem_nhds ((le_of_not_gt hz).trans_lt hδ))] with y hy _
    exact hY _ hy.le _

end Henrot.Euclid
#print axioms Henrot.Euclid.Y_extends
end

/-! Uniform radial flux domination up to the critical set. The supporting
line of C in B-coordinates controls both signs without an expansion at
minus infinity. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

theorem abs_C {t T : ℝ} (ht : t ≤ T) : |C t| ≤ A T + |T| * B T := by
  have hB := B_strictMono.monotone ht
  have hc := support_ineq ht
  have hu : |T| * B t ≤ |T| * B T := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  have hl := mul_le_mul_of_nonneg_right (ht.trans (le_abs_self T)) (B_pos t).le
  have hr := mul_le_mul_of_nonneg_right (neg_le_abs T) (B_pos t).le
  rw [abs_le]
  unfold C at hc ⊢
  constructor
  · linarith only [hl,hu,A_pos t,A_pos T]
  · linarith only [hc,hr,hu]

theorem abs_F {t T z : ℝ} (ht : t ≤ T) (hz : 0 ≤ z) (v : ℝ) :
    |F v z t| ≤ (A T + |T| * B T)*z + |v| * B T / 2 := by
  unfold F
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hz,abs_div,abs_mul,abs_of_pos (B_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_C ht) hz)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (B_strictMono.monotone ht) (abs_nonneg _)) (by norm_num))

theorem foliation_bound (m : ℕ) (a T : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ (foliation m a T).Domain) :
    (foliation m a T).slope p ≤ T := by
  let f := foliation m a T
  let i := f.index p
  have hm := strictMonoOn_tan.monotoneOn (f.φ_range hp) (f.arc i i.2) (f.φ_le hp)
  have he : tan (f.θ i) = scaled m T i := tan_arctan _
  have hi : scaled m T i ≤ T := by
    rw [← B_strictMono.le_iff_le,scaled_eq m T i.2]
    exact mul_le_of_le_one_left (B_pos _).le (mask_le _ _)
  exact hm.trans (he.le.trans hi)

namespace Euclid
variable {n : ℕ} {x : Point n} {u : Point n → ℝ} (h : ℝ)

def budget (T : ℝ) (u : Point n → ℝ) (x : Point n) :=
  ((A T + |T| * B T)*z h u x + |u x| * B T / 2)*(1 + hessSq (M h u x)) +
    B T / 2 * hessSq (M h u x)

theorem budget_cont (T : ℝ) (hu : ContDiff ℝ ∞ u) :
    Continuous (budget h T u) := by
  have hc := hu.continuous
  have hz := z_cont h hu
  have hm : Continuous fun y => hessSq (M h u y) := by
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact (continuous_iff_continuousAt.mpr fun _ =>
      (D_smooth h i (D_smooth h j hu.contDiffAt)).continuousAt).pow 2
  unfold budget
  fun_prop

theorem radial_budget (m : ℕ) (a T : ℝ) (ha : u x ≤ a) (hz : 0 < z h u x) :
    |(jet h (foliation m a T) u x).radialFlux (z h u x)| ≤ budget h T u x := by
  let t := tangent (foliation m a T) u (z h u) x
  have ht : t ≤ T := foliation_bound m a T (p := (u x,z h u x)) ⟨ha,hz⟩
  have hF := abs_F ht hz.le (u x)
  have hB := B_strictMono.monotone ht
  have hm := radial_bounds (unit h hz) (M h u x)
  have hs := hm.1.trans hm.2
  have hH : |Hrad (e h u x) (M h u x)| ≤ 1 + hessSq (M h u x) := by
    apply abs_le.mpr
    constructor
    · nlinarith only [hs,sq_nonneg (Hrad (e h u x) (M h u x)+1)]
    · nlinarith only [hs,sq_nonneg (Hrad (e h u x) (M h u x)-1)]
  have hM := (sq_nonneg _).trans hm.1
  unfold Jet.radialFlux budget
  simp only [jet]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg hM,abs_of_nonneg
    (div_nonneg (B_pos t).le (by norm_num : (0:ℝ) ≤ 2))]
  exact add_le_add (mul_le_mul hF hH (abs_nonneg _) ((abs_nonneg _).trans hF))
    (mul_le_mul (div_le_div_of_nonneg_right hB (by norm_num)) hm.2 hM
      (div_nonneg (B_pos T).le (by norm_num)))

end Euclid
end Henrot
#print axioms Henrot.abs_C
#print axioms Henrot.Euclid.radial_budget
end

/-! Regularization cost and flux at a cut. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ} {u : Point n → ℝ} {h a : ℝ}
  {μ σ : Measure (Point n)}

def correction (g : Gate) (h T : ℝ) (u : Point n → ℝ) (m : ℕ) (x : Point n) :=
  |z h u x * deriv (g.χ m) (z h u x)| * budget h T u x

def fluxAt (g : Gate) (h a T : ℝ) (u : Point n → ℝ) (m : ℕ) (x : Point n) :=
  g.χ m (z h u x) * flux a (z h u x) (scaled m T (z h u x))
    (normalD h (z h u) x (e h u x))

end Henrot.Euclid
end

/-! Orientations of the two one-sided traces. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ} {u : Point n → ℝ} {h a : ℝ}
  {μ ν σ : Measure (Point n)}

theorem z_neg (h : ℝ) (u : Point n → ℝ) : z h (fun y => -u y) = z h u := by
  funext y
  unfold z sq
  simp only [D_neg,neg_sq]

theorem e_neg (h : ℝ) (u : Point n → ℝ) (x : Point n) :
    e h (fun y => -u y) x = -e h u x := by
  funext i
  simp only [e,D_neg,z_neg,neg_div,Pi.neg_apply]

theorem lap_neg (h : ℝ) (u : Point n → ℝ) (x : Point n) :
    lap h (fun y => -u y) x = -lap h u x := by
  unfold lap
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : D h i (fun y => -u y) = fun y => - D h i u y :=
    funext fun y => D_neg h i u y
  rw [he,D_neg]

theorem normal_neg (h : ℝ) (u : Point n → ℝ) (x N : Point n) :
    normalD h u x (-N) = -normalD h u x N := by
  simp only [normalD,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

def paired (g : Gate) (h a T : ℝ) (u : Point n → ℝ) (m : ℕ) (x : Point n) :=
  coeff (-T) * fluxAt g h a T u m x +
  coeff T * fluxAt g h (-a) (-T) (fun y => -u y) m x

theorem paired_formula (g : Gate) (h a T : ℝ) (u : Point n → ℝ) (m : ℕ) (x : Point n) :
    paired g h a T u m x = g.χ m (z h u x) *
      (coeff (-T) * flux a (z h u x) (scaled m T (z h u x))
        (normalD h (z h u) x (e h u x)) +
       coeff T * flux (-a) (z h u x) (scaled m (-T) (z h u x))
        (-normalD h (z h u) x (e h u x))) := by
  unfold paired fluxAt
  rw [z_neg,e_neg,normal_neg]
  ring

end Henrot.Euclid
#print axioms Henrot.Euclid.paired_formula
end

/-! Smooth approximation of an open scalar cut. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

theorem switched {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} (hw : Integrable w μ) (hf : Measurable f) :
    Tendsto (fun m => ∫ x, mask m (f x) * w x ∂μ) atTop
      (𝓝 (∫ x in {x | 0 < f x}, w x ∂μ)) := by
  have hm : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  rw [←integral_indicator hm]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖w x‖)
    (fun m => (((mask_smooth m).continuous.measurable.comp hf).aestronglyMeasurable.mul
      hw.aestronglyMeasurable)) hw.norm
  · exact fun m => Eventually.of_forall fun x => by
      rw [Pi.mul_apply, Function.comp_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mask m (f x) from smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (mask_le m _)
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    by_cases h : 0 < f x
    · filter_upwards [mask_full h] with m h'
      rw [Pi.mul_apply,Function.comp_apply,indicator_of_mem (show x ∈ {x | 0 < f x} from h),h',one_mul]
    · apply Eventually.of_forall
      intro m
      dsimp only
      rw [Pi.mul_apply,Function.comp_apply,indicator_of_not_mem (show x ∉ {x | 0 < f x} from h),mask,
        smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h)),zero_mul]

end Henrot
#print axioms Henrot.switched
end

/-! Interior equation on an open neighborhood. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {c a b t : ℝ}
  {σ : ℝ → Measure (Point n)}

theorem local_equation (e : Eigen Ω u c) (hu : ContDiff ℝ ∞ u) {U : Set (Point n)}
    (hU : U ⊆ Ω) :
    ∀ᵐ x ∂volume.restrict U, Euclid.lap (1/√c) u =ᶠ[𝓝 x] fun y => -u y := by
  apply (ae_restrict_of_ae_restrict_of_subset hU)
  filter_upwards [ae_restrict_mem e.domain.2.1.measurableSet] with x hx
  filter_upwards [e.domain.2.1.mem_nhds hx] with y hy
  exact Euclid.pointwise e hu hy

end Henrot
#print axioms Henrot.local_equation
end

/-! The smooth comparison provides trial spaces with controlled C¹
representatives, so an inner approximation requires no identification
of the limiting eigenfunctions. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

variable {n k : ℕ} {Ω U : Set (Point n)} {p : Point n} {r D L : ℝ}
  {f : Point n → ℝ}

structure SmoothTrial (U : Set (Point n)) (k : ℕ) (L : ℝ) where
  value : Parameters k →ₗ[ℝ] (Point n → ℝ)
  smooth : ∀ w, ContDiff ℝ 1 (value w)
  positive : ∀ w, w ≠ 0 → 0 < mass U (value w)
  bound : ∀ w, energy U (gradient (value w)) ≤ L * mass U (value w)

theorem Profile.trial_regular (P : Profile) (hf : ContDiff ℝ 1 f) (w : Parameters k) :
    ContDiff ℝ 1 (P.trial f k w) ∧ gradient (P.trial f k w) = P.trialGrad f w := by
  have h₁ := P.primitive_deriv (mode_smooth w.2).continuous w.1
  have hc : Continuous fun t => mode w.2 (P.τ t) := (mode_smooth w.2).continuous.comp P.tc
  have hs : ContDiff ℝ 1 (P.primitive (mode w.2) w.1) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (h₁ x).differentiableAt,by
      rw [show deriv (P.primitive (mode w.2) w.1) = fun t => mode w.2 (P.τ t) from
        funext fun t => (h₁ t).deriv]
      exact hc⟩
  refine ⟨hs.comp hf,?_⟩
  funext x i
  change fderiv ℝ (P.primitive (mode w.2) w.1 ∘ f) x _ = _
  rw [((h₁ (f x)).comp_hasFDerivAt x (hf.differentiable le_rfl x).hasFDerivAt).fderiv]
  rfl

theorem shrink_energy (ho : IsDomain U) (hr : 0 < r) (hu : r ≤ 1)
    (hs : shrink p r '' Ω ⊆ U) (hf : ContDiff ℝ 1 f) :
    energy Ω (gradient (f ∘ shrink p r)) ≤ (r^n)⁻¹ * energy U (gradient f) := by
  have he (x : Point n) : gradEnergy (f ∘ shrink p r) x =
      r^2 * gradEnergy f (shrink p r x) := by
    unfold gradEnergy
    simp only [shrink_gradient hf,mul_pow,←Finset.mul_sum]
  change (∫ x in Ω, gradEnergy (f ∘ shrink p r) x) ≤ _
  simp_rw [he]
  rw [integral_const_mul]
  have h₁ := shrink_estimate p hr hs
    (Euclid.int_compact ho (gradEnergy_cont hf)) (gradEnergy_nn f)
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => gradEnergy_nn f _)
    (by nlinarith only [hr,hu] : r^2 ≤ 1)).trans h₁

def retained (n : ℕ) (D L r : ℝ) := 1-(1-r)*(r^n)⁻¹*(1+D*L)

theorem retained_mass (ho : IsDomain U) (hΩ : IsDomain Ω) (hs : U ⊆ Ω)
    (hp : p ∈ U) (hr : 0 < r) (hu : r ≤ 1) (hd : 0 ≤ D)
    (hb : ∀ x ∈ Ω, radiusSq p x ≤ D) (hf : ContDiff ℝ 1 f)
    (he : energy U (gradient f) ≤ L * mass U f) :
    retained n D L r * mass U f ≤ mass Ω (f ∘ shrink p r) := by
  have h₁ := shell_mass ho hΩ hs hp hr hu hd hb hf
  have h₂ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (1-r)*(r^n)⁻¹*D from mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hu) (by positivity)) hd)
  unfold retained
  linarith only [h₁,h₂]

def precompose (p : Point n) (r : ℝ) (F : Parameters k →ₗ[ℝ] (Point n → ℝ)) :
    Parameters k →ₗ[ℝ] (Point n → ℝ) where
  toFun w := F w ∘ shrink p r
  map_add' a b := by ext; simp
  map_smul' a b := by ext; simp

theorem inner_comparison (ho : IsDomain U) (hΩ : IsDomain Ω) (hs : U ⊆ Ω)
    (hp : p ∈ U) (hr : 0 < r) (hu : r ≤ 1) (hd : 0 ≤ D)
    (hb : ∀ x ∈ Ω, radiusSq p x ≤ D) (hi : shrink p r '' Ω ⊆ U)
    (t : SmoothTrial U k L) (hl : 0 ≤ L) (ha : 0 < retained n D L r) :
    neumann Ω k ≤ (r^n)⁻¹*L / retained n D L r := by
  have hc := fun w => (t.smooth w).comp (shrink_smooth p r)
  have hm := fun w => retained_mass ho hΩ hs hp hr hu hd hb (t.smooth w) (t.bound w)
  apply upper_from_trial (by positivity) (precompose p r t.value)
    (fun w => gradient (t.value w ∘ shrink p r))
  · exact fun w => restriction_H1 hΩ.2.2.1 ((hc w).differentiable le_rfl)
      ((hc w).continuous_fderiv le_rfl)
  · exact fun w hw => (mul_pos ha (t.positive w hw)).trans_le (hm w)
  intro w
  have he := shrink_energy ho hr hu hi (t.smooth w)
  refine (he.trans (mul_le_mul_of_nonneg_left (t.bound w) (by positivity))).trans ?_
  change _ ≤ (r^n)⁻¹*L / retained n D L r * mass Ω (t.value w ∘ shrink p r)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  convert mul_le_mul_of_nonneg_left (hm w) (show 0 ≤ (r^n)⁻¹*L by positivity) using 1
  ring

end Henrot
#print axioms Henrot.Profile.trial_regular
#print axioms Henrot.inner_comparison
end

/-! A smooth eigenfunction on any nonempty inner domain supplies a
two-dimensional trial for the ambient domain by its given extension.
No spectral existence result for the ambient domain is required. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ} {Ω U : Set (Point n)} {u : Point n → ℝ} {c : ℝ}

def firstFamily (u : Point n → ℝ) : Parameters 1 →ₗ[ℝ] (Point n → ℝ) where
  toFun w x := w.1 + w.2 0 * u x
  map_add' w v := by
    funext x
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' t v := by
    funext x
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem first_mass (e : Eigen U u c) (w : Parameters 1) :
    mass U (firstFamily u w) =
      w.1^2 * (∫ _x in U, (1:ℝ)) + w.2 0 ^ 2 := by
  have h₀ := Euclid.int_compact e.domain (continuous_const (y := (1:ℝ)))
  have h₁ := Euclid.int_compact e.domain e.smooth.continuous
  have h₂ := Euclid.int_compact e.domain (e.smooth.continuous.pow 2)
  have hf (x : Point n) : firstFamily u w x ^ 2 =
      w.1^2*1 + (2*w.1*w.2 0)*u x + (w.2 0)^2 * u x ^ 2 := by
    change (w.1+w.2 0*u x)^2 = _
    ring
  unfold mass
  simp_rw [hf]
  rw [integral_add ((h₀.const_mul _).add'' (h₁.const_mul _)) (h₂.const_mul _),
    integral_add (h₀.const_mul _) (h₁.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,e.centered,e.norm]
  ring

theorem volume_pos (ho : IsDomain U) : 0 < ∫ _x in U, (1:ℝ) := by
  have hi := Euclid.int_compact ho (continuous_const (y := (1:ℝ)))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun _ => zero_le_one)) hi]
  obtain ⟨x,hx⟩ := ho.1
  exact (continuous_const.isOpen_support.inter ho.2.1).measure_pos volume
    ⟨x,show (1:ℝ) ≠ 0 from one_ne_zero,hx⟩

theorem first_available (ho : IsDomain Ω) (hs : U ⊆ Ω) (e : Eigen U u c) :
    (admissibleBounds Ω 1).Nonempty := by
  let C := energy Ω (gradient u)
  have hc : 0 ≤ C := integral_nonneg (gradEnergy_nn u)
  have hm (w : Parameters 1) : w.1^2 * (∫ _x in U, (1:ℝ)) + w.2 0 ^ 2 ≤
      mass Ω (firstFamily u w) := by
    rw [← first_mass e]
    have hf : Continuous (firstFamily u w) :=
      continuous_const.add (continuous_const.mul e.smooth.continuous)
    exact setIntegral_mono_set (Euclid.int_compact ho (hf.pow 2))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hs h)
  refine ⟨C,hc,firstFamily u,fun w x i => w.2 0 * gradient u x i,?_,?_,?_⟩
  · intro w
    exact chain_H1 (F := fun t => w.1+w.2 0*t) (D := fun _ => w.2 0)
      ho.2.2.1 e.smooth (fun t => by
        simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (w.2 0)).const_add w.1))
      continuous_const
  · intro w hw
    have hv := volume_pos e.domain
    apply lt_of_lt_of_le _ (hm w)
    by_cases h : w.1 = 0
    · have h' : w.2 0 ≠ 0 := by
        intro h'
        apply hw
        apply Prod.ext h
        funext i
        rw [Subsingleton.elim i 0]
        exact h'
      exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero h')
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h) hv) (sq_nonneg _)
  · intro w
    have he : energy Ω (fun x i => w.2 0 * gradient u x i) = w.2 0 ^ 2 * C := by
      unfold C energy
      simp only [mul_pow,←Finset.mul_sum,integral_const_mul]
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (volume_pos e.domain).le)).trans (hm w)) hc

end Henrot
#print axioms Henrot.first_available
end

/-! Restriction of weak gradients and convergence of each fixed
quadratic mass under a homothetic inner exhaustion. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ} {Ω V : Set (Point n)} {u : Point n → ℝ}
  {g : Point n → Point n}

theorem IsH1.restrict (hu : IsH1 Ω u g) (hs : V ⊆ Ω) : IsH1 V u g := by
  have hm := Measure.restrict_mono (μ := (volume : Measure (Point n))) hs (le_refl _)
  refine ⟨hu.1.mono_measure hm,fun i => (hu.2.1 i).mono_measure hm,?_⟩
  intro φ hφ i
  have hl (x : Point n) (hx : x ∉ V) : u x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
    have he : fderiv ℝ φ x = 0 := by
      by_contra hn
      exact hx (hφ.2.2 (support_fderiv_subset ℝ hn))
    simp [he]
  have hr (x : Point n) (hx : x ∉ V) : g x i * φ x = 0 := by
    have he : φ x = 0 := by
      by_contra hn
      exact hx (hφ.2.2 (subset_tsupport _ hn))
    rw [he,mul_zero]
  have he := hu.2.2 φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hs⟩ i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hl x (mt (@hs x) hx)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hr x (mt (@hs x) hx))] at he
  exact he

theorem IsH1.square (hu : IsH1 Ω u g) : IntegrableOn (fun x => u x^2) Ω :=
  (memLp_two_iff_integrable_sq hu.1.aestronglyMeasurable).mp hu.1

theorem IsH1.energy_mono (hu : IsH1 Ω u g) (hs : V ⊆ Ω) :
    energy V g ≤ energy Ω g := by
  have he (i : Fin n) : IntegrableOn (fun x => g x i ^ 2) Ω :=
    (memLp_two_iff_integrable_sq (hu.2.1 i).aestronglyMeasurable).mp (hu.2.1 i)
  exact setIntegral_mono_set (integrable_finset_sum _ (fun i _ => he i))
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => hs h)

structure Exhaustion (Ω : Set (Point n)) where
  p : Point n
  center : p ∈ Ω
  r : ℕ → ℝ
  lower : ∀ j, 0 < r j
  upper : ∀ j, r j ≤ 1
  tend : Tendsto r atTop (𝓝 1)
  U : ℕ → Set (Point n)
  domain : ∀ j, IsDomain (U j)
  inside : ∀ j, U j ⊆ Ω
  core : ∀ j, shrink p (r j) '' Ω ⊆ U j

namespace Exhaustion
variable (d : Exhaustion Ω)

theorem center_in (j : ℕ) : d.p ∈ d.U j :=
  d.core j ⟨d.p,d.center,shrink_self _ _⟩

theorem eventually_mem (ho : IsOpen Ω) {x : Point n} (hx : x ∈ Ω) :
    ∀ᶠ j in atTop, x ∈ d.U j := by
  have h : Tendsto (fun j => shrink d.p ((d.r j)⁻¹) x) atTop (𝓝 x) := by
    have ht := (tendsto_const_nhds (x := d.p)).add
      ((d.tend.inv₀ one_ne_zero).smul (tendsto_const_nhds (x := x-d.p)))
    simpa only [shrink,inv_one,one_smul,add_sub_cancel] using ht
  filter_upwards [h.eventually (ho.mem_nhds hx)] with j hj
  apply d.core j
  refine ⟨_,hj,?_⟩
  simp only [shrink,add_sub_cancel_left,smul_inv_smul₀ (d.lower j).ne']
  abel

theorem mass_limit (ho : IsOpen Ω) (hi : IntegrableOn (fun x => u x ^ 2) Ω) :
    Tendsto (fun j => mass (d.U j) u) atTop (𝓝 (mass Ω u)) := by
  let f := fun j => (d.U j).indicator (fun x => u x ^ 2)
  have he (j : ℕ) : mass (d.U j) u = ∫ x in Ω, f j x := by
    unfold f mass
    rw [integral_indicator (d.domain j).2.1.measurableSet,
      Measure.restrict_restrict (d.domain j).2.1.measurableSet,
      inter_eq_left.mpr (d.inside j)]
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖u x ^ 2‖)
    (fun j => (hi.indicator (d.domain j).2.1.measurableSet).aestronglyMeasurable) hi.norm
  · intro j
    exact Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [d.eventually_mem ho hx] with j hj
    exact (indicator_of_mem hj (fun x => u x^2)).symm

end Exhaustion
end Henrot
#print axioms Henrot.IsH1.restrict
#print axioms Henrot.IsH1.energy_mono
#print axioms Henrot.Exhaustion.mass_limit
end

/-! The only upper semicontinuity needed is at index one. Its two
parameters allow a direct determinant argument, avoiding a compactness
theorem for varying Sobolev spaces. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory

def pair (x y : ℝ) : Parameters 1 := (x,fun _ => y)
def form (a b c : ℝ) (w : Parameters 1) :=
  a*w.1^2 + b*w.1*w.2 0 + c*(w.2 0)^2

theorem pair_id (w : Parameters 1) : pair w.1 (w.2 0) = w := by
  refine Prod.ext rfl ?_
  funext i
  change w.2 0 = w.2 i
  rw [Subsingleton.elim i 0]

theorem pair_expansion (w : Parameters 1) :
    w = w.1 • pair 1 0 + w.2 0 • pair 0 1 := by
  conv_lhs => rw [←pair_id w]
  ext i <;> simp [pair]

theorem determinant_positive {a b c : ℝ} (hp : ∀ w, w ≠ 0 → 0 < form a b c w) :
    0 < a ∧ 0 < 4*a*c - b^2 := by
  have ha : 0 < a := by
    have he := hp (pair 1 0) (by simp [pair])
    simpa [form,pair] using he
  have hw : pair (-b) (2*a) ≠ 0 := by
    intro h
    have he : 2*a = 0 := congrArg (fun w : Parameters 1 => w.2 0) h
    linarith
  have hc := hp _ hw
  have h : 0 < a*(4*a*c-b^2) := by
    convert hc using 1
    simp only [form,pair]
    ring
  exact ⟨ha,pos_of_mul_pos_right h ha.le⟩

theorem form_positive {a b c : ℝ} (ha : 0 < a) (hd : 0 < 4*a*c - b^2)
    (w : Parameters 1) (hw : w ≠ 0) : 0 < form a b c w := by
  by_cases h : w.2 0 = 0
  · have h₁ : w.1 ≠ 0 := by
      intro he
      apply hw
      rw [←pair_id w,he,h]
      rfl
    simpa [form,h] using (mul_pos ha (sq_pos_of_ne_zero h₁))
  have he : (2*a*w.1+b*w.2 0)^2 + (4*a*c-b^2)*(w.2 0)^2 = 4*a*form a b c w := by
    unfold form
    ring
  apply pos_of_mul_pos_right (a := 4*a) _ (by positivity)
  rw [←he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))

variable {n : ℕ} {Ω : Set (Point n)}
abbrev LineTrial (n : ℕ) := Parameters 1 →ₗ[ℝ] (Point n → ℝ)

def gramA (Ω : Set (Point n)) (F : LineTrial n) := mass Ω (F (pair 1 0))
def gramC (Ω : Set (Point n)) (F : LineTrial n) := mass Ω (F (pair 0 1))
def gramB (Ω : Set (Point n)) (F : LineTrial n) := mass Ω (F (pair 1 1)) - gramA Ω F - gramC Ω F

theorem gram_formula {F : LineTrial n} {g : Parameters 1 → Point n → Point n}
    (h : ∀ w, IsH1 Ω (F w) (g w)) (w : Parameters 1) :
    mass Ω (F w) = form (gramA Ω F) (gramB Ω F) (gramC Ω F) w := by
  have hv (x : Point n) : F w x = w.1 * F (pair 1 0) x + w.2 0 * F (pair 0 1) x := by
    conv_lhs => rw [pair_expansion w,map_add,map_smul,map_smul]
    rfl
  have hx (x : Point n) : F (pair 1 1) x = F (pair 1 0) x + F (pair 0 1) x := by
    rw [show pair 1 1 = pair 1 0 + pair 0 1 by ext i <;> simp [pair],map_add]
    rfl
  let a := w.1^2 - w.1*w.2 0
  let b := w.1*w.2 0
  let c := (w.2 0)^2 - w.1*w.2 0
  have he (x : Point n) : (F w x)^2 =
      a*(F (pair 1 0) x)^2 + b*(F (pair 1 1) x)^2 + c*(F (pair 0 1) x)^2 := by
    rw [hv,hx]
    unfold a b c
    ring
  have hi := fun v r => (h v).square.const_mul (r:ℝ)
  unfold mass
  simp_rw [he]
  rw [integral_add ((hi _ a).add'' (hi _ b)) (hi _ c),
    integral_add (hi _ a) (hi _ b),integral_const_mul,integral_const_mul,integral_const_mul]
  unfold form gramB gramA gramC mass a b c
  ring


end Henrot
#print axioms Henrot.determinant_positive
#print axioms Henrot.form_positive
#print axioms Henrot.gram_formula
end

noncomputable section
namespace Henrot.Exhaustion
open Real Set Filter Topology MeasureTheory

variable {n : ℕ} {Ω : Set (Point n)} (d : Exhaustion Ω)

theorem mass_fraction (ho : IsOpen Ω) {F : LineTrial n} {g : Parameters 1 → Point n → Point n}
    (h : ∀ w, IsH1 Ω (F w) (g w)) (hp : ∀ w, w ≠ 0 → 0 < mass Ω (F w))
    {q : ℝ} (hq : q < 1) :
    ∀ᶠ j in atTop, ∀ w, w ≠ 0 → q*mass Ω (F w) < mass (d.U j) (F w) := by
  let A := fun j => gramA (d.U j) F - q*gramA Ω F
  let B := fun j => gramB (d.U j) F - q*gramB Ω F
  let C := fun j => gramC (d.U j) F - q*gramC Ω F
  let a := gramA Ω F - q*gramA Ω F
  let b := gramB Ω F - q*gramB Ω F
  let c := gramC Ω F - q*gramC Ω F
  have ha : Tendsto (fun j => gramA (d.U j) F) atTop (𝓝 (gramA Ω F)) :=
    d.mass_limit ho (h _).square
  have hc : Tendsto (fun j => gramC (d.U j) F) atTop (𝓝 (gramC Ω F)) :=
    d.mass_limit ho (h _).square
  have hb : Tendsto (fun j => gramB (d.U j) F) atTop (𝓝 (gramB Ω F)) :=
    (((d.mass_limit ho (h (pair 1 1)).square).sub ha).sub hc)
  have hA : Tendsto A atTop (𝓝 a) := ha.sub_const _
  have hB : Tendsto B atTop (𝓝 b) := hb.sub_const _
  have hC : Tendsto C atTop (𝓝 c) := hc.sub_const _
  have hD := ((hA.const_mul 4).mul hC).sub (hB.pow 2)
  have hm : ∀ w, w ≠ 0 → 0 < form a b c w := by
    intro w hw
    have he : form a b c w = (1-q)*mass Ω (F w) := by
      rw [gram_formula h]
      unfold form a b c
      ring
    rw [he]
    exact mul_pos (sub_pos.mpr hq) (hp w hw)
  have hd := determinant_positive hm
  filter_upwards [hA.eventually (lt_mem_nhds hd.1),hD.eventually (lt_mem_nhds hd.2)] with j hj hj'
  intro w hw
  have hE : mass (d.U j) (F w) - q*mass Ω (F w) = form (A j) (B j) (C j) w := by
    rw [gram_formula (fun w => (h w).restrict (d.inside j)),gram_formula h]
    unfold form A B C
    ring
  exact sub_pos.mp (hE.symm ▸ form_positive hj hj' w hw)

theorem first_lt_of_bound (ho : IsOpen Ω) {c L : ℝ} (hc : c ∈ admissibleBounds Ω 1)
    (hl : c < L) : ∀ᶠ j in atTop, neumann (d.U j) 1 ≤ L := by
  obtain ⟨hc,F,g,h,hp,he⟩ := hc
  have hL := hc.trans_lt hl
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_one hL).mpr hl)
  have hq₀ := (div_nonneg hc hL.le).trans_lt hq
  have h₁ := (div_lt_iff₀ hL).mp hq
  filter_upwards [d.mass_fraction ho h hp hq'] with j hj
  apply upper_from_trial hL.le F g (fun w => (h w).restrict (d.inside j))
  · exact fun w hw => (mul_pos hq₀ (hp w hw)).trans (hj w hw)
  intro w
  apply ((h w).energy_mono (d.inside j)).trans
  apply (he w).trans
  by_cases hw : w = 0
  · rw [hw,map_zero]
    simp [mass]
  · have h₂ := mul_le_mul_of_nonneg_left (hj w hw).le hL.le
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁.le (hp w hw).le]

theorem first_eventual (ho : IsOpen Ω) (hne : (admissibleBounds Ω 1).Nonempty)
    {L : ℝ} (hL : neumann Ω 1 < L) :
    ∀ᶠ j in atTop, neumann (d.U j) 1 ≤ L := by
  obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt hne hL
  exact d.first_lt_of_bound ho hc hc'

end Henrot.Exhaustion
#print axioms Henrot.Exhaustion.mass_fraction
#print axioms Henrot.Exhaustion.first_eventual
end

/-! Passing to arbitrary convex domains. A quantitative shell estimate
and the two-dimensional determinant test replace a black-box spectral
continuity theorem. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} {Ω U : Set (Point n)}

theorem radius_bound (ho : IsDomain Ω) (p : Point n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Ω, radiusSq p x ≤ D := by
  have hc : Continuous (radiusSq p) := by
    unfold radiusSq
    fun_prop
  obtain ⟨C,hC⟩ := ho.2.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  apply le_trans _ (le_max_left _ _)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC x (subset_closure hx)))

theorem retained_limit (d : Exhaustion Ω) (D L : ℝ) :
    Tendsto (fun j => retained n D L (d.r j)) atTop (𝓝 1) := by
  have hr := d.tend
  have hi := (hr.pow n).inv₀ (by simp)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((hr.const_sub 1).mul hi).mul_const (1+D*L))
  simpa only [retained,sub_self,zero_mul,sub_zero] using h

theorem inner_limit (ho : IsDomain Ω) (d : Exhaustion Ω) {k : ℕ} {L : ℝ}
    (hl : 0 ≤ L) (ht : ∀ᶠ j in atTop, Nonempty (SmoothTrial (d.U j) k L)) :
    neumann Ω k ≤ L := by
  obtain ⟨D,hD,hb⟩ := radius_bound ho d.p
  have h₁ := retained_limit d D L
  have h₂ := (((d.tend.pow n).inv₀ (by simp)).mul_const L).div h₁ one_ne_zero
  simp only [one_pow,inv_one,one_mul,div_one] at h₂
  apply ge_of_tendsto h₂
  filter_upwards [h₁.eventually (lt_mem_nhds (zero_lt_one' ℝ)),ht] with j hj ht'
  exact inner_comparison (d.domain j) ho (d.inside j) (d.center_in j)
    (d.lower j) (d.upper j) hD hb (d.core j) ht'.some hl hj

end Henrot
#print axioms Henrot.inner_limit
end

/-! Smooth inner approximations by finite sums of exponentials of
supporting affine functionals. An open convex set containing the
center stays in Ω as soon as it misses the entire frontier of Ω. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {Ω U : Set (Point n)} {p : Point n} {s : ℝ}

abbrev Support (Ω : Set (Point n)) (p : Point n) :=
  {L : Point n →L[ℝ] ℝ // ∀ x ∈ Ω, L (x-p) < 1}

theorem supporting (ho : IsDomain Ω) (hp : p ∈ Ω) {x : Point n} (hx : x ∉ Ω) :
    ∃ L : Support Ω p, L.val (x-p) = 1 := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point ho.2.2.2 ho.2.1 hx
  have h₁ := sub_pos.mpr (hf _ hp)
  let L := (f x - f p)⁻¹ • f
  have h₂ (y : Point n) : L (y-p) = (f y-f p)/(f x-f p) := by
    simp only [L,ContinuousLinearMap.smul_apply,smul_eq_mul,map_sub,div_eq_inv_mul,mul_sub]
  have h₃ : ∀ y ∈ Ω, L (y-p) < 1 := by
    intro y hy
    rw [h₂,div_lt_one h₁]
    exact sub_lt_sub_right (hf y hy) _
  exact ⟨⟨L,h₃⟩,(h₂ _).trans (div_self h₁.ne')⟩

theorem finite_supports (ho : IsDomain Ω) (hp : p ∈ Ω) (hs : s < 1) :
    ∃ S : Finset (Support Ω p), ∀ x ∈ frontier Ω, ∃ L ∈ S, s < L.val (x-p) := by
  let C := fun L : Support Ω p => {x | s < L.val (x-p)}
  have he : ∀ L, IsOpen (C L) := by
    intro L
    exact isOpen_lt continuous_const (L.val.continuous.comp (continuous_id.sub continuous_const))
  have hc : frontier Ω ⊆ ⋃ L, C L := by
    intro x hx
    have hx' : x ∉ Ω := by
      rw [frontier,ho.2.1.interior_eq] at hx
      exact hx.2
    obtain ⟨L,hL⟩ := supporting ho hp hx'
    exact mem_iUnion.mpr ⟨L,hs.trans_eq hL.symm⟩
  have hk : IsCompact (frontier Ω) :=
    ho.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover C he hc
  refine ⟨S,fun x hx => ?_⟩
  obtain ⟨L,hL⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨hL',he'⟩ := mem_iUnion.mp hL
  exact ⟨L,hL',he'⟩

theorem avoids_frontier (ho : IsOpen Ω) (hp : p ∈ Ω) (hU : Convex ℝ U) (h : p ∈ U)
    (ha : ∀ x ∈ frontier Ω, x ∉ U) : U ⊆ Ω := by
  have hc : U ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro x hx
    by_cases he : x ∈ Ω
    · exact Or.inl he
    exact Or.inr (show x ∉ closure Ω from fun hv =>
      ha x ⟨hv,fun hi => he (interior_subset hi)⟩ hx)
  intro x hx
  by_contra he
  have h₁ := (hc hx).resolve_left he
  obtain ⟨y,_,hy,hy'⟩ := hU.isPreconnected Ω (closure Ω)ᶜ ho
    isClosed_closure.isOpen_compl hc ⟨p,h,hp⟩ ⟨x,hx,h₁⟩
  exact hy' (subset_closure hy)

end Henrot
#print axioms Henrot.finite_supports
#print axioms Henrot.avoids_frontier
end

noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {p : Point n} (S : Finset (Support Ω p))

def tilt (p : Point n) (s c : ℝ) (L : Support Ω p) (x : Point n) :=
  c*(L.val (x-p) - s)

def barrier (S : Finset (Support Ω p)) (s c : ℝ) (x : Point n) := ∑ L ∈ S, exp (tilt p s c L x)

theorem tilt_affine (s c : ℝ) (L : Support Ω p) (x y : Point n)
    {a b : ℝ} (h : a+b = 1) :
    tilt p s c L (a • x+b • y) = a*tilt p s c L x + b*tilt p s c L y := by
  simp only [tilt,map_sub,map_add,map_smul,smul_eq_mul]
  linear_combination c*(L.val p + s)*h

theorem barrier_convex (s c : ℝ) : ConvexOn ℝ univ (barrier S s c) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  unfold barrier
  rw [smul_eq_mul,smul_eq_mul,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro L _
  rw [tilt_affine _ _ _ _ _ hab]
  exact convexOn_exp.2 (mem_univ (tilt p s c L x)) (mem_univ (tilt p s c L y)) ha hb hab

theorem barrier_smooth (s c : ℝ) : ContDiff ℝ ∞ (barrier S s c) := by
  apply ContDiff.sum
  intro L _
  exact (contDiff_const.mul
    ((L.val.contDiff.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)).exp

theorem barrier_high {s c : ℝ} (hc : 0 < c) (x : Point n)
    (hx : ∃ L ∈ S, s < L.val (x-p)) : 1 < barrier S s c x := by
  obtain ⟨L,hL,he⟩ := hx
  have h : 0 < tilt p s c L x := mul_pos hc (sub_pos.mpr he)
  exact (one_lt_exp_iff.mpr h).trans_le (Finset.single_le_sum
    (f := fun j => exp (tilt p s c j x)) (fun _ _ => (exp_pos _).le) hL)

def gain (S : Finset (Support Ω p)) (r s : ℝ) := ((S.card:ℝ)+1)/(s-r)

theorem barrier_low {r s : ℝ} (hr : 0 < r) (hs : r < s) {x : Point n} (hx : x ∈ Ω) :
    barrier S s (gain S r s) (shrink p r x) < 1 := by
  let a := (S.card:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have hg : 0 < gain S r s := div_pos ha (sub_pos.mpr hs)
  have h₁ (L : Support Ω p) : tilt p s (gain S r s) L (shrink p r x) ≤ -a := by
    have he : gain S r s * (r-s) = -a := by
      rw [show r-s = -(s-r) by ring,mul_neg,gain,div_mul_cancel₀ _ (sub_pos.mpr hs).ne']
    rw [←he,tilt,shrink,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_of_le_one_right hr.le (L.2 _ hx).le) _) hg.le
  have h₂ : barrier S s (gain S r s) (shrink p r x) ≤ ∑ _L ∈ S, exp (-a) :=
    Finset.sum_le_sum fun L _ => exp_le_exp.mpr (h₁ L)
  apply h₂.trans_lt
  rw [Finset.sum_const,nsmul_eq_mul,exp_neg,←div_eq_mul_inv,div_lt_one (exp_pos a)]
  linarith only [show (S.card:ℝ)+1 = a from rfl,add_one_le_exp a]

end Henrot
#print axioms Henrot.barrier_convex
#print axioms Henrot.barrier_smooth
#print axioms Henrot.barrier_low
end

/-! Regularity of the defining level follows from convexity and
a strictly interior base point. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {Ω : Set (Point n)} {p : Point n} {r : ℝ}

theorem convex_support {F : Point n → ℝ} (hc : ConvexOn ℝ univ F)
    (hd : ContDiff ℝ ∞ F) (x y : Point n) :
    fderiv ℝ F x (y-x) ≤ F y-F x := by
  have hl : HasDerivAt (fun t : ℝ => x+t • (y-x)) (y-x) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).const_add x)
  have he : HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ) • (y-x)) := by
    simp only [zero_smul,add_zero]
    exact (hd.differentiable (by simp) x).hasFDerivAt
  have h := (he.comp_hasDerivAt 0 hl).tendsto_slope_zero_right
  apply le_of_tendsto h
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [h₀,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with t ht ht'
  simp only [zero_add,Function.comp_apply,zero_smul,add_zero,smul_eq_mul]
  rw [← div_eq_inv_mul,div_le_iff₀ ht]
  have h₁ := hc.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht'.le)
    ht.le (sub_add_cancel 1 t)
  rw [sub_smul,one_smul,smul_eq_mul,smul_eq_mul] at h₁
  rw [show x+t • (y-x) = x-t • x+t • y by rw [smul_sub]; abel]
  linarith only [h₁]

structure Rounded (U : Set (Point n)) where
  F : Point n → ℝ
  smooth : ContDiff ℝ ∞ F
  convex : ConvexOn ℝ univ F
  set : U = {x | F x < 1}
  domain : IsDomain U

namespace Rounded
variable {U : Set (Point n)} (b : Rounded U)

theorem level {x : Point n} (hx : x ∈ frontier U) : b.F x = 1 := by
  have h₁ : U ⊆ {x | b.F x ≤ 1} := by
    intro y hy
    rw [b.set] at hy
    exact (show b.F y < 1 from hy).le
  have h₂ : closure U ⊆ {x | b.F x ≤ 1} :=
    closure_minimal h₁ (isClosed_le b.smooth.continuous continuous_const)
  apply le_antisymm (h₂ (frontier_subset_closure hx))
  apply le_of_not_gt
  intro h
  exact hx.2 ((b.domain.2.1.interior_eq).symm ▸
    (show x ∈ U by rw [b.set]; exact h))

theorem inward {x : Point n} (hx : x ∈ frontier U) {y : Point n} (hy : y ∈ U) :
    fderiv ℝ b.F x (y-x) < 0 := by
  have h := convex_support b.convex b.smooth x y
  rw [b.level hx] at h
  rw [b.set] at hy
  exact h.trans_lt (sub_neg.mpr hy)

theorem regular {x : Point n} (hx : x ∈ frontier U) : fderiv ℝ b.F x ≠ 0 := by
  obtain ⟨y,hy⟩ := b.domain.1
  intro h
  have h₁ := b.inward hx hy
  rw [h] at h₁
  exact lt_irrefl (0:ℝ) h₁

end Rounded

theorem rounded_inside (ho : IsDomain Ω) (hp : p ∈ Ω) (hr : 0 < r) (hu : r < 1) :
    ∃ U : Set (Point n), Nonempty (Rounded U) ∧ shrink p r '' Ω ⊆ U ∧ U ⊆ Ω := by
  obtain ⟨s,hs,hs'⟩ := exists_between hu
  obtain ⟨S,hS⟩ := finite_supports ho hp hs'
  let c := gain S r s
  let F := barrier S s c
  let U := {x | F x < 1}
  have hc : 0 < c := div_pos (by positivity) (sub_pos.mpr hs)
  have hconv : Convex ℝ U := by
    simpa only [mem_univ,true_and] using (barrier_convex S s c).convex_lt 1
  have hin : shrink p r '' Ω ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact barrier_low S hr hs hx
  have hp' : p ∈ U := hin ⟨p,hp,shrink_self _ _⟩
  have hout : U ⊆ Ω := avoids_frontier ho.2.1 hp hconv hp' (fun x hx hu' =>
    not_le.mpr (barrier_high S hc x (hS x hx)) (show F x < 1 from hu').le)
  have hU : IsDomain U := ⟨⟨p,hp'⟩,isOpen_lt (barrier_smooth S s c).continuous
    continuous_const,ho.2.2.1.subset hout,hconv⟩
  exact ⟨U,⟨⟨F,barrier_smooth S s c,barrier_convex S s c,rfl,hU⟩⟩,hin,hout⟩

end Henrot
#print axioms Henrot.Rounded.regular
#print axioms Henrot.rounded_inside
end

/-! Exhaustion by smooth convex sublevels. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)}

theorem rounded_exhaustion (ho : IsDomain Ω) :
    ∃ d : Exhaustion Ω, ∀ j, Nonempty (Rounded (d.U j)) := by
  obtain ⟨p,hp⟩ := ho.1
  let r := fun j : ℕ => 1 - 1/((j:ℝ)+2)
  have h₁ (j : ℕ) : 0 < r j := sub_pos.mpr
    ((div_lt_one (by positivity : 0 < (j:ℝ)+2)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) j)]))
  have h₂ (j : ℕ) : r j < 1 := sub_lt_self _ (by positivity)
  have h₃ : Tendsto r atTop (𝓝 1) := by
    have ht : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop := by
      apply tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      exact tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
    simpa only [r,sub_zero] using h
  choose U hU hin hout using fun j => rounded_inside ho hp (h₁ j) (h₂ j)
  exact ⟨⟨p,hp,r,h₁,fun j => (h₂ j).le,h₃,U,fun j => (hU j).some.domain,hout,hin⟩,hU⟩

end Henrot
#print axioms Henrot.rounded_exhaustion
end

/-! Tangent curves by a two-variable inverse theorem. Input is a
regular defining equation and a vector annihilated by its differential.
The curve is required to stay on the defining level only locally. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff
variable {n : ℕ} {F : Point n → ℝ} {x v w : Point n}

def plane (x v w : Point n) (q : ℝ × ℝ) := x + q.1 • v + q.2 • w
def graphMap (F : Point n → ℝ) (x v w : Point n) (q : ℝ × ℝ) := (q.1,F (plane x v w q))

theorem plane_zero (x v w : Point n) : plane x v w 0 = x := by simp [plane]
theorem graph_zero (F : Point n → ℝ) (x v w : Point n) : graphMap F x v w 0 = (0,F x) := by
  rw [graphMap,plane_zero]; rfl

theorem plane_smooth (x v w : Point n) : ContDiff ℝ ∞ (plane x v w) :=
  (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)

theorem graph_smooth (hF : ContDiff ℝ ∞ F) (x v w : Point n) :
    ContDiff ℝ ∞ (graphMap F x v w) :=
  contDiff_fst.prodMk (hF.comp (plane_smooth x v w))

theorem plane_columns (x v w : Point n) :
    fderiv ℝ (plane x v w) 0 (1,0) = v ∧ fderiv ℝ (plane x v w) 0 (0,1) = w := by
  have h := ((plane_smooth x v w).differentiable (by simp) 0).hasFDerivAt
  have h₁ := h.comp_hasDerivAt (f := fun s : ℝ => (s,(0:ℝ))) (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  have h₂ := h.comp_hasDerivAt (f := fun s : ℝ => ((0:ℝ),s)) (0:ℝ)
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ)))
  constructor
  · apply h₁.unique
    simpa only [Function.comp_def,plane,one_smul,zero_smul,add_zero] using
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  · apply h₂.unique
    simpa only [Function.comp_def,plane,one_smul,zero_smul,add_zero] using
      (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)

theorem graph_columns (hF : ContDiff ℝ ∞ F) (x v w : Point n) :
    fderiv ℝ (graphMap F x v w) 0 (1,0) = (1,fderiv ℝ F x v) ∧
    fderiv ℝ (graphMap F x v w) 0 (0,1) = (0,fderiv ℝ F x w) := by
  have h := ((plane_smooth x v w).differentiable (by simp) 0).hasFDerivAt
  have h₁ : HasFDerivAt F (fderiv ℝ F x) (plane x v w 0) := by
    rw [plane_zero]; exact (hF.differentiable (by simp) _).hasFDerivAt
  have h₂ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).prodMk (h₁.comp _ h)
  change fderiv ℝ (fun q => (q.1,(F ∘ plane x v w) q)) 0 (1,0) = _ ∧
    fderiv ℝ (fun q => (q.1,(F ∘ plane x v w) q)) 0 (0,1) = _
  simp only [h₂.fderiv,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,(plane_columns x v w).1,(plane_columns x v w).2]
  exact ⟨rfl,rfl⟩

theorem tangent_curve (hF : ContDiff ℝ ∞ F) (hv : fderiv ℝ F x v = 0)
    (hw : fderiv ℝ F x w ≠ 0) :
    ∃ γ : ℝ → Point n, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 0, F (γ t) = F x := by
  let G := graphMap F x v w
  have hG : ContDiffAt ℝ ∞ G 0 := (graph_smooth hF x v w).contDiffAt
  have hD := (hG.differentiableAt (by simp)).hasFDerivAt
  have hc := graph_columns hF x v w
  rw [hv] at hc
  obtain ⟨e,he⟩ := pair_equiv hc.1 hc.2 (by simp [hw])
  have hE : HasFDerivAt G (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by rw [he]; exact hD
  obtain ⟨T,hT,h₀,hr,hl⟩ := regular_inverse hG hE
  have ht := (hT.differentiableAt (by simp)).hasFDerivAt
  have h₁ := ht.comp _ hD
  have h₂ : T ∘ G =ᶠ[𝓝 0] id := hl
  have h₃ := (h₁.congr_of_eventuallyEq h₂.symm).fderiv
  have h₄ := congrArg (fun D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => D (1,0)) h₃
  change fderiv ℝ G 0 (1,0) = (1,0) ∧ _ at hc
  change fderiv ℝ id 0 (1,0) = fderiv ℝ T (G 0) (fderiv ℝ G 0 (1,0)) at h₄
  rw [hc.1,fderiv_id] at h₄
  let l := fun s : ℝ => (s,F x)
  have hd : HasDerivAt l (1,0) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hg : G 0 = l 0 := graph_zero F x v w
  rw [hg] at ht h₀ hr h₄
  have hm : HasDerivAt (T ∘ l) (1,0) 0 := by
    have h := ht.comp_hasDerivAt 0 hd
    rwa [←h₄] at h
  have hp : HasFDerivAt (plane x v w) (fderiv ℝ (plane x v w) 0) ((T ∘ l) 0) := by
    rw [Function.comp_apply,h₀]
    exact ((plane_smooth x v w).differentiable (by simp) _).hasFDerivAt
  refine ⟨plane x v w ∘ T ∘ l,by simp only [Function.comp_apply,h₀,plane_zero],?_,?_⟩
  · have h := hp.comp_hasDerivAt 0 hm
    rwa [(plane_columns x v w).1] at h
  · filter_upwards [hd.continuousAt.preimage_mem_nhds hr] with t ht'
    exact congrArg Prod.snd (show G (T (l t)) = l t from ht')

end Henrot
#print axioms Henrot.tangent_curve
end

/-! Construct the curves used in the exterior flux argument directly
from a regular sublevel definition and the classical Neumann trace.
The unnormalized outward normal ∇F is used, with the corresponding
normalization of the exterior surface measure. -/
noncomputable section
namespace Henrot.Rounded
open Real Set Filter Topology Euclid
open scoped ContDiff
variable {n : ℕ} {U : Set (Point n)} {x : Point n} (b : Rounded U)

theorem closure_eq : closure U = {y | b.F y ≤ 1} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_le b.smooth.continuous continuous_const)
    intro y hy
    rw [b.set] at hy
    exact (show b.F y < 1 from hy).le
  intro y hy
  obtain ⟨p,hp⟩ := b.domain.1
  rw [b.set] at hp
  have ht : Tendsto (fun t : ℝ => y+t • (p-y)) (𝓝[>] 0) (𝓝 y) := by
    have hs : Continuous fun t : ℝ => y+t • (p-y) := by fun_prop
    simpa only [ContinuousWithinAt,zero_smul,add_zero] using hs.continuousAt.continuousWithinAt
      (x := 0) (s := Ioi 0)
  apply mem_closure_of_tendsto ht
  have hp' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp',mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with t ht ht'
  rw [b.set]
  change b.F (y+t • (p-y)) < 1
  have h := b.convex.2 (mem_univ y) (mem_univ p) (sub_nonneg.mpr ht'.le)
    ht.le (sub_add_cancel 1 t)
  rw [sub_smul,one_smul,smul_eq_mul,smul_eq_mul] at h
  rw [show y+t • (p-y) = y-t • y+t • p by rw [smul_sub]; abel]
  linarith only [h,mul_le_mul_of_nonneg_left (show b.F y ≤ 1 from hy)
    (sub_nonneg.mpr ht'.le),mul_lt_mul_of_pos_left (show b.F p < 1 from hp) ht]

theorem on_boundary (hx : b.F x = 1) : x ∈ frontier U := by
  rw [frontier,b.domain.2.1.interior_eq,b.closure_eq]
  exact ⟨hx.le,fun h => not_lt.mpr hx.ge (by rw [b.set] at h; exact h)⟩

theorem support (hx : x ∈ frontier U) : supports (closure U) x (gradient b.F x) := by
  intro y hy
  rw [b.closure_eq] at hy
  have h := convex_support b.convex b.smooth x y
  have hm := h.trans (sub_nonpos.mpr ((show b.F y ≤ 1 from hy).trans_eq (b.level hx).symm))
  rw [grad_decomp] at hm
  convert hm using 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem grad_smooth : ContDiff ℝ ∞ (gradient b.F) := by
  apply contDiff_pi.mpr
  intro i
  exact (b.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def Neumann (h : ℝ) (u : Point n → ℝ) : Prop :=
  ∀ x ∈ frontier U, normalD h u x (gradient b.F x) = 0

theorem tangent {h : ℝ} {u : Point n → ℝ} (hn : b.Neumann h u) (hx : x ∈ frontier U) :
    fderiv ℝ b.F x (velocity h u x) = 0 := by
  rw [grad_decomp,←mul_zero h,← hn x hx,normalD,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [velocity_eq]
  ring

theorem curves {h : ℝ} {u : Point n → ℝ} (hn : b.Neumann h u) (hx : x ∈ frontier U) :
    Nonempty (NormalCurve h (closure U) u x (gradient b.F x)) := by
  obtain ⟨p,hp⟩ := b.domain.1
  obtain ⟨γ,hg,hd,hs⟩ := tangent_curve b.smooth (b.tangent hn hx) (b.inward hx hp).ne
  let N := gradient b.F ∘ γ
  have ht : HasDerivAt N (fderiv ℝ (gradient b.F) (γ 0) (velocity h u x)) 0 :=
    (b.grad_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hB : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ frontier U :=
    hs.mono fun _ he => b.on_boundary (he.trans (b.level hx))
  exact ⟨⟨γ,N,_,hg,by simp [N,hg],hd,ht,hB.mono fun _ hy =>
    ⟨frontier_subset_closure hy,b.support hy⟩,hB.mono fun _ hy => hn _ hy⟩⟩

end Henrot.Rounded
#print axioms Henrot.Rounded.curves
end

/-! Exchange of the two active volumes under sign reversal. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory Euclid
open scoped ContDiff
variable {n : ℕ} {U : Set (Point n)} {u : Point n → ℝ}
  {c a : ℝ} {μ σ : Measure (Point n)}

theorem below_neg (hc : 0 < c) (u : Point n → ℝ) (a : ℝ) (U : Set (Point n)) :
    below U (fun y => -u y) c (-a) = above U u c a := by
  unfold below above
  rw [← z_height hc,z_neg,z_height hc]
  simp only [neg_lt_neg_iff]

end Henrot
end
