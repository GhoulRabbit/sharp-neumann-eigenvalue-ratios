import ModesAndTrials
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Matched boundary data and regularized transport of the normal flux. -/
noncomputable section
namespace Henrot
open Real Set

def F (v z t : ℝ) : ℝ := C t * z + v * B t / 2
def G (z t : ℝ) : ℝ := -z * B t / 2
def flux (v z t h : ℝ) : ℝ := F v z t * z + G z t * h
def W (T p q : ℝ) : ℝ := coeff (-T) * C p + coeff T * C q

structure Matches (T b p q : ℝ) : Prop where
  pos : 0 < b
  le : b ≤ 1
  minus : B p = b * B T
  plus : B q = b * B (-T)

theorem has_scaled_tangent (t : ℝ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    ∃! p : ℝ, B p = b * B t := by
  let r := b * B t
  have hr : 0 < r := mul_pos hb (B_pos t)
  have hr' : r ≤ B t := mul_le_of_le_one_left (B_pos t).le hu
  let a := -(1 + 1/r)
  have ha : a < 0 := neg_neg_of_pos (by positivity)
  have h₁ : (1 + a^2) * B a < 1 := by
    linarith only [AB a, mul_neg_of_neg_of_pos ha (A_pos a)]
  have h₂ : 1 < (1 + a^2) * r := by
    dsimp [a]
    field_simp
    nlinarith only [hr, sq_nonneg r, mul_pos (sq_pos_of_pos hr) hr]
  have h₃ : B a < r :=
    lt_of_mul_lt_mul_left (h₁.trans h₂) (by positivity)
  have ha' : a ≤ t := (B_strictMono.lt_iff_lt.mp (h₃.trans_le hr')).le
  have hcont : Continuous B := continuous_iff_continuousAt.mpr fun x => (derivB x).continuousAt
  obtain ⟨p,_,hp⟩ := intermediate_value_Icc ha' hcont.continuousOn
    (show r ∈ Icc (B a) (B t) from ⟨h₃.le,hr'⟩)
  exact ⟨p,hp,fun _ hy => B_strictMono.injective (hy.trans hp.symm)⟩

theorem matches_exist (T : ℝ) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    ∃ p q, Matches T b p q := by
  obtain ⟨p,hp,_⟩ := has_scaled_tangent T hb hu
  obtain ⟨q,hq,_⟩ := has_scaled_tangent (-T) hb hu
  exact ⟨p,q,hb,hu,hp,hq⟩

variable {T b p q : ℝ}

theorem Matches.bounds (h : Matches T b p q) : p ≤ T ∧ q ≤ -T := by
  constructor
  · apply B_strictMono.le_iff_le.mp
    rw [h.minus]
    exact mul_le_of_le_one_left (B_pos T).le h.le
  · apply B_strictMono.le_iff_le.mp
    rw [h.plus]
    exact mul_le_of_le_one_left (B_pos _).le h.le

theorem Matches.balance (h : Matches T b p q) :
    coeff (-T) * B p = coeff T * B q := by
  unfold coeff
  rw [h.minus,h.plus]
  ring

theorem Matches.flux_eq (m : Matches T b p q) (x z h : ℝ) :
    coeff (-T) * flux x z p h + coeff T * flux (-x) z q (-h) = z^2 * W T p q := by
  unfold flux F G W
  linear_combination ((x - h) * z / 2) * m.balance

theorem Matches.W_pos (h : Matches T b p q) : 0 < W T p q := by
  have hsum : p + q ≤ 0 := by linarith only [h.bounds.1, h.bounds.2]
  have hd := mul_nonpos_of_nonpos_of_nonneg hsum
    (mul_pos (coeff_pos T) (B_pos q)).le
  unfold W C
  have h₁ := mul_pos (coeff_pos (-T)) (A_pos p)
  have h₂ := mul_pos (coeff_pos T) (A_pos q)
  linarith only [h₁,h₂,hd,congrArg (fun y : ℝ => p * y) h.balance]

theorem support_ineq {x y : ℝ} (h : x ≤ y) :
    C x + y * B x ≤ C y + y * B y := by
  let f := fun s => C s + y * B s
  have hd (s : ℝ) : HasDerivAt f ((y - s) * dB s) s := by
    unfold f
    convert (derivC s).add ((derivB s).const_mul y) using 1
    ring
  have hd' : Differentiable ℝ f := fun s => (hd s).differentiableAt
  have hm : MonotoneOn f (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hd'.continuous.continuousOn
      hd'.differentiableOn
    intro s hs
    rw [(hd s).deriv]
    have hz : s ∈ Icc x y := interior_subset hs
    exact mul_nonneg (sub_nonneg.mpr hz.2) (dB_pos s).le
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem Matches.W_mono {b' p' q' : ℝ} (h : Matches T b p q)
    (h' : Matches T b' p' q') (hb : b ≤ b') : W T p q ≤ W T p' q' := by
  have hp : p ≤ p' := by
    apply B_strictMono.le_iff_le.mp
    rw [h.minus,h'.minus]
    exact mul_le_mul_of_nonneg_right hb (B_pos _).le
  have hq : q ≤ q' := by
    apply B_strictMono.le_iff_le.mp
    rw [h.plus,h'.plus]
    exact mul_le_mul_of_nonneg_right hb (B_pos _).le
  have hsum : p' + q' ≤ 0 := by linarith only [h'.bounds.1,h'.bounds.2]
  have hm := mul_nonpos_of_nonpos_of_nonneg hsum
    (mul_nonneg (coeff_pos T).le (sub_nonneg.mpr (B_strictMono.monotone hq)))
  have hl := mul_le_mul_of_nonneg_left (support_ineq hp) (coeff_pos (-T)).le
  have hr := mul_le_mul_of_nonneg_left (support_ineq hq) (coeff_pos T).le
  unfold W
  linarith only [hm,hl,hr,congrArg (fun y : ℝ => p' * y) h.balance,
    congrArg (fun y : ℝ => p' * y) h'.balance]

theorem full_data (T : ℝ) : Matches T 1 T (-T) :=
  ⟨zero_lt_one,le_rfl,by ring,by ring⟩

theorem W_full (T : ℝ) : W T T (-T) = 1 := by
  unfold W C
  linear_combination calibration T - T * (full_data T).balance

theorem Matches.W_le_one (h : Matches T b p q) : W T p q ≤ 1 :=
  (h.W_mono (full_data T) h.le).trans_eq (W_full T)

theorem Matches.exact (h : Matches T 1 p q) (x z d : ℝ) :
    coeff (-T) * flux x z p d + coeff T * flux (-x) z q (-d) = z^2 := by
  have hp : p = T := B_strictMono.injective (by rw [h.minus,one_mul])
  have hq : q = -T := B_strictMono.injective (by rw [h.plus,one_mul])
  rw [h.flux_eq,hp,hq,W_full,mul_one]

theorem angle_of_level {r : ℝ} (hr : 0 < r) (hs : r < π) :
    angle (tan (r - π / 2)) = r := by
  unfold angle
  rw [arctan_tan (by linarith) (by linarith)]
  ring

theorem contact {r : ℝ} (hr : 0 < r) (hs : r < π) :
    ∃ t, coeff (-t) * Y r + coeff t * (1 - Y r) = omega r := by
  refine ⟨tan (r-π/2), ?_⟩
  simpa only [angle_of_level hr hs] using tangent (tan (r-π/2))

end Henrot
#print axioms Henrot.matches_exist
#print axioms Henrot.Matches.W_pos
#print axioms Henrot.Matches.W_mono
#print axioms Henrot.Matches.exact
#print axioms Henrot.contact
end

/-! Directional derivatives, the scalar divergence identity and the two remainders. -/
noncomputable section
namespace Henrot
open Real

def Fdot (v z t dv dz dt : ℝ) : ℝ :=
  C t * dz + dv * B t / 2 + (v/2 - t*z) * dB t * dt

def Gdot (z t dz dt : ℝ) : ℝ :=
  -(dz * B t + z * dB t * dt) / 2

theorem field_derivatives {v z t : ℝ → ℝ} {x dv dz dt : ℝ}
    (hv : HasDerivAt v dv x) (hz : HasDerivAt z dz x) (ht : HasDerivAt t dt x) :
    HasDerivAt (fun s => F (v s) (z s) (t s)) (Fdot (v x) (z x) (t x) dv dz dt) x ∧
    HasDerivAt (fun s => G (z s) (t s)) (Gdot (z x) (t x) dz dt) x := by
  have hb := (derivB (t x)).comp x ht
  have hc := (derivC (t x)).comp x ht
  constructor
  · unfold F Fdot
    convert! ((hc.fun_mul hz).fun_add ((hv.fun_mul hb).div_const 2)) using 1
    simp only [Function.comp_apply]
    ring
  · unfold G Gdot
    convert! ((hz.fun_neg.fun_mul hb).div_const 2) using 1
    simp only [Function.comp_apply]
    ring

theorem angle_derivative {f : ℝ → ℝ} {s a : ℝ} (hf : HasDerivAt f a s)
    (hc : cos (f s) ≠ 0) :
    HasDerivAt (fun x => tan (f x)) ((1 + (tan (f s))^2) * a) s := by
  have h : 1 + tan (f s)^2 = 1 / cos (f s)^2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    exact cos_sq_add_sin_sq _
  rw [h]
  exact (hasDerivAt_tan hc).comp s hf

theorem tangent_characteristic {v z t av az : ℝ}
    (hc : z * av + (v - 2*z*t) * az = 1) (hs : 0 ≤ az) :
    z * ((1+t^2)*av) + (v - 2*z*t) * ((1+t^2)*az) = 1+t^2 ∧
      0 ≤ (1+t^2)*az := by
  constructor
  · linear_combination (1+t^2) * hc
  · positivity

/-- M is the squared length of ∇z. The last two arguments are L v, L z. -/
def divX (v z t tv tz H M Lv Lz : ℝ) : ℝ :=
  z^2 * Fdot v z t 1 0 tv + z*H * (Fdot v z t 0 1 tz + Gdot z t 0 tv) +
  M * Gdot z t 1 tz + F v z t * Lv + G z t * Lz

def excess (v H K M : ℝ) : ℝ := (H+v)^2 + (K-M)

/-- The exact product-rule computation, before signs are used.
K is the squared Hessian norm and R the weighted Ricci term. -/
theorem divergence_identity {v z t tv tz H M K R Lv Lz : ℝ}
    (he : Lv = -v) (hb : z * (Lz+z) = K-M+R)
    (hc : z * tv + (v - 2*z*t) * tz = 1+t^2) :
    divX v z t tv tz H M Lv Lz + (B t/4) * excess v H K M
      + ((B t + 2*z*dB t*tz)/4) * (H-v+2*z*t)^2
      + (B t/4) * (K-M+2*R)
      + ((B t + z*dB t*tz)/2) * (M-H^2) = z^2 := by
  rw [he]
  unfold divX Fdot Gdot F G C excess
  linear_combination z^2 * AB t - z*(H-v+2*z*t)/2 * AB' t -
    z*(H-v+2*z*t)*dB t/2 * hc - B t/2 * hb

theorem divergence_bound {v z t tv tz H M K R Lv Lz : ℝ}
    (hz : 0 < z) (he : Lv = -v) (hb : z * (Lz+z) = K-M+R)
    (hc : z * tv + (v - 2*z*t) * tz = 1+t^2) (ht : 0 ≤ tz)
    (hm : H^2 ≤ M) (hk : M ≤ K) (hr : 0 ≤ R) :
    divX v z t tv tz H M Lv Lz ≤ z^2 - (B t/4) * excess v H K M ∧
    0 ≤ (B t/4) * excess v H K M := by
  have h₀ := sub_nonneg.mpr hm
  have h₁ := sub_nonneg.mpr hk
  have h₂ := B_pos t
  have h₃ := dB_pos t
  constructor
  · rw [le_sub_iff_add_le]
    have hi := divergence_identity (H := H) he hb hc
    have ha : 0 ≤ ((B t + 2*z*dB t*tz)/4) * (H-v+2*z*t)^2 := by positivity
    have hb' : 0 ≤ (B t/4) * (K-M+2*R) := by positivity
    have hc' : 0 ≤ ((B t + z*dB t*tz)/2) * (M-H^2) := by positivity
    linarith only [hi,ha,hb',hc']
  · unfold excess
    positivity

theorem exterior_flux {z t d : ℝ} (hz : 0 < z) (hd : d ≤ 0) : 0 ≤ G z t * d := by
  apply mul_nonneg_of_nonpos_of_nonpos _ hd
  unfold G
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (B_pos t).le) (by norm_num)

/-- The weak RCD calculation needs only the Cauchy inequality for the mixed term. -/
theorem weak_bound {v z t tv tz J M : ℝ}
    (hz : 0 < z) (hc : z * tv + (v - 2*z*t) * tz = 1+t^2)
    (ht : 0 ≤ tz) (hj : J^2 ≤ z^2 * M) :
    z^2 * Fdot v z t 1 0 tv - v * F v z t - z * G z t +
      (Fdot v z t 0 1 tz + Gdot z t 0 tv)*J + Gdot z t 1 tz * M ≤ z^2 := by
  have hm : (J/z)^2 ≤ M := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hz),mul_comm M]
    exact hj
  have hb : z * (-z+z) = M-M+(0:ℝ) := by ring
  have h := divergence_bound hz rfl hb hc ht hm le_rfl le_rfl
  have h' := h.1.trans (sub_le_self _ h.2)
  unfold divX at h'
  rw [mul_div_cancel₀ _ hz.ne'] at h'
  convert h' using 1
  ring


section Matrix
variable {ι : Type} [Fintype ι]
def radial (e : ι → ℝ) (M : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, M i j * e j
def Hrad (e : ι → ℝ) (M : ι → ι → ℝ) : ℝ := ∑ i, radial e M i * e i
def gradSq (e : ι → ℝ) (M : ι → ι → ℝ) : ℝ := ∑ i, (radial e M i)^2
def hessSq (M : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, (M i j)^2

theorem radial_bounds {e : ι → ℝ} (he : ∑ i, (e i)^2 = 1) (M : ι → ι → ℝ) :
    (Hrad e M)^2 ≤ gradSq e M ∧ gradSq e M ≤ hessSq M := by
  constructor
  · have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (radial e M) e
    rw [he,mul_one] at h
    exact h
  · unfold gradSq hessSq
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) e
    rw [he,mul_one] at h
    exact h

theorem matrix_divergence {e : ι → ℝ} (M : ι → ι → ℝ)
    {v z t tv tz R Lv Lz : ℝ} (hu : ∑ i, (e i)^2 = 1)
    (hz : 0 < z) (he : Lv = -v)
    (hb : z * (Lz+z) = hessSq M - gradSq e M + R)
    (hc : z * tv + (v - 2*z*t) * tz = 1+t^2) (ht : 0 ≤ tz) (hr : 0 ≤ R) :
    divX v z t tv tz (Hrad e M) (gradSq e M) Lv Lz ≤
      z^2 - (B t/4) * excess v (Hrad e M) (hessSq M) (gradSq e M) ∧
    0 ≤ (B t/4) * excess v (Hrad e M) (hessSq M) (gradSq e M) :=
  divergence_bound hz he hb hc ht (radial_bounds hu M).1 (radial_bounds hu M).2 hr
end Matrix

end Henrot
#print axioms Henrot.matrix_divergence
#print axioms Henrot.field_derivatives
#print axioms Henrot.divergence_identity
#print axioms Henrot.divergence_bound
#print axioms Henrot.weak_bound
end

/-! Gates, weighted convergence and the local jet. -/
noncomputable section
namespace Henrot
open MeasureTheory Filter
open scoped Topology

structure Gate where
  χ : ℕ → ℝ → ℝ
  C : ℝ
  nonneg : 0 ≤ C
  mem : ∀ n s, 0 ≤ χ n s ∧ χ n s ≤ 1
  smooth : ∀ n, ContDiff ℝ 1 (χ n)
  small : ∀ n, ∃ δ > (0:ℝ), ∀ x ≤ δ, χ n x = 0
  slope : ∀ n s, |s * deriv (χ n) s| ≤ C
  limit : ∀ s > (0:ℝ), ∀ᶠ n in atTop, χ n s = 1 ∧ deriv (χ n) s = 0

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {z f : X → ℝ}

theorem bounded_weight_limit {a : ℕ → X → ℝ} {c b : ℝ}
    (hf : Integrable f μ) (hm : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : ∀ n x, |a n x| ≤ b)
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, a n x = c) :
    Tendsto (fun n => ∫ x, a n x * f x ∂μ) atTop (𝓝 (c * ∫ x, f x ∂μ)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun x => b * ‖f x‖)
    (fun n => (hm n).mul hf.1) (hf.norm.const_mul b)
  · exact fun n => Eventually.of_forall fun x => by
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
  · filter_upwards [he] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun n hn => by simp only [Pi.mul_apply,hn])

namespace Gate
variable (g : Gate)
theorem absolute (n : ℕ) (s : ℝ) : |g.χ n s| ≤ 1 := by
  rw [abs_of_nonneg (g.mem n s).1]
  exact (g.mem n s).2

theorem weighted_integrable (n : ℕ) (hz : Measurable z) (hf : Integrable f μ) :
    Integrable (fun x => g.χ n (z x) * f x) μ :=
  hf.bdd_mul ((g.smooth n).continuous.measurable.comp hz).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun _ => g.absolute n _)

theorem weighted_limit (hz : Measurable z) (hp : ∀ᵐ x ∂μ, 0 < z x) (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, g.χ n (z x) * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h := bounded_weight_limit (a := fun n x => g.χ n (z x)) (c := 1) hf
    (fun n => ((g.smooth n).continuous.measurable.comp hz).aestronglyMeasurable)
    (fun n _ => g.absolute n _) (hp.mono fun x hx => (g.limit _ hx).mono fun _ hn => hn.1)
  rwa [one_mul] at h

theorem error_limit (hz : Measurable z) (hp : ∀ᵐ x ∂μ, 0 < z x) (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, (z x * deriv (g.χ n) (z x)) * f x ∂μ) atTop (𝓝 0) := by
  have h := bounded_weight_limit (a := fun n x => z x * deriv (g.χ n) (z x)) (c := 0) hf
    (fun n => (hz.mul (((g.smooth n).continuous_deriv le_rfl).measurable.comp hz)).aestronglyMeasurable)
    (fun n _ => g.slope n _) (hp.mono fun x hx =>
       (g.limit _ hx).mono fun _ hn => by simp only [hn.2,mul_zero])
  rwa [zero_mul] at h
end Gate

/-- Values and partial derivatives of a characteristic field at a regular point. -/
structure Jet (n : ℕ) where
  v : ℝ
  t : ℝ
  tv : ℝ
  tz : ℝ
  e : Fin n → ℝ
  M : Fin n → Fin n → ℝ
  R : ℝ
  Lv : ℝ
  Lz : ℝ

namespace Jet
variable {n : ℕ} (j : Jet n) (s : ℝ)
structure Compatible : Prop where
  unit : ∑ i, (j.e i)^2 = 1
  height : 0 < s
  eigen : j.Lv = -j.v
  bochner : s * (j.Lz + s) = hessSq j.M - gradSq j.e j.M + j.R
  characteristic : s * j.tv + (j.v - 2*s*j.t)*j.tz = 1+j.t^2
  monotone : 0 ≤ j.tz
  curvature : 0 ≤ j.R

def divergence := divX j.v s j.t j.tv j.tz (Hrad j.e j.M) (gradSq j.e j.M) j.Lv j.Lz
def remainder := (B j.t/4) * excess j.v (Hrad j.e j.M) (hessSq j.M) (gradSq j.e j.M)
def radialFlux := F j.v s j.t * Hrad j.e j.M - (B j.t/2) * gradSq j.e j.M

theorem estimate (h : j.Compatible s) :
    j.divergence s ≤ s^2 - j.remainder ∧ 0 ≤ j.remainder :=
  matrix_divergence j.M h.unit h.height h.eigen h.bochner h.characteristic h.monotone h.curvature
end Jet

end Henrot
#print axioms Henrot.Gate.weighted_limit
#print axioms Henrot.Jet.estimate
end

/-! Contact angle for the tangent bound. -/
noncomputable section
namespace Henrot
open MeasureTheory Filter Real
open scoped Topology

def contactT (y : ℝ) := tan (T y - π / 2)

end Henrot
end

/-! Normalized gradient height and the two active volumes. -/
noncomputable section
namespace Henrot
open MeasureTheory Real Set

variable {n : ℕ}

def height (u : Point n → ℝ) (c : ℝ) (x : Point n) : ℝ :=
  √((∑ i, (gradient u x i)^2) / c)

def below (Ω : Set (Point n)) (u : Point n → ℝ) (c x : ℝ) : Measure (Point n) :=
  volume.restrict {a | a ∈ Ω ∧ u a < x ∧ 0 < height u c a}

def above (Ω : Set (Point n)) (u : Point n → ℝ) (c x : ℝ) : Measure (Point n) :=
  volume.restrict {a | a ∈ Ω ∧ x < u a ∧ 0 < height u c a}

end Henrot
end

/-! All partial derivatives below are taken in the normalized orthonormal
frame. In the coordinates of the original domain that frame is h times
the standard basis, with h = 1 / √μ₁. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {x : Point n} {u v : Point n → ℝ} (h : ℝ) (i j : Fin n)

def axis : Point n := h • (Pi.single i 1 : Point n)
def D (u : Point n → ℝ) (x : Point n) := fderiv ℝ u x (axis h i)
def lap (u : Point n → ℝ) (x : Point n) := ∑ i, D h i (D h i u) x
def sq (u : Point n → ℝ) (x : Point n) := ∑ i, (D h i u x)^2
def z (u : Point n → ℝ) (x : Point n) := √(sq h u x)
def M (u : Point n → ℝ) (x : Point n) (i j : Fin n) := D h i (D h j u) x
def e (u : Point n → ℝ) (x : Point n) (i : Fin n) := D h i u x / z h u x

theorem zz (u : Point n → ℝ) (x : Point n) : z h u x ^ 2 = sq h u x :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem z_height {c : ℝ} (hc : 0 < c) (u : Point n → ℝ) :
    z (1/√c) u = height u c := by
  funext y
  unfold z sq D axis height gradient
  simp only [map_smul,smul_eq_mul,mul_pow,div_pow,one_pow,sq_sqrt hc.le]
  rw [← Finset.mul_sum,one_div,div_eq_inv_mul]

theorem unit (hz : 0 < z h u x) : ∑ i, (e h u x i)^2 = 1 := by
  unfold e
  simp only [div_pow,← Finset.sum_div,zz]
  exact div_self (show sq h u x ≠ 0 by rw [← zz]; positivity)

theorem D_congr (he : u =ᶠ[𝓝 x] v) : D h i u x = D h i v x := by
  rw [D,D,he.fderiv_eq]


theorem D_neg (u : Point n → ℝ) (x : Point n) : D h i (fun y => -u y) x = -D h i u x := by
  rw [D,D,fderiv_fun_neg]; rfl

theorem D_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    D h i (fun y => u y + v y) x = D h i u x + D h i v x := by
  rw [D,D,D,fderiv_fun_add hu hv]; rfl

theorem D_mul (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    D h i (fun y => u y * v y) x = u x * D h i v x + v x * D h i u x := by
  rw [D,D,D,fderiv_fun_mul hu hv]; rfl

theorem D_sum {α : Type*} [Fintype α] {g : α → Point n → ℝ}
    (hg : ∀ a, DifferentiableAt ℝ (g a) x) :
    D h i (fun y => ∑ a, g a y) x = ∑ a, D h i (g a) x := by
  unfold D
  rw [fderiv_fun_sum (fun a _ => hg a),sum_apply]

theorem D_sq (hu : DifferentiableAt ℝ u x) :
    D h i (fun y => u y ^ 2) x = 2 * (u x * D h i u x) := by
  simp only [pow_two]
  rw [D_mul h i hu hu]
  ring

theorem D_const (a : ℝ) (x : Point n) : D h i (fun _ => a) x = 0 := by
  rw [D,fderiv_const_apply]; rfl

theorem D_smooth (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (D h i u) x :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem D_diff (hu : ContDiffAt ℝ ∞ u x) : DifferentiableAt ℝ (D h i u) x :=
  (D_smooth h i hu).differentiableAt (by simp)

theorem D2 (hu : ContDiffAt ℝ ∞ u x) :
    D h i (D h j u) x = fderiv ℝ (fderiv ℝ u) x (axis h i) (axis h j) := by
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const (axis h j))]
  simp

theorem D_comm (hu : ContDiffAt ℝ ∞ u x) : D h i (D h j u) x = D h j (D h i u) x := by
  rw [D2 h i j hu,D2 h j i hu]
  exact hu.isSymmSndFDerivAt (by simp) _ _

theorem sq_smooth (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (sq h u) x :=
  ContDiffAt.sum fun i _ => (D_smooth h i hu).pow 2

theorem z_smooth (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) : ContDiffAt ℝ ∞ (z h u) x :=
  (sq_smooth h hu).sqrt (by rw [← zz]; positivity)

theorem z_cont (hu : ContDiff ℝ ∞ u) : Continuous (z h u) :=
  continuous_iff_continuousAt.mpr fun _ => (sq_smooth h hu.contDiffAt).continuousAt.sqrt

theorem D_radial (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) :
    D h i (z h u) x = radial (e h u x) (M h u x) i := by
  have h₁ := D_sq h i ((z_smooth h hu hz).differentiableAt (by simp))
  simp_rw [zz] at h₁
  have h₂ : D h i (sq h u) x = ∑ j, 2 * (D h j u x * M h u x i j) := by
    unfold sq M
    rw [D_sum h i (g := fun j y => (D h j u y)^2) (fun j => (D_diff h j hu).pow 2)]
    exact Finset.sum_congr rfl fun j _ => D_sq h i (D_diff h j hu)
  rw [h₂,← Finset.mul_sum] at h₁
  have h₃ := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h₁
  unfold radial e
  simp only [← mul_div_assoc,← Finset.sum_div]
  apply (eq_div_iff hz.ne').mpr
  rw [mul_comm,←h₃]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Henrot.Euclid
#print axioms Henrot.Euclid.D_comm
#print axioms Henrot.Euclid.z_height
#print axioms Henrot.Euclid.D_radial
end

/-! Recover the pointwise interior equation from the weak eigenfunction
data for a smooth extension. The testing argument is local to the open
set, with no smoothness assumption on its boundary. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff
variable {n : ℕ} {Ω : Set (Point n)} {x : Point n} {u v w : Point n → ℝ}

theorem int_compact (ho : IsDomain Ω) (hv : Continuous v) : IntegrableOn v Ω :=
  (hv.continuousOn.integrableOn_compact ho.2.2.1.isCompact_closure).mono_set subset_closure

theorem separate (ho : IsDomain Ω) (hv : Continuous v) (hx : x ∈ Ω) (hp : 0 < v x) :
    ∃ φ : Point n → ℝ, test Ω φ ∧ 0 < ∫ y in Ω, v y * φ y := by
  have hs := inter_mem (ho.2.1.mem_nhds hx)
    (hv.continuousAt.preimage_mem_nhds (lt_mem_nhds hp))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have h₁ : tsupport b ⊆ Ω ∩ v ⁻¹' Ioi 0 := by rw [b.tsupport_eq]; exact hr'
  have h₂ : test Ω b := ⟨b.contDiff,b.hasCompactSupport,h₁.trans inter_subset_left⟩
  have hc := hv.mul h₂.1.continuous
  refine ⟨b,h₂,?_⟩
  have hn : ∀ y, 0 ≤ v y * b y := by
    intro y
    by_cases h : b y = 0
    · rw [h,mul_zero]
    have hl : 0 < v y := (h₁ (subset_tsupport b h)).2
    exact mul_nonneg hl.le b.nonneg
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn) (int_compact ho hc)]
  apply (hc.isOpen_support.inter ho.2.1).measure_pos volume
  have h₃ : b x = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  exact ⟨x,show v x * b x ≠ 0 from mul_ne_zero hp.ne' (by rw [h₃]; exact one_ne_zero),hx⟩

theorem distribution_zero (ho : IsDomain Ω) (hv : Continuous v)
    (he : ∀ φ, test Ω φ → (∫ y in Ω, v y * φ y) = 0)
    (hx : x ∈ Ω) : v x = 0 := by
  rcases lt_trichotomy (v x) 0 with h|h|h
  · obtain ⟨φ,hφ,hp⟩ := separate ho hv.neg hx (neg_pos.mpr h)
    simp only [Pi.neg_apply,neg_mul,integral_neg,he φ hφ,neg_zero,lt_self_iff_false] at hp
  · exact h
  · obtain ⟨φ,hφ,hp⟩ := separate ho hv hx h
    exact False.elim (hp.ne' (he _ hφ))

variable (h : ℝ) (i : Fin n)

theorem D_cont (hu : ContDiff ℝ ∞ u) : Continuous (D h i u) :=
  continuous_iff_continuousAt.mpr fun _ => (D_smooth h i hu.contDiffAt).continuousAt

theorem D2_cont (hu : ContDiff ℝ ∞ u) : Continuous (D h i (D h i u)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (D_smooth h i (D_smooth h i hu.contDiffAt)).continuousAt

theorem lap_cont (hu : ContDiff ℝ ∞ u) : Continuous (lap h u) :=
  continuous_finsetSum _ fun j _ => D2_cont h j hu

theorem by_parts (hu : ContDiff ℝ ∞ u) (hφ : test Ω v) :
    (∫ y in Ω, D h i u y * D h i v y) = -(∫ y in Ω, D h i (D h i u) y * v y) := by
  have hd : Differentiable ℝ (D h i u) := fun _ => D_diff h i hu.contDiffAt
  have hc : Continuous (fderiv ℝ (D h i u)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((D_smooth h i (hu.contDiffAt (x := y))).fderiv_right
      (m := ∞) (by simp)).continuousAt
  have he := interior_ibp hd hc hφ (axis h i)
  exact he

theorem partial_pairing (hu : ContDiff ℝ ∞ u) (ho : IsDomain Ω) (hφ : test Ω v) :
    (∫ y in Ω, ∑ i, D h i u y * D h i v y) = -(∫ y in Ω, lap h u y * v y) := by
  have h₁ (i : Fin n) := int_compact ho ((D_cont h i hu).fun_mul (D_cont h i hφ.1))
  have h₂ (i : Fin n) := int_compact ho ((D2_cont h i hu).fun_mul hφ.1.continuous)
  unfold lap
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => h₁ i),integral_finsetSum _ (fun i _ => h₂ i),
    ←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by_parts h j hu hφ

variable {c : ℝ}

theorem pointwise (e : Eigen Ω u c) (hu : ContDiff ℝ ∞ u) (hx : x ∈ Ω) :
    lap (1/√c) u x = -u x := by
  let h := 1/√c
  have hl := lap_cont h hu
  apply eq_neg_of_add_eq_zero_left
  apply distribution_zero e.domain (hl.add hu.continuous) _ hx
  intro φ hφ
  have h₁ := e.eig _ _ (restriction_H1 e.domain.2.2.1
    (hφ.1.differentiable (by simp)) (hφ.1.continuous_fderiv (by simp)))
  have h₂ := partial_pairing h hu e.domain hφ
  have h₃ (y : Point n) : (∑ j, D h j u y * D h j φ y) =
      h^2 * ∑ j, gradient u y j * gradient φ y j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [D,axis,gradient,map_smul,smul_eq_mul]
    ring
  simp_rw [h₃] at h₂
  have h₄ : h^2*c = 1 := by
    unfold h
    rw [div_pow,one_pow,sq_sqrt e.pos.le,div_mul_cancel₀ _ e.pos.ne']
  rw [integral_const_mul,h₁,←mul_assoc,h₄,one_mul] at h₂
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (int_compact e.domain (hl.fun_mul hφ.1.continuous))
    (int_compact e.domain (hu.continuous.fun_mul hφ.1.continuous)),h₂,add_neg_cancel]

end Henrot.Euclid
#print axioms Henrot.Euclid.distribution_zero
#print axioms Henrot.Euclid.pointwise
end

/-! Dilation about a fixed interior point and a one-dimensional
radial estimate for C¹ trial functions on a varying convex domain. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff Pointwise

variable {n : ℕ} {Ω U : Set (Point n)} {p : Point n} {r : ℝ}
  {f : Point n → ℝ}

def shrink (p : Point n) (r : ℝ) (x : Point n) := p + r • (x-p)
def gradEnergy (f : Point n → ℝ) (x : Point n) := ∑ i, gradient f x i ^ 2
def radiusSq (p x : Point n) := ∑ i, (x i - p i)^2

theorem shrink_one (p x : Point n) : shrink p 1 x = x := by simp [shrink]
theorem shrink_self (p : Point n) (r : ℝ) : shrink p r p = p := by simp [shrink]

theorem shrink_smooth (p : Point n) (r : ℝ) : ContDiff ℝ 1 (shrink p r) := by
  exact contDiff_const.add ((contDiff_const (c := r)).smul (contDiff_id.sub contDiff_const))

theorem shrink_integral (p : Point n) (Ω : Set (Point n)) (hr : 0 < r) (f : Point n → ℝ) :
    (∫ x in Ω, f (shrink p r x)) = (r^n)⁻¹ * ∫ y in shrink p r '' Ω, f y := by
  let q := p-r • p
  have he : shrink p r = fun x => q + r • x := by
    funext x
    rw [shrink,smul_sub]
    unfold q
    abel
  rw [he, Measure.setIntegral_comp_smul_of_pos volume (fun y => f (q+y)) Ω hr]
  have hm : MeasurableEmbedding (fun y => q+y) :=
    (MeasurableEquiv.addLeft q).measurableEmbedding
  rw [←(measurePreserving_add_left volume q).setIntegral_image_emb hm f]
  change (r ^ Module.finrank ℝ (Fin n → ℝ))⁻¹ • (∫ y in (fun z => q+z) ''
    ((fun x => r • x) '' Ω), f y) = _
  rw [image_image,Module.finrank_pi,Fintype.card_fin,smul_eq_mul]

theorem shrink_gradient (hf : ContDiff ℝ 1 f) (p : Point n) (r : ℝ)
    (x : Point n) (i : Fin n) :
    gradient (f ∘ shrink p r) x i = r * gradient f (shrink p r x) i := by
  have hh := (shrink_smooth p r).differentiable one_ne_zero
  have hs : fderiv ℝ (shrink p r) x = r • ContinuousLinearMap.id ℝ (Point n) := by
    unfold shrink
    rw [fderiv_const_add,fderiv_fun_const_smul (differentiableAt_fun_id.sub_const p)]
    rw [fderiv_sub_const,fderiv_fun_id]
  unfold gradient
  rw [fderiv_comp x (hf.differentiable one_ne_zero _) (hh x),hs,ContinuousLinearMap.comp_apply,
    smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem gradEnergy_cont (hf : ContDiff ℝ 1 f) : Continuous (gradEnergy f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact continuous_finsetSum _ fun _ _ => (h.clm_apply continuous_const).pow 2

theorem gradEnergy_nn (f : Point n → ℝ) (x : Point n) : 0 ≤ gradEnergy f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem grad_decomp (f : Point n → ℝ) (y w : Point n) :
    fderiv ℝ f y w = ∑ i, gradient f y i * w i := by
  conv_lhs => rw [←Finset.univ_sum_single w,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (Pi.single i (w i) : Point n) = w i • (Pi.single i 1 : Point n) := by
    ext j
    simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  rw [he,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem grad_direction {D : ℝ} (hf : ContDiff ℝ 1 f) {p x : Point n}
    (hd : radiusSq p x ≤ D) (t : ℝ) :
    deriv (fun s => f (shrink p s x)^2) t ≤
      f (shrink p t x)^2 + D * gradEnergy f (shrink p t x) := by
  have h : HasDerivAt (fun s => shrink p s x) (x-p) t := by
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (x-p)).const_add p)
  have h₁ := ((hf.differentiable one_ne_zero (shrink p t x)).hasFDerivAt.comp_hasDerivAt t h).fun_pow 2
  change deriv (fun s => (f ∘ fun s => shrink p s x) s ^ 2) t ≤ _
  rw [h₁.deriv,grad_decomp]
  let y := shrink p t x
  let A := ∑ i, gradient f y i * (x-p) i
  have h₂ : A^2 ≤ gradEnergy f y * D :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (gradient f y) (x-p)).trans
      (mul_le_mul_of_nonneg_left hd (gradEnergy_nn f y))
  simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,Function.comp_apply]
  change (2:ℝ)*f y*A ≤ f y^2+D*gradEnergy f y
  linarith only [sq_nonneg (f y-A),h₂]

end Henrot
#print axioms Henrot.shrink_integral
#print axioms Henrot.shrink_gradient
#print axioms Henrot.grad_direction
end

/-! Dimension-explicit transfer of smooth trials under interior
exhaustion. The only estimate across the thin shell is the fundamental
theorem of calculus applied to f² along a homothety. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology MeasureTheory
open scoped ContDiff Pointwise

variable {n : ℕ} {Ω U : Set (Point n)} {p : Point n} {r D : ℝ}
  {f : Point n → ℝ}

def shellCost (D : ℝ) (f : Point n → ℝ) (y : Point n) :=
  f y^2 + D * gradEnergy f y

theorem shell_cont (D : ℝ) (hf : ContDiff ℝ 1 f) : Continuous (shellCost D f) :=
  (hf.continuous.pow 2).add (continuous_const.mul (gradEnergy_cont hf))

theorem on_ray (hf : ContDiff ℝ 1 f) {x : Point n} (hd : radiusSq p x ≤ D) (hr : r ≤ 1) :
    f x ^ 2 ≤ f (shrink p r x) ^ 2 +
      ∫ t in Ioc r 1, shellCost D f (shrink p t x) := by
  let k := fun t => f (shrink p t x)^2
  have hc : ContDiff ℝ 1 k := by
    have ht : ContDiff ℝ 1 (fun t => shrink p t x) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (hf.comp ht).pow 2
  have ic := (hc.continuous_deriv le_rfl).intervalIntegrable (μ := volume) r 1
  have it : Continuous fun t => shellCost D f (shrink p t x) :=
    (shell_cont D hf).comp (continuous_const.add (continuous_id.smul continuous_const))
  have h₁ := intervalIntegral.integral_mono_on hr ic (it.intervalIntegrable (μ := volume) r 1)
    (fun t _ => grad_direction hf hd t)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hc.differentiable one_ne_zero t).hasDerivAt) ic
  rw [h₂,intervalIntegral.integral_of_le hr] at h₁
  simp only [k,shrink_one] at h₁
  linarith only [h₁]

theorem shrink_estimate (p : Point n) (hr : 0 < r)
    (hs : shrink p r '' Ω ⊆ U) (hf : IntegrableOn f U) (hn : ∀ x, 0 ≤ f x) :
    (∫ x in Ω, f (shrink p r x)) ≤ (r^n)⁻¹ * ∫ y in U, f y := by
  rw [shrink_integral p Ω hr]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hf
    (Eventually.of_forall hn) (Eventually.of_forall fun _ h => hs h)) (by positivity)

theorem shell_estimate (ho : IsDomain U) (hp : p ∈ U) (hr : 0 < r) (_hu : r ≤ 1)
    (hd : 0 ≤ D) (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : t ∈ Icc r 1) :
    (∫ x in U, shellCost D f (shrink p t x)) ≤
      (r^n)⁻¹ * (mass U f + D * energy U (gradient f)) := by
  have hs : shrink p t '' U ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact ho.2.2.2.add_smul_sub_mem hp hx ⟨hr.le.trans ht.1,ht.2⟩
  have hn : ∀ x, 0 ≤ shellCost D f x :=
    fun _ => add_nonneg (sq_nonneg _) (mul_nonneg hd (gradEnergy_nn _ _))
  apply le_trans (shrink_estimate p (hr.trans_le ht.1) hs
    (Euclid.int_compact ho (shell_cont D hf)) hn)
  have he : (∫ x in U, shellCost D f x) = mass U f + D * energy U (gradient f) := by
    unfold shellCost
    rw [integral_add (Euclid.int_compact ho (hf.continuous.fun_pow 2))
      ((Euclid.int_compact ho (gradEnergy_cont hf)).const_mul D),integral_const_mul]
    rfl
  rw [←he]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ hr.le ht.1 _)) (integral_nonneg hn)

theorem shell_fubini (ho : IsDomain U) (hp : p ∈ U) (hr : 0 < r) (hu : r ≤ 1)
    (hd : 0 ≤ D) (hf : ContDiff ℝ 1 f) :
    IntegrableOn (fun x => ∫ t in Ioc r 1, shellCost D f (shrink p t x)) U ∧
    (∫ x in U, ∫ t in Ioc r 1, shellCost D f (shrink p t x)) ≤
      (1-r)*((r^n)⁻¹ * (mass U f + D * energy U (gradient f))) := by
  let g := fun x t => shellCost D f (shrink p t x)
  have hc : Continuous (Function.uncurry g) := by
    apply (shell_cont D hf).comp
    exact continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict U).prod (volume.restrict (Ioc r 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      (ho.2.2.1.isCompact_closure.prod isCompact_Icc)).mono_set
      (prod_mono subset_closure Ioc_subset_Icc_self)
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  let L := (r^n)⁻¹ * (mass U f + D * energy U (gradient f))
  have h₁ : (∫ t in Ioc r 1, ∫ x in U, g x t) ≤ ∫ _t in Ioc r 1, L := by
    apply integral_mono_ae hi.integral_prod_right (integrableOn_const measure_Ioc_lt_top.ne)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact shell_estimate ho hp hr hu hd hf ⟨ht.1.le,ht.2⟩
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hu),
    smul_eq_mul] at h₁
  exact h₁

theorem shell_mass (ho : IsDomain U) (hΩ : IsDomain Ω) (hs : U ⊆ Ω)
    (hp : p ∈ U) (hr : 0 < r) (hu : r ≤ 1) (hd : 0 ≤ D)
    (hb : ∀ x ∈ Ω, radiusSq p x ≤ D) (hf : ContDiff ℝ 1 f) :
    mass U f ≤ mass Ω (f ∘ shrink p r) +
      (1-r)*((r^n)⁻¹ * (mass U f + D * energy U (gradient f))) := by
  obtain ⟨hi,he⟩ := shell_fubini ho hp hr hu hd hf
  have h₁ := Euclid.int_compact hΩ ((hf.comp (shrink_smooth p r)).continuous.pow 2)
  have h₂ := h₁.mono_set hs
  have h₃ := setIntegral_mono_set h₁ (Eventually.of_forall fun _ => sq_nonneg _)
    (show U ≤ᵐ[volume] Ω from Eventually.of_forall fun _ h => hs h)
  apply le_trans _ (add_le_add h₃ he)
  rw [←integral_add h₂ hi]
  apply integral_mono_ae (Euclid.int_compact ho (hf.continuous.pow 2)) (h₂.add hi)
  filter_upwards [ae_restrict_mem ho.2.1.measurableSet] with x hx
  exact on_ray hf (hb x (hs hx)) hu

end Henrot
#print axioms Henrot.on_ray
#print axioms Henrot.shell_mass
end

/-! Pointwise Euclidean Bochner identity in the normalized frame,
derived from third derivatives and the local eigenfunction equation. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology
open scoped ContDiff
variable {n : ℕ} {x : Point n} {u v : Point n → ℝ} (h : ℝ) (i j : Fin n)

theorem lap_D (hu : ContDiff ℝ ∞ u) : lap h (D h i u) x = D h i (lap h u) x := by
  unfold lap
  rw [D_sum h i (g := fun j => D h j (D h j u)) (fun j =>
    D_diff h j (D_smooth h j hu.contDiffAt))]
  apply Finset.sum_congr rfl
  intro j _
  have he : D h j (D h i u) = D h i (D h j u) :=
    funext fun _ => D_comm h j i hu.contDiffAt
  rw [he,D_comm h j i (D_smooth h j hu.contDiffAt)]

theorem lap_D_eigen (hu : ContDiff ℝ ∞ u) (he : lap h u =ᶠ[𝓝 x] fun y => -u y) :
    lap h (D h i u) x = -D h i u x := by
  rw [lap_D h i hu,D_congr h i he,D_neg]

theorem D2_sq (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) :
    D h i (D h i (fun y => u y^2)) x =
      2*((D h i u x)^2 + u x * D h i (D h i u) x) := by
  have he : D h i (fun y => u y^2) =ᶠ[𝓝 x] fun y => 2*(u y*D h i u y) :=
    hu.mono fun _ hy => D_sq h i (hy.differentiableAt (by simp))
  have hd := hu.self_of_nhds.differentiableAt (by simp)
  have hd' := D_diff h i hu.self_of_nhds
  rw [D_congr h i he,D_mul h i (differentiableAt_const _) (hd.fun_mul hd'),
    D_const,D_mul h i hd hd']
  ring

theorem lap_sq_fun (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) :
    lap h (fun y => u y^2) x = 2*(sq h u x + u x * lap h u x) := by
  unfold lap sq
  simp_rw [D2_sq h _ hu]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]

theorem lap_sum {α : Type*} [Fintype α] {g : α → Point n → ℝ}
    (hg : ∀ j y, ContDiffAt ℝ ∞ (g j) y) :
    lap h (fun y => ∑ j, g j y) x = ∑ j, lap h (g j) x := by
  unfold lap
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  apply Finset.sum_congr rfl
  intro i _
  have he : D h i (fun y => ∑ j, g j y) = fun y => ∑ j, D h i (g j) y :=
    funext fun y => D_sum h i fun j => (hg j y).differentiableAt (by simp)
  rw [he]
  exact D_sum h i (g := fun j => D h i (g j)) fun j => D_diff h i (hg j x)

theorem lap_sq (hu : ContDiff ℝ ∞ u) (he : lap h u =ᶠ[𝓝 x] fun y => -u y) :
    lap h (sq h u) x = 2*(hessSq (M h u x) - sq h u x) := by
  have hs : ∀ j y, ContDiffAt ℝ ∞ (fun w => D h j u w ^ 2) y :=
    fun j _ => (D_smooth h j hu.contDiffAt).pow 2
  have he' (j : Fin n) : lap h (fun w => D h j u w ^ 2) x =
      2 * (sq h (D h j u) x - (D h j u x)^2) := by
    rw [lap_sq_fun h (Eventually.of_forall (fun _ => D_smooth h j hu.contDiffAt)),
      lap_D_eigen h j hu he]
    ring
  change lap h (fun w => ∑ j, (D h j u w)^2) x = _
  rw [lap_sum h (g := fun j w => D h j u w ^ 2) hs]
  simp_rw [he']
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  congr 2
  exact Finset.sum_comm

theorem bochner (hu : ContDiff ℝ ∞ u) (he : lap h u =ᶠ[𝓝 x] fun y => -u y)
    (hz : 0 < z h u x) :
    z h u x * (lap h (z h u) x + z h u x) =
      hessSq (M h u x) - gradSq (e h u x) (M h u x) := by
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (z h u) y := by
    filter_upwards [continuousAt_const.eventually_lt (z_cont h hu).continuousAt hz] with y hy
    exact z_smooth h hu.contDiffAt hy
  have h₁ := lap_sq_fun h hs
  simp_rw [zz] at h₁
  rw [lap_sq h hu he] at h₁
  have h₂ : sq h (z h u) x = gradSq (e h u x) (M h u x) := by
    unfold sq gradSq
    simp_rw [D_radial h _ hu.contDiffAt hz]
  rw [h₂,← zz] at h₁
  linarith only [h₁]

end Henrot.Euclid
#print axioms Henrot.Euclid.lap_D_eigen
#print axioms Henrot.Euclid.bochner
end

/-! Explicit characteristics in elapsed angle. The terminal time is written
without division by a possibly nonpositive characteristic coefficient. -/
noncomputable section
namespace Henrot
open Real Set

structure Start where
  a : ℝ
  ξ : ℝ
  θ : ℝ
  pos : 0 < ξ
  range : θ ∈ Ioo (-(π/2)) (π/2)

namespace Start
variable (j : Start)

def m := j.ξ / cos j.θ
def b := (j.a - j.ξ * tan j.θ) / cos j.θ
def length := j.θ + π/2
def last := j.m * j.length / max j.m (j.b * j.length)
def angleAt (t : ℝ) := j.θ - t
def R (t : ℝ) := j.m - j.b*t
def Z (t : ℝ) := j.R t * cos (j.angleAt t)
def V (t : ℝ) := j.R t * sin (j.angleAt t) + j.b * cos (j.angleAt t)
def Zd (t : ℝ) := j.R t * sin (j.angleAt t) - j.b * cos (j.angleAt t)

theorem cp : 0 < cos j.θ := cos_pos_of_mem_Ioo j.range
theorem mp : 0 < j.m := div_pos j.pos j.cp
theorem lp : 0 < j.length := by unfold length; linarith only [j.range.1]
theorem dp : 0 < max j.m (j.b * j.length) := j.mp.trans_le (le_max_left _ _)
theorem last_pos : 0 < j.last := div_pos (mul_pos j.mp j.lp) j.dp
theorem last_le : j.last ≤ j.length := by
  rw [last,div_le_iff₀ j.dp,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) j.lp.le

theorem R_end : 0 ≤ j.R j.last := by
  unfold R last
  rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ j.dp]
  convert mul_le_mul_of_nonneg_left (le_max_right j.m (j.b*j.length)) j.mp.le using 1
  ring

theorem radius_pos {t : ℝ} (ht : 0 ≤ t) (hl : t < j.last) : 0 < j.R t := by
  have h := j.R_end
  have hi := j.mp
  unfold R at h ⊢
  rcases le_or_gt j.b 0 with h'|h'
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h' ht).trans_lt hi)
  · exact sub_pos.mpr ((mul_lt_mul_of_pos_left hl h').trans_le (sub_nonneg.mp h))

theorem arc {t : ℝ} (ht : 0 ≤ t) (hl : t < j.last) :
    j.angleAt t ∈ Ioo (-(π/2)) (π/2) := by
  have h := hl.trans_le j.last_le
  unfold length at h
  unfold angleAt
  exact ⟨by linarith,by linarith [j.range.2]⟩

theorem height_pos {t : ℝ} (ht : 0 ≤ t) (hl : t < j.last) : 0 < j.Z t :=
  mul_pos (j.radius_pos ht hl) (cos_pos_of_mem_Ioo (j.arc ht hl))

theorem end_zero : j.Z j.last = 0 := by
  rcases le_total (j.b*j.length) j.m with h|h
  · have he : j.last = j.length := by
      rw [last,max_eq_left h,mul_div_cancel_left₀ _ j.mp.ne']
    rw [Z,he,angleAt,length,show j.θ - (j.θ + π/2) = -(π/2) by ring,
      cos_neg,cos_pi_div_two,mul_zero]
  · have hp : j.b*j.length ≠ 0 := (j.mp.trans_le h).ne'
    have he : j.R j.last = 0 := by
      rw [R,last,max_eq_right h,sub_eq_zero,← mul_div_assoc,eq_div_iff hp]
      ring
    rw [Z,he,zero_mul]

theorem V_start : j.V 0 = j.a := by
  unfold V R angleAt m b
  rw [mul_zero, sub_zero,sub_zero,tan_eq_sin_div_cos]
  have hc := j.cp
  field_simp
  ring

theorem Z_start : j.Z 0 = j.ξ := by
  unfold Z R m angleAt
  rw [mul_zero,sub_zero,sub_zero,div_mul_cancel₀ _ j.cp.ne']

theorem deriv_R (t : ℝ) : HasDerivAt j.R (-j.b) t := by
  unfold R
  convert (((hasDerivAt_id' t).const_mul j.b).const_sub j.m) using 1
  ring

theorem deriv_angle (t : ℝ) : HasDerivAt j.angleAt (-1) t :=
  (hasDerivAt_id' t).const_sub j.θ

theorem deriv_V (t : ℝ) : HasDerivAt j.V (-j.Z t) t := by
  have h := j.deriv_angle t
  unfold V Z
  convert (((j.deriv_R t).mul h.sin).add (h.cos.const_mul j.b)) using 1
  ring

theorem deriv_Z (t : ℝ) : HasDerivAt j.Z (j.Zd t) t := by
  unfold Z Zd
  convert ((j.deriv_R t).mul (j.deriv_angle t).cos) using 1
  ring

theorem speed (t : ℝ) (hc : cos (j.angleAt t) ≠ 0) :
    j.Zd t = -j.V t + 2*j.Z t * tan (j.angleAt t) := by
  unfold V Z Zd
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem VC : Continuous j.V :=
  continuous_iff_continuousAt.mpr fun t => (j.deriv_V t).continuousAt

theorem ZC : Continuous j.Z :=
  continuous_iff_continuousAt.mpr fun t => (j.deriv_Z t).continuousAt

theorem V_decreases : StrictAntiOn j.V (Icc 0 j.last) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) j.VC.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(j.deriv_V x).deriv]
  exact neg_neg_of_pos (j.height_pos hx.1.le hx.2)

theorem hit {v : ℝ} (hv : v ≤ j.a) (hend : j.V j.last ≤ v) :
    ∃! t : ℝ, t ∈ Icc 0 j.last ∧ j.V t = v := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' j.last_pos.le j.VC.continuousOn
    (show v ∈ Icc (j.V j.last) (j.V 0) from ⟨hend,by rwa [j.V_start]⟩)
  exact ⟨x,⟨hx,he⟩,fun y hy => j.V_decreases.injOn hy.1 hx (hy.2.trans he.symm)⟩

end Start
end Henrot
#print axioms Henrot.Start.height_pos
#print axioms Henrot.Start.end_zero
#print axioms Henrot.Start.speed
#print axioms Henrot.Start.hit
end

/-! Arrival at a prescribed abscissa. Extend the arrival height by zero
if a characteristic terminates early. Normalize elapsed angle to [0,1]
before taking the inverse, so the extension varies continuously even at
terminal points where the time derivative vanishes. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

theorem continuous_decreasing_root {X : Type*} [TopologicalSpace X]
    (g : X → ℝ → ℝ) (f : X → ℝ) (hC : ∀ s, Continuous fun x => g x s)
    (hA : ∀ x, StrictAntiOn (g x) (Icc 0 1)) (hI : ∀ x, f x ∈ Icc 0 1)
    (h0 : ∀ x, g x (f x) = 0) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    by_cases h : y < 0
    · exact Eventually.of_forall fun i => h.trans_le (hI i).1
    have hm : y ∈ Icc 0 1 := ⟨le_of_not_gt h,hy.le.trans (hI x).2⟩
    have hx : 0 < g x y := (h0 x) ▸ hA x hm (hI x) hy
    filter_upwards [continuousAt_const.eventually_lt (hC y).continuousAt hx] with i hi
    apply lt_of_not_ge
    intro hn
    exact not_le.mpr hi ((hA i).antitoneOn (hI i) hm hn |>.trans (h0 i).le)
  · intro y hy
    by_cases h : 1 < y
    · exact Eventually.of_forall fun i => ((hI i).2).trans_lt h
    have hm : y ∈ Icc 0 1 := ⟨(hI x).1.trans hy.le,le_of_not_gt h⟩
    have hx : g x y < 0 := (h0 x) ▸ hA x (hI x) hm hy
    filter_upwards [(hC y).continuousAt.eventually_lt continuousAt_const hx] with i hi
    apply lt_of_not_ge
    intro hn
    exact not_le.mpr hi ((h0 i).ge.trans ((hA i).antitoneOn hm (hI i) hn))

namespace Start
variable (j : Start)

theorem end_lt : j.V j.last < j.a := by
  rw [← j.V_start]
  exact j.V_decreases (left_mem_Icc.mpr j.last_pos.le)
    (right_mem_Icc.mpr j.last_pos.le) j.last_pos

def stop (v : ℝ) := max (min v j.a) (j.V j.last)
def elapsed (v : ℝ) := (j.hit (v := j.stop v)
  (max_le (min_le_right _ _) j.end_lt.le) (le_max_right _ _)).exists.choose

theorem elapsed_spec (v : ℝ) :
    j.elapsed v ∈ Icc 0 j.last ∧ j.V (j.elapsed v) = j.stop v :=
  (j.hit (v := j.stop v) (max_le (min_le_right _ _) j.end_lt.le)
    (le_max_right _ _)).exists.choose_spec

def fraction (v : ℝ) := j.elapsed v / j.last
def height (v : ℝ) := j.Z (j.elapsed v)
def phase (v : ℝ) := j.angleAt (j.elapsed v)

theorem scaled (v : ℝ) : j.fraction v * j.last = j.elapsed v :=
  div_mul_cancel₀ _ j.last_pos.ne'

theorem frac_mem (v : ℝ) : j.fraction v ∈ Icc 0 1 :=
  ⟨div_nonneg (j.elapsed_spec v).1.1 j.last_pos.le,
    (div_le_one j.last_pos).mpr (j.elapsed_spec v).1.2⟩

theorem scaled_mem {x : ℝ} (hx : x ∈ Icc 0 1) :
    x*j.last ∈ Icc 0 j.last :=
  ⟨mul_nonneg hx.1 j.last_pos.le, mul_le_of_le_one_left j.last_pos.le hx.2⟩

theorem scaled_anti (v : ℝ) :
    StrictAntiOn (fun x => j.V (x*j.last) - j.stop v) (Icc 0 1) := by
  intro x hx y hy h
  exact sub_lt_sub_right (j.V_decreases (j.scaled_mem hx)
    (j.scaled_mem hy) (mul_lt_mul_of_pos_right h j.last_pos)) _

theorem scaled_root (v : ℝ) :
    j.V (j.fraction v*j.last) - j.stop v = 0 := by
  rw [j.scaled, (j.elapsed_spec v).2, sub_self]

theorem elapsed_of_time {t : ℝ} (ht : t ∈ Icc 0 j.last) :
    j.elapsed (j.V t) = t := by
  have h₁ := j.V_decreases.antitoneOn (left_mem_Icc.mpr j.last_pos.le) ht ht.1
  rw [j.V_start] at h₁
  have h₂ := j.V_decreases.antitoneOn ht (right_mem_Icc.mpr j.last_pos.le) ht.2
  apply j.V_decreases.injOn (j.elapsed_spec _).1 ht
  rw [(j.elapsed_spec _).2, stop, min_eq_left h₁, max_eq_left h₂]

theorem elapsed_a : j.elapsed j.a = 0 := by
  rw [← j.V_start]
  exact j.elapsed_of_time (left_mem_Icc.mpr j.last_pos.le)

theorem interior {v : ℝ} (h : 0 < j.height v) : j.elapsed v < j.last := by
  refine lt_of_le_of_ne (j.elapsed_spec v).1.2 ?_
  intro he
  exact h.ne' (show j.Z (j.elapsed v) = 0 by rw [he,j.end_zero])

theorem reaches {v : ℝ} (hv : v ≤ j.a) (h : 0 < j.height v) :
    j.V (j.elapsed v) = v := by
  have hi := j.V_decreases (j.elapsed_spec v).1 (right_mem_Icc.mpr j.last_pos.le)
    (j.interior h)
  rw [(j.elapsed_spec v).2, stop, min_eq_left hv] at hi ⊢
  exact max_eq_left (le_of_not_gt fun he => hi.ne (max_eq_right he.le).symm)

theorem height_nn (v : ℝ) : 0 ≤ j.height v := by
  rcases (j.elapsed_spec v).1.2.eq_or_lt with he|hl
  · rw [height,he,j.end_zero]
  exact (j.height_pos (j.elapsed_spec v).1.1 hl).le

theorem elapsed_cont : Continuous j.elapsed := by
  have hc : Continuous j.fraction := continuous_decreasing_root
    (fun v x => j.V (x*j.last) - j.stop v) j.fraction
    (fun _ => continuous_const.sub ((continuous_id.min continuous_const).max continuous_const))
    j.scaled_anti j.frac_mem j.scaled_root
  rw [show j.elapsed = fun v => j.fraction v * j.last from
    funext fun v => (j.scaled v).symm]
  exact hc.mul continuous_const

theorem height_cont : Continuous j.height := j.ZC.comp j.elapsed_cont
theorem phase_cont : Continuous j.phase := continuous_const.sub j.elapsed_cont

end Start

abbrev Height := Ioi (0:ℝ)

structure Family where
  a : ℝ
  θ : ℝ → ℝ
  smooth : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ θ x
  order : MonotoneOn θ (Ioi 0)
  arc : ∀ x : ℝ, 0 < x → θ x ∈ Ioo (-(π/2)) (π/2)
  low : Tendsto θ (𝓝[>] 0) (𝓝 (-(π/2)))
  high : ∃ M θ₀ : ℝ, 0 < M ∧ ∀ x, M ≤ x → θ x = θ₀

namespace Family
variable (f : Family)

def ray (i : Height) : Start := ⟨f.a,i,f.θ i,i.2,f.arc i i.2⟩

theorem Cθ : Continuous fun i : Height => f.θ i :=
  continuous_iff_continuousAt.mpr fun i =>
    (f.smooth i i.2).continuousAt.comp continuous_subtypeVal.continuousAt

theorem Cm : Continuous fun i => (f.ray i).m :=
  continuous_subtypeVal.div (continuous_cos.comp f.Cθ) fun i => (f.ray i).cp.ne'

theorem Cb : Continuous fun i => (f.ray i).b := by
  have ht : Continuous fun i : Height => tan (f.θ i) :=
    continuous_iff_continuousAt.mpr fun i =>
      ((continuousAt_tan (x := f.θ i)).mpr (f.ray i).cp.ne').comp (f := fun i : Height => f.θ i) f.Cθ.continuousAt
  exact (continuous_const.sub (continuous_subtypeVal.mul ht)).div (continuous_cos.comp f.Cθ)
    fun i => (f.ray i).cp.ne'

theorem Clast : Continuous fun i => (f.ray i).last := by
  have hL : Continuous fun i => (f.ray i).length := f.Cθ.add continuous_const
  exact (f.Cm.mul hL).div (f.Cm.max (f.Cb.mul hL)) fun i => (f.ray i).dp.ne'

theorem CV {u : Height → ℝ} (hu : Continuous u) :
    Continuous fun i => (f.ray i).V (u i) :=
  ((f.Cm.sub (f.Cb.mul hu)).mul (continuous_sin.comp (f.Cθ.sub hu))).add (f.Cb.mul (continuous_cos.comp (f.Cθ.sub hu)))

theorem CZ {u : Height → ℝ} (hu : Continuous u) :
    Continuous fun i => (f.ray i).Z (u i) :=
  (f.Cm.sub (f.Cb.mul hu)).mul (continuous_cos.comp (f.Cθ.sub hu))

theorem Ctime (v : ℝ) : Continuous fun i => (f.ray i).elapsed v := by
  have h : Continuous fun i => (f.ray i).fraction v := continuous_decreasing_root
    (fun i x => (f.ray i).V (x*(f.ray i).last) - (f.ray i).stop v) _
    (fun _ => (f.CV (continuous_const.mul f.Clast)).sub
      ((continuous_const (y := min v f.a)).max (f.CV f.Clast)))
    (fun i => (f.ray i).scaled_anti v) (fun i => (f.ray i).frac_mem v)
    (fun i => (f.ray i).scaled_root v)
  simpa only [Start.scaled] using! h.fun_mul f.Clast

theorem Cheight (v : ℝ) : Continuous fun i => (f.ray i).height v :=
  f.CZ (f.Ctime v)
end Family
end Henrot
#print axioms Henrot.Start.reaches
#print axioms Henrot.Start.elapsed_cont
#print axioms Henrot.Family.Cheight
end

/-! Cooperative comparison in the abscissa coordinate. At a last contact
the phase gap is strictly positive by the phase equation. The height
equation then forces the wrong one-sided derivative. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology

theorem no_last_zero {g : ℝ → ℝ} {l r : ℝ} (hl : l ≤ r) (hg : Continuous g)
    (hr : 0 < g r)
    (hD : ∀ x ∈ Ico l r, g x = 0 → (∀ y ∈ Ioc x r, 0 < g y) →
      ∃ d : ℝ, d < 0 ∧ HasDerivAt g d x) : 0 < g l := by
  apply lt_of_not_ge
  intro hn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hl hg.continuousOn
    (show (0:ℝ) ∈ Icc (g l) (g r) from ⟨hn,hr.le⟩)
  obtain ⟨x,hx⟩ := (isCompact_Icc.inter_right (isClosed_eq hg continuous_const)).exists_isGreatest
    (show (Icc l r ∩ {u | g u = 0}).Nonempty from ⟨t,ht,he⟩)
  have hx0 : g x = 0 := hx.1.2
  have hxr : x < r := lt_of_le_of_ne hx.1.1.2 fun e => hr.ne' (e ▸ hx0)
  have hp : ∀ y ∈ Ioc x r, 0 < g y := by
    intro y hy
    apply lt_of_not_ge
    intro h
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc hy.2 hg.continuousOn
      (show (0:ℝ) ∈ Icc (g y) (g r) from ⟨h,hr.le⟩)
    exact not_le.mpr (hy.1.trans_le hs.1)
      (hx.2 (show s ∈ Icc l r ∩ {u | g u = 0} from
        ⟨⟨hx.1.1.1.trans (hy.1.le.trans hs.1),hs.2⟩,e⟩))
  obtain ⟨d,hd,hg'⟩ := hD x ⟨hx.1.1.1,hxr⟩ hx0 hp
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r-x :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hxr))
  obtain ⟨u,hu,hu',hs⟩ := (h₁.and (h₂.and
    (hg'.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)))).exists
  have hpos := hp (x+u) ⟨lt_add_of_pos_right _ hu,by linarith⟩
  rw [smul_eq_mul, hx0, sub_zero] at hs
  exact not_le.mpr hs (mul_pos (inv_pos.mpr hu) hpos).le

namespace Start
variable (j : Start)

theorem past_end {v : ℝ} (hv : v ≤ j.a) (h : 0 < j.height v) :
    j.V j.last < v := by
  have hi := j.V_decreases (j.elapsed_spec v).1 (right_mem_Icc.mpr j.last_pos.le)
    (j.interior h)
  rwa [j.reaches hv h] at hi

theorem positive_iff {v : ℝ} (hv : v ≤ j.a) :
    0 < j.height v ↔ j.V j.last < v := by
  refine ⟨j.past_end hv,fun h => ?_⟩
  apply j.height_pos (j.elapsed_spec v).1.1
  refine lt_of_le_of_ne (j.elapsed_spec v).1.2 ?_
  intro he
  have hi := (j.elapsed_spec v).2
  rw [he,stop, min_eq_left hv,max_eq_left h.le] at hi
  exact h.ne hi

theorem phase_range {v : ℝ} (h : 0 < j.height v) :
    j.phase v ∈ Ioo (-(π/2)) (π/2) :=
  j.arc (j.elapsed_spec v).1.1 (j.interior h)

theorem elapsed_d {v : ℝ} (hv : v < j.a) (h : 0 < j.height v) :
    HasDerivAt j.elapsed (-j.height v)⁻¹ v := by
  refine HasDerivAt.of_local_left_inverse j.elapsed_cont.continuousAt
    (j.deriv_V _) (neg_ne_zero.mpr h.ne') ?_
  filter_upwards [gt_mem_nhds hv,lt_mem_nhds (j.past_end hv.le h)] with x hx hx'
  exact j.reaches hx.le ((j.positive_iff hx.le).mpr hx')

theorem phase_d {v : ℝ} (hv : v < j.a) (h : 0 < j.height v) :
    HasDerivAt j.phase (1 / j.height v) v := by
  convert! (j.deriv_angle (j.elapsed v)).comp v (j.elapsed_d hv h) using 1
  simp [one_div]

theorem height_d {v : ℝ} (hv : v < j.a) (h : 0 < j.height v) :
    HasDerivAt j.height (v / j.height v - 2*tan (j.phase v)) v := by
  convert! (j.deriv_Z (j.elapsed v)).comp v (j.elapsed_d hv h) using 1
  rw [j.speed _ (cos_pos_of_mem_Ioo (j.phase_range h)).ne', j.reaches hv.le h]
  change v / j.height v - 2*tan (j.phase v) =
    (-v + 2*j.height v*tan (j.phase v)) * (-j.height v)⁻¹
  rw [inv_neg,div_eq_mul_inv]
  have hm := mul_inv_cancel₀ h.ne'
  linear_combination 2*tan (j.phase v) * hm

theorem phase_top : j.phase j.a = j.θ := by rw [phase,j.elapsed_a,angleAt,sub_zero]
theorem height_top : j.height j.a = j.ξ := by rw [height,j.elapsed_a,j.Z_start]

variable {j k : Start}

theorem phase_gap {x : ℝ} (ha : k.a = j.a) (ho : j.θ ≤ k.θ)
    (hx : x < j.a) (hj : j.V j.last < x)
    (h : ∀ y ∈ Ioc x j.a, j.height y < k.height y) :
    j.phase x < k.phase x := by
  have d : StrictAntiOn (fun y => k.phase y - j.phase y) (Icc x j.a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (k.phase_cont.sub j.phase_cont).continuousOn
    intro y hy
    rw [interior_Icc] at hy
    have h₁ := (j.positive_iff hy.2.le).mpr (hj.trans hy.1)
    have h₂ := h y ⟨hy.1,hy.2.le⟩
    rw [((k.phase_d (hy.2.trans_eq ha.symm) (h₁.trans h₂)).sub
      (j.phase_d hy.2 h₁)).deriv]
    exact sub_neg.mpr (one_div_lt_one_div_of_lt h₁ h₂)
  have h₁ := d (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  change k.phase j.a - j.phase j.a < k.phase x - j.phase x at h₁
  rw [j.phase_top,← ha,k.phase_top] at h₁
  exact sub_pos.mp ((sub_nonneg.mpr ho).trans_lt h₁)

theorem ordered {v : ℝ} (ha : k.a = j.a) (ho : j.θ ≤ k.θ) (hi : j.ξ < k.ξ)
    (hv : v ≤ j.a) (hj : 0 < j.height v) (hk : 0 < k.height v) :
    j.height v < k.height v := by
  have htop : 0 < k.height j.a - j.height j.a := by
    rw [j.height_top,← ha,k.height_top]; exact sub_pos.mpr hi
  apply sub_pos.mp
  refine no_last_zero (g := fun y => k.height y - j.height y) hv (k.height_cont.sub j.height_cont) htop ?_
  intro x hx hx0 h
  have he : k.height x = j.height x := sub_eq_zero.mp hx0
  have hj' := (j.past_end hv hj).trans_le hx.1
  have hk' := (k.past_end (hv.trans ha.ge) hk).trans_le hx.1
  have h₁ := (j.positive_iff hx.2.le).mpr hj'
  have h₂ := (k.positive_iff (hx.2.le.trans ha.ge)).mpr hk'
  have hp := phase_gap ha ho hx.2 hj' fun y hy => sub_pos.mp (h y hy)
  have ht := strictMonoOn_tan (j.phase_range h₁) (k.phase_range h₂) hp
  refine ⟨_,?_,(k.height_d (hx.2.trans_eq ha.symm) h₂).sub (j.height_d hx.2 h₁)⟩
  rw [he]
  linarith only [ht]

end Start
end Henrot
#print axioms Henrot.Start.height_d
#print axioms Henrot.Start.phase_gap
#print axioms Henrot.Start.ordered
end

/-! Use phase as the second coordinate, rather than elapsed time.
U and D are the variations of V and Z at fixed phase. The determinant
D Z - U Z' stays positive: at a last zero the negative value of U/Z
forces a strictly negative determinant derivative. -/
noncomputable section
namespace Henrot.Start
open Real Set Filter Topology

variable (j : Start)

def F (y : ℝ) := j.V (j.θ-y)
def G (y : ℝ) := j.Z (j.θ-y)
def P (y : ℝ) := -j.Zd (j.θ-y)
def uR (r b y : ℝ) := r - b * (j.θ-y)
def U (r b y : ℝ) := j.uR r b y * sin y + b * cos y
def D (r b y : ℝ) := j.uR r b y * cos y
def J (r b y : ℝ) := j.D r b y * j.G y - j.U r b y * j.P y

theorem arc_y {y : ℝ} (hy : y ∈ Ioc (j.θ-j.last) j.θ) :
    y ∈ Ioo (-(π/2)) (π/2) := by
  have h := j.arc (sub_nonneg.mpr hy.2) (by linarith [hy.1] : j.θ-y < j.last)
  rwa [angleAt,sub_sub_cancel] at h

theorem G_pos {y : ℝ} (hy : y ∈ Ioc (j.θ-j.last) j.θ) : 0 < j.G y :=
  j.height_pos (sub_nonneg.mpr hy.2) (by linarith [hy.1])

theorem Ftop : j.F j.θ = j.a := by rw [F,sub_self,j.V_start]
theorem Gtop : j.G j.θ = j.ξ := by rw [G,sub_self,j.Z_start]

theorem Fd (y : ℝ) : HasDerivAt j.F (j.G y) y := by
  convert! (j.deriv_V (j.θ-y)).comp y ((hasDerivAt_id' y).const_sub j.θ) using 1
  rw [G]; ring

theorem Gd (y : ℝ) : HasDerivAt j.G (j.P y) y := by
  convert! (j.deriv_Z (j.θ-y)).comp y ((hasDerivAt_id' y).const_sub j.θ) using 1
  rw [P]; ring

theorem Peq {y : ℝ} (hc : cos y ≠ 0) :
    j.P y = j.F y - 2*j.G y*tan y := by
  unfold P F G
  rw [j.speed _ (by rw [angleAt,sub_sub_cancel]; exact hc),angleAt,sub_sub_cancel]
  ring

theorem Pd {y : ℝ} (hc : cos y ≠ 0) :
    HasDerivAt j.P (j.G y - 2*j.P y*tan y - 2*j.G y / cos y^2) y := by
  have h := (j.Fd y).sub (((j.Gd y).const_mul 2).mul (hasDerivAt_tan hc))
  have he : j.P =ᶠ[𝓝 y] (fun v => j.F v - 2*j.G v*tan v) := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with v hv
    exact j.Peq hv
  convert h.congr_of_eventuallyEq he using 1
  ring

theorem uRd (r b y : ℝ) : HasDerivAt (j.uR r b) b y := by
  unfold uR
  convert ((((hasDerivAt_id' y).const_sub j.θ).const_mul b).const_sub r) using 1
  ring

theorem Ud (r b y : ℝ) : HasDerivAt (j.U r b) (j.D r b y) y := by
  unfold U D
  convert (((j.uRd r b y).mul (hasDerivAt_sin y)).add ((hasDerivAt_cos y).const_mul b)) using 1
  ring

theorem Dd (r b y : ℝ) (hc : cos y ≠ 0) :
    HasDerivAt (j.D r b) (j.U r b y - 2*j.D r b y*tan y) y := by
  unfold D U
  convert (j.uRd r b y).mul (hasDerivAt_cos y) using 1
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

theorem Jd (r b y : ℝ) (hc : cos y ≠ 0) :
    HasDerivAt (j.J r b)
      (-2 * tan y * j.J r b y + 2*j.G y*j.U r b y / cos y^2) y := by
  unfold J
  convert (((j.Dd r b y hc).mul (j.Gd y)).sub ((j.Ud r b y).mul (j.Pd hc))) using 1
  ring

theorem JC (r b : ℝ) : Continuous (j.J r b) := by
  unfold J D U uR P G Zd Z R angleAt
  fun_prop

theorem quotient_rises {r b x : ℝ} (hx : x ∈ Ioo (j.θ-j.last) j.θ)
    (hp : ∀ y ∈ Ioc x j.θ, 0 < j.J r b y) :
    j.U r b x / j.G x < j.U r b j.θ / j.G j.θ := by
  have hg : ∀ y ∈ Icc x j.θ, 0 < j.G y :=
    fun _ hy => j.G_pos ⟨hx.1.trans_le hy.1,hy.2⟩
  have hc : Continuous (j.U r b) := continuous_iff_continuousAt.mpr
    fun y => (j.Ud r b y).continuousAt
  have hG : Continuous j.G := continuous_iff_continuousAt.mpr fun y => (j.Gd y).continuousAt
  have h : StrictMonoOn (fun y => j.U r b y / j.G y) (Icc x j.θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.continuousOn.div hG.continuousOn (fun y hy => (hg y hy).ne'))
    intro y hy
    rw [interior_Icc] at hy
    have h₁ := hg y ⟨hy.1.le,hy.2.le⟩
    change 0 < deriv (fun y => j.U r b y / j.G y) y
    rw [((j.Ud r b y).fun_div (j.Gd y) h₁.ne').deriv]
    exact div_pos (hp y ⟨hy.1,hy.2.le⟩) (sq_pos_of_pos h₁)
  exact h (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2

theorem determinant_pos {r b y : ℝ} (hy : y ∈ Ioc (j.θ-j.last) j.θ)
    (hU : j.U r b j.θ ≤ 0) (hJ : 0 < j.J r b j.θ) :
    0 < j.J r b y := by
  refine no_last_zero hy.2 (j.JC r b) hJ ?_
  intro x hx hx0 h
  have hm : x ∈ Ioo (j.θ-j.last) j.θ := ⟨hy.1.trans_le hx.1,hx.2⟩
  have hq := j.quotient_rises hm h
  have h₁ := j.G_pos (y := x) ⟨hm.1,hm.2.le⟩
  have h₂ : j.U r b j.θ / j.G j.θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hU (by rw [j.Gtop]; exact j.pos.le)
  have h₃ : j.U r b x < 0 := by
    have h' := (div_lt_iff₀ h₁).mp (hq.trans_le h₂)
    simpa using h'
  have hc := cos_pos_of_mem_Ioo (j.arc_y (y := x) ⟨hm.1,hm.2.le⟩)
  refine ⟨_,?_,j.Jd r b x hc.ne'⟩
  rw [hx0,mul_zero,zero_add]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h₃) (sq_pos_of_pos hc)

end Henrot.Start
#print axioms Henrot.Start.Jd
#print axioms Henrot.Start.determinant_pos
end

/-! A smooth two-dimensional chart on the parameter plane. Only the
initial-line regularity and monotonicity are used to sign its determinant. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

theorem linear_pair (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u v : ℝ) :
    L (u,v) = u • L (1,0) + v • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  simp

namespace Family
variable (f : Family)

def m (x : ℝ) := x / cos (f.θ x)
def b (x : ℝ) := (f.a - x*tan (f.θ x)) / cos (f.θ x)
def R (p : ℝ × ℝ) := f.m p.1 - f.b p.1 * (f.θ p.1 - p.2)
def strip (p : ℝ × ℝ) :=
  (f.R p * sin p.2 + f.b p.1 * cos p.2, f.R p * cos p.2)

def L (p : ℝ × ℝ) := fderiv ℝ f.strip p
def r (x : ℝ) := deriv f.m x - f.b x * deriv f.θ x
def s (x : ℝ) := deriv f.b x

theorem smooth_m {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ f.m x := by
  exact contDiffAt_id.div (f.smooth x hx).cos (cos_pos_of_mem_Ioo (f.arc x hx)).ne'

theorem smooth_b {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ f.b x := by
  have h := f.smooth x hx
  have hc := (cos_pos_of_mem_Ioo (f.arc x hx)).ne'
  unfold b
  simp only [tan_eq_sin_div_cos]
  exact (contDiffAt_const.sub (contDiffAt_id.mul (h.sin.div h.cos hc))).div h.cos hc

theorem smooth_strip {p : ℝ × ℝ} (hp : 0 < p.1) : ContDiffAt ℝ ∞ f.strip p := by
  have hm := (f.smooth_m hp).comp p contDiffAt_fst
  have hb := (f.smooth_b hp).comp p contDiffAt_fst
  have hθ := (f.smooth p.1 hp).comp p contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2) p := contDiffAt_snd
  have hR : ContDiffAt ℝ ∞ f.R p := hm.sub (hb.mul (hθ.sub hs))
  exact ((hR.mul hs.sin).add (hb.mul hs.cos)).prodMk (hR.mul hs.cos)

theorem deriv_strip {p : ℝ × ℝ} (hp : 0 < p.1) : HasFDerivAt f.strip (f.L p) p :=
  ((f.smooth_strip hp).differentiableAt (by simp)).hasFDerivAt

theorem evaluation (i : Height) (y : ℝ) :
    f.strip (i,y) = ((f.ray i).F y,(f.ray i).G y) := by
  rw [Start.F,Start.G,Start.V,Start.Z,Start.angleAt,sub_sub_cancel]
  rfl

theorem top_eval (i : Height) : f.strip (i,f.θ i) = (f.a,i.val) := by
  rw [f.evaluation]
  change ((f.ray i).F (f.ray i).θ,(f.ray i).G (f.ray i).θ) = _
  rw [Start.Ftop,Start.Gtop]
  rfl


theorem theta_d (i : Height) : HasDerivAt f.θ (deriv f.θ i) i :=
  ((f.smooth i i.2).differentiableAt (by simp)).hasDerivAt

theorem second (i : Height) (y : ℝ) :
    f.L (i,y) (0,1) = ((f.ray i).G y,(f.ray i).P y) := by
  have h := (f.deriv_strip (p := (i,y)) i.2).comp_hasDerivAt y
    ((hasDerivAt_const y i.val).prodMk (hasDerivAt_id' y))
  exact h.unique ((((f.ray i).Fd y).prodMk ((f.ray i).Gd y)).congr_of_eventuallyEq
    (Eventually.of_forall (f.evaluation i)))

theorem first (i : Height) (y : ℝ) :
    f.L (i,y) (1,0) = ((f.ray i).U (f.r i) (f.s i) y,
      (f.ray i).D (f.r i) (f.s i) y) := by
  have h := (f.deriv_strip (p := (i,y)) i.2).comp_hasDerivAt i.val
    ((hasDerivAt_id' i.val).prodMk (hasDerivAt_const i.val y))
  have hm := ((f.smooth_m i.2).differentiableAt (by simp)).hasDerivAt
  have hb := ((f.smooth_b i.2).differentiableAt (by simp)).hasDerivAt
  have hR : HasDerivAt (fun x => f.R (x,y))
      ((f.ray i).uR (f.r i) (f.s i) y) i.val := by
    convert! hm.fun_sub (hb.fun_mul ((f.theta_d i).sub_const y)) using 1
    unfold Start.uR r s
    change deriv f.m i - f.b i*deriv f.θ i - deriv f.b i*(f.θ i-y) = _
    ring
  exact h.unique (((hR.mul_const (sin y)).add (hb.mul_const (cos y))).prodMk
    (hR.mul_const (cos y)))

theorem top_chain (i : Height) : f.L (i,f.θ i) (1,deriv f.θ i) = (0,1) := by
  have h := (f.deriv_strip (p := (i,f.θ i)) i.2).comp_hasDerivAt i.val
    ((hasDerivAt_id' i.val).prodMk (f.theta_d i))
  apply h.unique
  apply ((hasDerivAt_const i.val f.a).prodMk (hasDerivAt_id' i.val)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show 0 < i.val from i.2)] with x hx
  exact f.top_eval ⟨x,hx⟩

end Family

theorem positive_line_deriv {g : ℝ → ℝ} {x d : ℝ} (hm : MonotoneOn g (Ioi 0))
    (hx : 0 < x) (hd : HasDerivAt g d x) : 0 ≤ d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp] with t ht
  exact mul_nonneg (inv_pos.mpr ht).le
    (sub_nonneg.mpr (hm hx (add_pos hx ht) (le_add_of_nonneg_right ht.le)))

namespace Family
variable (f : Family)

theorem regular (i : Height) {y : ℝ} (hy : y ∈ Ioc ((f.ray i).θ-(f.ray i).last) (f.ray i).θ) :
    0 < (f.ray i).J (f.r i) (f.s i) y := by
  have h := f.top_chain i
  rw [linear_pair, f.first, f.second,one_smul] at h
  have hU := congrArg Prod.fst h
  have hD := congrArg Prod.snd h
  let j := f.ray i
  change j.U (f.r i) (f.s i) j.θ + deriv f.θ i * j.G j.θ = 0 at hU
  change j.D (f.r i) (f.s i) j.θ + deriv f.θ i * j.P j.θ = 1 at hD
  apply j.determinant_pos hy
  · have hp := positive_line_deriv f.order i.2 (f.theta_d i)
    linarith only [hU,mul_nonneg hp (show 0 ≤ j.G j.θ by rw [j.Gtop]; exact j.pos.le)]
  · have he : j.J (f.r i) (f.s i) j.θ = j.G j.θ := by
      rw [Start.J]
      linear_combination j.G j.θ * hD - j.P j.θ * hU
    rw [he,j.Gtop]
    exact j.pos

end Family
end Henrot
#print axioms Henrot.Family.first
#print axioms Henrot.Family.second
#print axioms Henrot.Family.regular
end

/-! Every point below the initial line with positive height is reached.
No monotonicity statement about the terminal abscissa is needed. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology

namespace Start
variable (j : Start)

theorem radial (t : ℝ) :
    j.R t * cos j.θ = j.ξ + (j.ξ*tan j.θ - j.a)*t := by
  unfold R m b
  have h := j.cp
  field_simp
  ring

theorem small (v : ℝ) (h : j.θ < 0) :
    j.height v ≤ j.ξ + |j.a| * j.length := by
  rcases (j.elapsed_spec v).1.2.eq_or_lt with he|hl
  · rw [height, he, j.end_zero]
    exact add_nonneg j.pos.le (mul_nonneg (abs_nonneg _) j.lp.le)
  have hn := (j.elapsed_spec v).1.1
  have hm := (j.arc hn hl).1
  have hh : cos (j.angleAt (j.elapsed v)) ≤ cos j.θ := by
    rw [← cos_neg, ← cos_neg j.θ]
    unfold angleAt at hm ⊢
    exact cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h.le)
      (by linarith [pi_pos]) (by linarith)
  have ht : tan j.θ < 0 := by
    simpa only [tan_zero] using strictMonoOn_tan j.range
      (show (0:ℝ) ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by positivity⟩) h
  calc
    j.height v ≤ j.R (j.elapsed v) * cos j.θ :=
      mul_le_mul_of_nonneg_left hh (j.radius_pos hn hl).le
    _ = _ := j.radial (j.elapsed v)
    _ ≤ j.ξ + |j.a| * j.length := by
      have h₁ : j.ξ * tan j.θ - j.a ≤ |j.a| := by
        linarith only [mul_neg_of_pos_of_neg j.pos ht,neg_le_abs j.a]
      exact add_le_add_right (mul_le_mul h₁ (hl.le.trans j.last_le) hn (abs_nonneg _)) _


theorem large_strip {d c : ℝ} (hξ : 1 ≤ j.ξ) (_hd : 0 < d)
    (hm : (|tan j.θ| + |j.a|)*d ≤ 1/2) (hc : 0 < c)
    (hb : ∀ t ∈ Icc 0 d, c ≤ cos (j.θ-t)) :
    ∀ t ∈ Icc 0 d, c*(j.ξ/2) ≤ j.Z t := by
  intro t ht
  have h₁ : -(j.ξ*tan j.θ - j.a) ≤ j.ξ*(|tan j.θ| + |j.a|) := by
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (tan j.θ)) j.pos.le,
      mul_le_mul_of_nonneg_right hξ (abs_nonneg j.a),le_abs_self j.a]
  have h₂ := (mul_le_mul h₁ ht.2 ht.1
    (mul_nonneg j.pos.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))).trans
    (show j.ξ*(|tan j.θ| + |j.a|)*d ≤ j.ξ*(1/2) by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm j.pos.le)
  have hr : j.ξ/2 ≤ j.R t * cos j.θ := by rw [j.radial]; linarith
  have hp := pos_of_mul_pos_left (lt_of_lt_of_le (half_pos j.pos) hr) j.cp.le
  have hs := hr.trans (mul_le_of_le_one_right hp.le (cos_le_one _))
  rw [Z, mul_comm (j.R t)]
  exact mul_le_mul (hb _ ht) hs (half_pos j.pos).le (hc.le.trans (hb _ ht))

theorem height_of_strip {v d z H a : ℝ} (hd : 0 < d) (hz : 0 < z) (hH : z < H)
    (hm : a - v < H*d) (hs : ∀ t ∈ Icc 0 d, H ≤ j.Z t)
    (ha : j.a = a) : z < j.height v := by
  have he : d < j.last := by
    apply lt_of_not_ge
    intro hn
    have h := hs _ ⟨j.last_pos.le,hn⟩
    rw [j.end_zero] at h
    exact not_le.mpr (hz.trans hH) h
  obtain ⟨t,ht,hr⟩ := exists_hasDerivAt_eq_slope j.V (fun t => -j.Z t)
    hd j.VC.continuousOn (fun t _ => j.deriv_V t)
  rw [j.V_start, sub_zero, eq_div_iff hd.ne'] at hr
  have hdv : j.V d < v := by
    linarith only [hm,ha,hr,mul_le_mul_of_nonneg_right (hs t ⟨ht.1.le,ht.2.le⟩) hd.le]
  have ht' : j.V d < j.stop v := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    exact lt_min hdv (by
      have h := j.V_decreases (left_mem_Icc.mpr j.last_pos.le) ⟨hd.le,he.le⟩ hd
      rwa [j.V_start] at h)
  have he' : j.elapsed v ≤ d := by
    apply le_of_not_gt
    intro hn
    have hi := j.V_decreases ⟨hd.le,he.le⟩ (j.elapsed_spec v).1 hn
    rw [(j.elapsed_spec v).2] at hi
    exact not_le.mpr hi ht'.le
  exact hH.trans_le (hs _ ⟨(j.elapsed_spec v).1.1,he'⟩)

end Start
end Henrot
end

noncomputable section
namespace Henrot.Family
open Real Set Filter Topology
variable (f : Family)

theorem below (v : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ i : Height, (f.ray i).height v < z := by
  have hl : Tendsto (fun x => x + |f.a| * (f.θ x + π/2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.add ((f.low.add_const (π/2)).const_mul |f.a|)
  have hm : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨i, hi, hθ, h⟩ := (hm.and ((f.low.eventually
    (gt_mem_nhds (show -(π/2) < 0 by linarith [pi_pos]))).and
    (hl.eventually (gt_mem_nhds hz)))).exists
  exact ⟨⟨i,hi⟩, ((f.ray ⟨i,hi⟩).small v hθ).trans_lt h⟩

theorem fixed_strip {θ : ℝ} (hθ : θ ∈ Ioo (-(π/2)) (π/2)) (a : ℝ) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ (|tan θ| + |a|)*d ≤ 1/2 ∧
      ∀ t ∈ Icc 0 d, c ≤ cos (θ-t) := by
  let d := min ((θ+π/2)/2) (1/(2*(1+|tan θ| + |a|)))
  have hd : 0 < d := lt_min (by linarith [hθ.1]) (by positivity)
  have hm : (|tan θ| + |a|)*d ≤ 1/2 := by
    have ht := (le_div_iff₀ (show 0 < 2*(1+|tan θ| + |a|) by positivity)).mp
      (show d ≤ 1/(2*(1+|tan θ| + |a|)) from min_le_right _ _)
    linarith
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd.le)
    (f := fun t => cos (θ-t)) (continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn
  have hp : θ-t ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [ht.2.trans (min_le_left _ _),hθ.1], by linarith [ht.1,hθ.2]⟩
  exact ⟨cos (θ-t),d,cos_pos_of_mem_Ioo hp,hd,hm,fun _ h => ht' h⟩

theorem above (v : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ i : Height, z < (f.ray i).height v := by
  obtain ⟨M,θ,hM,hθ⟩ := f.high
  obtain ⟨c,d,hc,hd,hm,hb⟩ := fixed_strip (θ := θ)
    (by rw [← hθ M le_rfl]; exact f.arc M hM) f.a
  obtain ⟨x,hx⟩ := exists_gt (max (max M 1) (max (2*z/c) (2*(f.a-v)/(c*d))))
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  obtain ⟨hxM,hx1⟩ := max_lt_iff.mp hx₁
  obtain ⟨hxz,hxv⟩ := max_lt_iff.mp hx₂
  let i : Height := ⟨x,hM.trans hxM⟩
  have hθ' : (f.ray i).θ = θ := hθ x hxM.le
  have h := (f.ray i).large_strip (d := d) (c := c) hx1.le hd
    (by rw [hθ']; exact hm) hc (by rw [hθ']; exact hb)
  have hz' : z < c*(x/2) := by linarith only [(div_lt_iff₀ hc).mp hxz]
  have hv' : f.a-v < c*(x/2)*d := by linarith only [(div_lt_iff₀ (mul_pos hc hd)).mp hxv]
  exact ⟨i,(f.ray i).height_of_strip hd hz hz' hv' h rfl⟩

theorem covers {v z : ℝ} (hv : v ≤ f.a) (hz : 0 < z) :
    ∃ (i : Height) (t : ℝ), t ∈ Ico 0 (f.ray i).last ∧
      (f.ray i).V t = v ∧ (f.ray i).Z t = z := by
  obtain ⟨i,hi⟩ := f.below v hz
  obtain ⟨j,hj⟩ := f.above v hz
  let : PreconnectedSpace Height := Subtype.preconnectedSpace isPreconnected_Ioi
  obtain ⟨k,hk⟩ := intermediate_value_univ i j (f.Cheight v) (show z ∈ Icc
    ((f.ray i).height v) ((f.ray j).height v) from ⟨hi.le,hj.le⟩)
  have hp : 0 < (f.ray k).height v := hz.trans_eq hk.symm
  exact ⟨k, (f.ray k).elapsed v, ⟨((f.ray k).elapsed_spec v).1.1,
    (f.ray k).interior hp⟩, (f.ray k).reaches hv hp, hk⟩

end Henrot.Family
#print axioms Henrot.Family.covers
end

/-! The global angle is determined by the unique characteristic. -/
noncomputable section
namespace Henrot.Family
open Real Set
variable (f : Family)

def Domain := {p : ℝ × ℝ | p.1 ≤ f.a ∧ 0 < p.2}

theorem exists_index {p : ℝ × ℝ} (hp : p ∈ f.Domain) :
    ∃ i : Height, (f.ray i).height p.1 = p.2 := by
  obtain ⟨i,t,ht,he,hz⟩ := f.covers hp.1 hp.2
  refine ⟨i,?_⟩
  rw [← he,Start.height,(f.ray i).elapsed_of_time ⟨ht.1,ht.2.le⟩]
  exact hz

open Classical in
def index (p : ℝ × ℝ) : Height :=
  if h : p ∈ f.Domain then (f.exists_index h).choose else ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

def φ (p : ℝ × ℝ) := (f.ray (f.index p)).phase p.1

theorem index_height {p : ℝ × ℝ} (hp : p ∈ f.Domain) :
    (f.ray (f.index p)).height p.1 = p.2 := by
  rw [index,dite_eq_left hp]; exact (f.exists_index hp).choose_spec

theorem index_pos {p : ℝ × ℝ} (hp : p ∈ f.Domain) :
    0 < (f.ray (f.index p)).height p.1 := hp.2.trans_eq (f.index_height hp).symm

theorem strict {v : ℝ} {i j : Height} (hv : v ≤ f.a) (hi : 0 < (f.ray i).height v)
    (hj : 0 < (f.ray j).height v) (h : i < j) :
    (f.ray i).height v < (f.ray j).height v :=
  Start.ordered (j := f.ray i) (k := f.ray j) rfl
    (f.order i.2 j.2 h.le) h hv hi hj

theorem unique {p : ℝ × ℝ} (hp : p ∈ f.Domain) {i : Height}
    (hi : (f.ray i).height p.1 = p.2) : f.index p = i := by
  have h := f.index_pos hp
  have h' := hp.2.trans_eq hi.symm
  have he := (f.index_height hp).trans hi.symm
  rcases lt_trichotomy (f.index p) i with h₁|h₁|h₁
  · exact False.elim ((f.strict hp.1 h h' h₁).ne he)
  · exact h₁
  exact False.elim ((f.strict hp.1 h' h h₁).ne he.symm)

theorem on_ray {i : Height} {t : ℝ} (ht : t ∈ Ico 0 (f.ray i).last) :
    f.φ ((f.ray i).V t,(f.ray i).Z t) = (f.ray i).angleAt t := by
  have h := (f.ray i).V_decreases.antitoneOn (left_mem_Icc.mpr (f.ray i).last_pos.le)
    ⟨ht.1,ht.2.le⟩ ht.1
  rw [Start.V_start] at h
  have hp : ((f.ray i).V t,(f.ray i).Z t) ∈ f.Domain :=
    ⟨h,(f.ray i).height_pos ht.1 ht.2⟩
  have he := (f.ray i).elapsed_of_time (t := t) ⟨ht.1,ht.2.le⟩
  rw [φ,f.unique hp (i := i) (by change (f.ray i).Z ((f.ray i).elapsed ((f.ray i).V t)) = (f.ray i).Z t; rw [he]),Start.phase]
  exact congrArg _ he

theorem trace {z : ℝ} (hz : 0 < z) : f.φ (f.a,z) = f.θ z := by
  let i : Height := ⟨z,hz⟩
  have h := f.on_ray (i := i) (t := 0) ⟨le_rfl,(f.ray i).last_pos⟩
  rw [Start.V_start,Start.Z_start,Start.angleAt,sub_zero] at h
  exact h

theorem φ_range {p : ℝ × ℝ} (hp : p ∈ f.Domain) :
    f.φ p ∈ Ioo (-(π/2)) (π/2) :=
  (f.ray (f.index p)).phase_range (f.index_pos hp)

theorem φ_le {p : ℝ × ℝ} (_hp : p ∈ f.Domain) : f.φ p ≤ f.θ (f.index p) := by
  exact sub_le_self _ (((f.ray (f.index p)).elapsed_spec p.1).1.1)

theorem φ_mono {v : ℝ} (hv : v ≤ f.a) :
    MonotoneOn (fun z => f.φ (v,z)) (Ioi 0) := by
  intro x hx y hy h
  change f.φ (v,x) ≤ f.φ (v,y)
  rcases h.eq_or_lt with e|h
  · rw [e]
  rcases hv.eq_or_lt with e|hv
  · rw [e,f.trace hx,f.trace hy]
    exact f.order hx hy h.le
  have hx' : (v,x) ∈ f.Domain := ⟨hv.le,hx⟩
  have hy' : (v,y) ∈ f.Domain := ⟨hv.le,hy⟩
  let i := f.index (v,x)
  let j := f.index (v,y)
  have hi : 0 < (f.ray i).height v := f.index_pos hx'
  have hj : 0 < (f.ray j).height v := f.index_pos hy'
  have he : (f.ray i).height v < (f.ray j).height v := by
    unfold i j
    change (f.ray (f.index (v,x))).height (v,x).1 < (f.ray (f.index (v,y))).height (v,y).1
    rw [f.index_height hx',f.index_height hy']
    exact h
  have hij : i < j := by
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · exact h₁
    · rw [h₁] at he; exact False.elim (he.ne rfl)
    exact False.elim (not_le.mpr he (f.strict hv.le hj hi h₁).le)
  have h₁ : (f.ray i).V (f.ray i).last < v := (f.ray i).past_end hv.le hi
  have h₂ : (f.ray j).V (f.ray j).last < v := (f.ray j).past_end hv.le hj
  refine (Start.phase_gap (j := f.ray i) (k := f.ray j) rfl
    (f.order i.2 j.2 hij.le) hv h₁ ?_).le
  intro w hw
  exact f.strict hw.2 (((f.ray i).positive_iff hw.2).mpr (h₁.trans hw.1))
    (((f.ray j).positive_iff hw.2).mpr (h₂.trans hw.1)) hij

end Henrot.Family
#print axioms Henrot.Family.unique
#print axioms Henrot.Family.on_ray
#print axioms Henrot.Family.trace
#print axioms Henrot.Family.φ_mono
end

/-! A smooth local inverse even at the initial line. Validity of its
phase follows from the positivity of the image height and a direct
check of the portion of the parametrization above the initial line. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

theorem pair_equiv {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {a b c d : ℝ}
    (h₁ : L (1,0) = (a,b)) (h₂ : L (0,1) = (c,d)) (hd : b*c-a*d ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
  have he (x y : ℝ) : L (x,y) = (x*a+y*c,x*b+y*d) := by
    rw [linear_pair,h₁,h₂]; rfl
  have hker : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    change L (x, y) = 0 at h
    rw [he] at h
    have hx : x*a+y*c = 0 := congrArg Prod.fst h
    have hy : x*b+y*d = 0 := congrArg Prod.snd h
    apply Prod.ext
    · change x = 0
      apply (mul_eq_zero.mp (show x*(b*c-a*d) = 0 from ?_)).resolve_right hd
      linear_combination c * hy - d * hx
    · change y = 0
      apply (mul_eq_zero.mp (show y*(b*c-a*d) = 0 from ?_)).resolve_right hd
      linear_combination b * hx - a * hy
  have hsurj : LinearMap.range L.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨x,y⟩
    refine ⟨((y*c-x*d)/(b*c-a*d),(b*x-a*y)/(b*c-a*d)),?_⟩
    change L ((y*c-x*d)/(b*c-a*d),(b*x-a*y)/(b*c-a*d)) = (x,y)
    rw [he]
    apply Prod.ext <;> simp only [div_mul_eq_mul_div, ← add_div] <;>
      apply (div_eq_iff hd).2 <;> ring
  exact ⟨ContinuousLinearEquiv.ofBijective L hker hsurj,rfl⟩

namespace Start
variable (j : Start)

theorem before_end {y : ℝ} (h : y ∈ Ioo (-(π/2)) (π/2)) (hg : 0 < j.G y) :
    j.θ-y < j.last := by
  have hp : 0 < j.R (j.θ-y) := by
    rw [G,Z,angleAt,sub_sub_cancel] at hg
    exact pos_of_mul_pos_left hg (cos_pos_of_mem_Ioo h).le
  have h₁ : j.θ-y < j.length := by unfold length; linarith [h.1]
  rw [last,lt_div_iff₀ j.dp]
  rcases le_total (j.b*j.length) j.m with he|he
  · rw [max_eq_left he, mul_comm]
    exact mul_lt_mul_of_pos_left h₁ j.mp
  · rw [max_eq_right he,← mul_assoc,mul_comm _ j.b]
    exact mul_lt_mul_of_pos_right (sub_pos.mp hp) j.lp

theorem above_top {y : ℝ} (h : y ∈ Ioo (-(π/2)) (π/2)) (hg : 0 < j.G y)
    (hy : j.θ < y) : j.a < j.F y := by
  have hp : 0 < j.R (j.θ-y) := by
    rw [G,Z,angleAt,sub_sub_cancel] at hg
    exact pos_of_mul_pos_left hg (cos_pos_of_mem_Ioo h).le
  have hF : Continuous j.F := continuous_iff_continuousAt.mpr fun u => (j.Fd u).continuousAt
  have hm : StrictMonoOn j.F (Icc j.θ y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [(j.Fd u).deriv,G,Z,angleAt,sub_sub_cancel]
    apply mul_pos _ (cos_pos_of_mem_Ioo
      (show u ∈ Ioo (-(π/2)) (π/2) from ⟨j.range.1.trans hu.1,hu.2.trans h.2⟩))
    rcases le_total 0 j.b with hb|hb
    · exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hu.1.le)).trans_lt j.mp)
    · exact sub_pos.mpr ((mul_le_mul_of_nonpos_left
        (sub_le_sub_left hu.2.le j.θ) hb).trans_lt (sub_pos.mp hp))
  rw [← j.Ftop]
  exact hm (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy

end Start

namespace Family
variable (f : Family)

theorem phase_strip {p : ℝ × ℝ} (hi : 0 < p.1) (ha : p.2 ∈ Ioo (-(π/2)) (π/2))
    (hp : f.strip p ∈ f.Domain) : f.φ (f.strip p) = p.2 := by
  let i : Height := ⟨p.1,hi⟩
  let j := f.ray i
  have he : f.strip p = (j.F p.2,j.G p.2) := f.evaluation i p.2
  rw [he] at hp ⊢
  have h : p.2 ≤ j.θ := le_of_not_gt fun h' =>
    not_le.mpr (j.above_top ha hp.2 h') hp.1
  have ht : j.θ-p.2 ∈ Ico 0 j.last :=
    ⟨sub_nonneg.mpr h,j.before_end ha hp.2⟩
  exact (f.on_ray (i := i) ht).trans (sub_sub_cancel _ _)

theorem regular_chart (i : Height) {y : ℝ}
    (hy : y ∈ Ioc ((f.ray i).θ-(f.ray i).last) (f.ray i).θ) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt f.strip (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (i,y) := by
  obtain ⟨e,he⟩ := pair_equiv (f.first i y) (f.second i y) (f.regular i hy).ne'
  exact ⟨e,by rw [he]; exact f.deriv_strip i.2⟩

theorem preimage {p : ℝ × ℝ} (hp : p ∈ f.Domain) :
    ∃ i : Height, f.φ p ∈ Ioc ((f.ray i).θ-(f.ray i).last) (f.ray i).θ ∧
      f.strip (i,f.φ p) = p := by
  let i := f.index p
  let j := f.ray i
  have h : 0 < j.height p.1 := f.index_pos hp
  have ht : f.φ p = j.θ-j.elapsed p.1 := rfl
  refine ⟨i,⟨?_,f.φ_le hp⟩,?_⟩
  · rw [ht]
    exact sub_lt_sub_left (j.interior h) _
  · rw [f.evaluation,ht]
    change (j.F (j.θ-j.elapsed p.1),j.G (j.θ-j.elapsed p.1)) = _
    rw [Start.F,Start.G,sub_sub_cancel,j.reaches hp.1 h]
    exact Prod.ext rfl (f.index_height hp)

end Family
end Henrot
#print axioms Henrot.Family.phase_strip
#print axioms Henrot.Family.regular_chart
#print axioms Henrot.Family.preimage
end

/-! The characteristic Cauchy problem. Smoothness up to the initial
line is witnessed by a local smooth extension at each point.
The differential equation is proved for that extension, including on
the initial line. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

theorem regular_inverse {S : (ℝ × ℝ) → (ℝ × ℝ)} {p : ℝ × ℝ}
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)} (h : ContDiffAt ℝ ∞ S p)
    (he : HasFDerivAt S (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p) :
    ∃ T : (ℝ × ℝ) → (ℝ × ℝ), ContDiffAt ℝ ∞ T (S p) ∧ T (S p) = p ∧
      (∀ᶠ q in 𝓝 (S p), S (T q) = q) ∧ (∀ᶠ u in 𝓝 p, T (S u) = u) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let H := h.toOpenPartialHomeomorph S he hn
  refine ⟨h.localInverse he hn, h.to_localInverse he hn,
    h.localInverse_apply_image he hn,?_,?_⟩
  · filter_upwards [H.open_target.mem_nhds
      (h.image_mem_toOpenPartialHomeomorph_target he hn)] with q hq
    exact H.right_inv hq
  · filter_upwards [H.open_source.mem_nhds
      (h.mem_toOpenPartialHomeomorph_source he hn)] with u hu
    exact H.left_inv hu

namespace Family
variable (f : Family)

theorem extension {p : ℝ × ℝ} (hp : p ∈ f.Domain) :
    ∃ g : (ℝ × ℝ) → ℝ, ContDiffAt ℝ ∞ g p ∧
      (∀ᶠ q in 𝓝 p, q ∈ f.Domain → g q = f.φ q) ∧
      fderiv ℝ g p (p.2, p.1-2*p.2*tan (f.φ p)) = 1 := by
  obtain ⟨i,hi,he⟩ := f.preimage hp
  obtain ⟨e,hd⟩ := f.regular_chart i hi
  obtain ⟨T,hs,ht,hr,hl⟩ := regular_inverse (f.smooth_strip (p := (i.val,f.φ p)) i.2) hd
  rw [he] at hs ht hr
  let g := fun q => (T q).2
  have hg : ContDiffAt ℝ ∞ g p := hs.snd
  refine ⟨g,hg,?_,?_⟩
  · have h₁ : 0 < (T p).1 := by rw [ht]; exact i.2
    have h₂ : (T p).2 ∈ Ioo (-(π/2)) (π/2) := by rw [ht]; exact f.φ_range hp
    have hc : ContinuousAt T p := hs.continuousAt
    filter_upwards [hr, hc.fst.preimage_mem_nhds (lt_mem_nhds h₁),
      hc.snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds h₂)] with q hq h₃ h₄ hq'
    have h₅ : f.strip (T q) ∈ f.Domain := by rwa [hq]
    have h₆ := f.phase_strip (p := T q) h₃ h₄ h₅
    rw [hq] at h₆
    exact h₆.symm
  · let j := f.ray i
    have h₁ : ContinuousAt (fun y : ℝ => (i.val,y)) (f.φ p) := by fun_prop
    have h₂ : (fun y => g (j.F y,j.G y)) =ᶠ[𝓝 (f.φ p)] fun y => y := by
      filter_upwards [h₁.preimage_mem_nhds hl] with y hy
      change T (f.strip (i.val,y)) = (i.val,y) at hy
      rw [f.evaluation] at hy
      exact congrArg Prod.snd hy
    have he' : (j.F (f.φ p),j.G (f.φ p)) = p := (f.evaluation i _).symm.trans he
    have hv : j.F (f.φ p) = p.1 := congrArg Prod.fst he'
    have hz : j.G (f.φ p) = p.2 := congrArg Prod.snd he'
    have h₃ := (hg.differentiableAt (by simp)).hasFDerivAt
    have h₄ : HasFDerivAt g (fderiv ℝ g p) (j.F (f.φ p),j.G (f.φ p)) :=
      by rw [he']; exact h₃
    have h₅ := h₄.comp_hasDerivAt (f.φ p) ((j.Fd _).prodMk (j.Gd _))
    have h₆ := h₅.unique ((hasDerivAt_id' (f.φ p)).congr_of_eventuallyEq h₂)
    rw [j.Peq (cos_pos_of_mem_Ioo (f.φ_range hp)).ne',hv,hz] at h₆
    exact h₆


theorem traceflow {p : ℝ × ℝ} (hp : p ∈ f.Domain) :
    ∃ g : (ℝ × ℝ) → ℝ, ContDiffAt ℝ ∞ g p ∧
      (∀ᶠ q in 𝓝 p, q ∈ f.Domain → g q = f.φ q) ∧
      p.2 * fderiv ℝ g p (1,0) + (p.1-2*p.2*tan (f.φ p)) * fderiv ℝ g p (0,1) = 1 ∧
      0 ≤ fderiv ℝ g p (0,1) := by
  obtain ⟨g,hg,he,hD⟩ := f.extension hp
  refine ⟨g,hg,he,?_,?_⟩
  · rw [show (p.2,p.1-2*p.2*tan (f.φ p)) =
        p.2 • ((1,0) : ℝ × ℝ) + (p.1-2*p.2*tan (f.φ p)) • ((0,1) : ℝ × ℝ)
        by simp,map_add,map_smul,map_smul] at hD
    exact hD
  · have h := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    refine positive_line_deriv (f.φ_mono hp.1) hp.2 (h.congr_of_eventuallyEq ?_)
    have hc : ContinuousAt (fun z : ℝ => (p.1,z)) p.2 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds he,lt_mem_nhds hp.2] with z hz hpz
    exact (hz ⟨hp.1,hpz⟩).symm

end Family
end Henrot
#print axioms Henrot.Family.extension
#print axioms Henrot.Family.traceflow
end

/-! A smooth positive trace multiplier tending to zero at the critical
set, and a separate smooth gate vanishing in a whole neighborhood. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

theorem transition_mono : Monotone smoothTransition := by
  have h : Monotone expNegInvGlue := by
    intro x y hxy
    rcases le_or_gt x 0 with h|h
    · rw [expNegInvGlue.zero_of_nonpos h]
      exact expNegInvGlue.nonneg _
    have h' := h.trans_le hxy
    simp only [expNegInvGlue,ite_eq_right (not_le.mpr h),ite_eq_right (not_le.mpr h')]
    exact exp_le_exp.mpr (neg_le_neg (by simpa only [one_div] using one_div_le_one_div_of_le h hxy))
  intro x y hxy
  rw [smoothTransition,smoothTransition,div_le_div_iff₀
    (smoothTransition.pos_denom x) (smoothTransition.pos_denom y)]
  linarith only [mul_le_mul (h hxy) (h (sub_le_sub_left hxy 1))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)]

def mask (n : ℕ) (s : ℝ) := smoothTransition (((n:ℝ)+1)*s)

theorem mask_smooth (n : ℕ) : ContDiff ℝ ∞ (mask n) :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem mask_monotone (n : ℕ) : Monotone (mask n) :=
  fun _ _ h => transition_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem mask_zero (n : ℕ) : mask n 0 = 0 := by
  rw [mask,mul_zero,smoothTransition.zero]

theorem mask_pos (n : ℕ) {s : ℝ} (hs : 0 < s) : 0 < mask n s :=
  smoothTransition.pos_of_pos (mul_pos (by positivity) hs)

theorem mask_le (n : ℕ) (s : ℝ) : mask n s ≤ 1 := smoothTransition.le_one _

theorem mask_large (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : mask n x = 1 := by
  apply smoothTransition.one_of_one_le
  exact hx.trans (le_mul_of_one_le_left (zero_le_one.trans hx) (by simp))

theorem dilation {s u : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, u < ((n:ℝ)+1)*s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (u/s))] with n hn
  exact (div_lt_iff₀ hs).mp (hn.trans (lt_add_one _))

theorem mask_full {s : ℝ} (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, mask n s = 1 :=
  (dilation (u := 1) hs).mono fun _ h => smoothTransition.one_of_one_le h.le

def curtain (u : ℝ) := smoothTransition (u-1)
def gateFun (n : ℕ) (s : ℝ) := curtain (((n:ℝ)+1)*s)

theorem curtain_smooth : ContDiff ℝ 1 curtain :=
  smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem curtain_low {u : ℝ} (hu : u ≤ 1) : curtain u = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu)

theorem curtain_high {u : ℝ} (hu : 2 ≤ u) : curtain u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem curtain_below {u : ℝ} (hu : u < 1) : deriv curtain u = 0 := by
  have h : curtain =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hu] with x hx
    exact curtain_low hx.le
  exact (h.deriv_eq).trans (deriv_const _ _)

theorem curtain_above {u : ℝ} (hu : 2 < u) : deriv curtain u = 0 := by
  have h : curtain =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hu] with x hx
    exact curtain_high hx.le
  exact (h.deriv_eq).trans (deriv_const _ _)

theorem gate_deriv (n : ℕ) (s : ℝ) :
    deriv (gateFun n) s = deriv curtain (((n:ℝ)+1)*s) * ((n:ℝ)+1) := by
  have h := ((curtain_smooth.differentiable one_ne_zero
    (((n:ℝ)+1)*s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul ((n:ℝ)+1))).deriv
  simpa only [mul_one] using! h

theorem gate_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n s, |s * deriv (gateFun n) s| ≤ C := by
  have h : Continuous fun u => |u * deriv curtain u| :=
    (continuous_id.mul (curtain_smooth.continuous_deriv le_rfl)).abs
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (1:ℝ) ≤ 2 by norm_num)) h.continuousOn
  refine ⟨|x * deriv curtain x|,abs_nonneg _,fun n s => ?_⟩
  rw [gate_deriv,show s * (deriv curtain (((n:ℝ)+1)*s) * ((n:ℝ)+1)) =
    (((n:ℝ)+1)*s)*deriv curtain (((n:ℝ)+1)*s) by ring]
  rcases lt_or_ge (((n:ℝ)+1)*s) 1 with h₁|h₁
  · rw [curtain_below h₁,mul_zero,abs_zero]; exact abs_nonneg _
  rcases lt_or_ge 2 (((n:ℝ)+1)*s) with h₂|h₂
  · rw [curtain_above h₂,mul_zero,abs_zero]; exact abs_nonneg _
  exact hx (show (((n:ℝ)+1)*s) ∈ Icc 1 2 from ⟨h₁,h₂⟩)

def smoothGate : Gate where
  χ := gateFun
  C := gate_bound.choose
  nonneg := gate_bound.choose_spec.1
  mem := fun _ _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  smooth := fun _ => curtain_smooth.comp (contDiff_const.mul contDiff_id)
  small := by
    intro n
    refine ⟨1/((n:ℝ)+1), by positivity, fun s hs => curtain_low ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hs
  slope := gate_bound.choose_spec.2
  limit := by
    intro s hs
    filter_upwards [dilation (u := 2) hs] with n hn
    exact ⟨curtain_high hn.le,by rw [gate_deriv,curtain_above hn,zero_mul]⟩

end Henrot
#print axioms Henrot.transition_mono
#print axioms Henrot.mask_full
#print axioms Henrot.smoothGate
end

/-! Genuine matched smooth Cauchy data, with no selected inverse
hypothesis. Smoothness uses the local inverse theorem for B, whose
derivative is strictly positive. -/
noncomputable section
namespace Henrot
open Real Set Filter Topology
open scoped ContDiff

theorem smooth_B : ContDiff ℝ ∞ B :=
  contDiff_const.add (contDiff_id.mul (contDiff_arctan.add contDiff_const))

theorem lift_B {g f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (he : ∀ᶠ s in 𝓝 x, B (g s) = f s) : ContDiffAt ℝ ∞ g x := by
  have h := smooth_B.contDiffAt (x := g x)
  have h' := (derivB (g x)).hasFDerivAt_equiv (dB_pos _).ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let H := h.toOpenPartialHomeomorph B h' hn
  let T := h.localInverse h' hn
  have hT : ContDiffAt ℝ ∞ T (f x) := by
    rw [← he.self_of_nhds]
    exact h.to_localInverse h' hn
  have h₁ : ∀ᶠ y in 𝓝 (f x), B (T y) = y := by
    rw [← he.self_of_nhds]
    filter_upwards [H.open_target.mem_nhds
      (h.image_mem_toOpenPartialHomeomorph_target h' hn)] with y hy
    exact H.right_inv hy
  apply (hT.comp x hf).congr_of_eventuallyEq
  filter_upwards [he,hf.continuousAt.preimage_mem_nhds h₁] with y hy hy'
  exact B_strictMono.injective (hy.trans (Eq.symm hy'))

def scaled (n : ℕ) (t z : ℝ) :=
  if h : 0 < z then (has_scaled_tangent t (mask_pos n h) (mask_le n z)).exists.choose else t

theorem scaled_eq (n : ℕ) (t : ℝ) {z : ℝ} (hz : 0 < z) :
    B (scaled n t z) = mask n z * B t := by
  rw [scaled,dite_eq_left hz]
  exact (has_scaled_tangent t (mask_pos n hz) (mask_le n z)).exists.choose_spec

theorem scaled_smooth (n : ℕ) (t : ℝ) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ ∞ (scaled n t) z := by
  apply lift_B (f := fun z => mask n z * B t)
    ((mask_smooth n).contDiffAt.mul contDiffAt_const)
  filter_upwards [lt_mem_nhds hz] with y hy
  exact scaled_eq n t hy

theorem scaled_mono (n : ℕ) (t : ℝ) : MonotoneOn (scaled n t) (Ioi 0) := by
  intro x hx y hy h
  rw [← B_strictMono.le_iff_le,scaled_eq n t hx,scaled_eq n t hy]
  exact mul_le_mul_of_nonneg_right (mask_monotone n h) (B_pos t).le

theorem scaled_low (n : ℕ) (t : ℝ) : Tendsto (scaled n t) (𝓝[>] 0) atBot := by
  have h : Tendsto (fun x => mask n x * B t) (𝓝[>] 0) (𝓝 0) := by
    have h' := ((mask_smooth n).continuous.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [mask_zero,zero_mul] using h'.mul_const (B t)
  apply tendsto_atBot.mpr
  intro r
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds (B_pos r))] with x hx hh
  rw [← B_strictMono.le_iff_le,scaled_eq n t hx]
  exact hh.le

theorem scaled_high (n : ℕ) (t : ℝ) {x : ℝ} (hx : 1 ≤ x) : scaled n t x = t := by
  apply B_strictMono.injective
  rw [scaled_eq n t (zero_lt_one.trans_le hx),mask_large n hx,one_mul]

def foliation (n : ℕ) (a t : ℝ) : Family where
  a := a
  θ := fun z => arctan (scaled n t z)
  smooth := fun _ hz => contDiff_arctan.contDiffAt.comp _ (scaled_smooth n t hz)
  order := fun _ hx _ hy h => arctan_strictMono.monotone (scaled_mono n t hx hy h)
  arc := fun _ _ => ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
  low := tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds |>.comp (scaled_low n t)
  high := ⟨1,arctan t,zero_lt_one,fun _ hx => congrArg arctan (scaled_high n t hx)⟩

theorem trace_scaled (n : ℕ) (a t : ℝ) {x : ℝ} (hx : 0 < x) :
    tan ((foliation n a t).φ (a,x)) = scaled n t x := by
  rw [show (foliation n a t).φ (a,x) = arctan (scaled n t x) from
    (foliation n a t).trace hx, tan_arctan]

theorem trace_matched (n : ℕ) (a t : ℝ) {z : ℝ} (hz : 0 < z) :
    Matches t (mask n z) (tan ((foliation n a t).φ (a,z)))
      (tan ((foliation n (-a) (-t)).φ (-a,z))) := by
  rw [trace_scaled n a t hz,trace_scaled n (-a) (-t) hz]
  exact ⟨mask_pos n hz,mask_le n z,scaled_eq n t hz,scaled_eq n (-t) hz⟩

end Henrot
#print axioms Henrot.lift_B
#print axioms Henrot.foliation
#print axioms Henrot.trace_matched
end

/-! Actual interior derivatives of the transported tangent. -/
noncomputable section
namespace Henrot.Family
open Real Set Filter Topology
open scoped ContDiff
variable (f : Family)

def interiorDomain := {p : ℝ × ℝ | p.1 < f.a ∧ 0 < p.2}
def slope (p : ℝ × ℝ) := tan (f.φ p)
def tv (p : ℝ × ℝ) := fderiv ℝ f.slope p (1,0)
def tz (p : ℝ × ℝ) := fderiv ℝ f.slope p (0,1)

theorem interior_mem {p : ℝ × ℝ} (hp : p ∈ f.interiorDomain) : p ∈ f.Domain :=
  ⟨hp.1.le,hp.2⟩

theorem φ_data {p : ℝ × ℝ} (hp : p ∈ f.interiorDomain) :
    ContDiffAt ℝ ∞ f.φ p ∧ p.2 * fderiv ℝ f.φ p (1,0) +
      (p.1-2*p.2*f.slope p)*fderiv ℝ f.φ p (0,1) = 1 ∧ 0 ≤ fderiv ℝ f.φ p (0,1) := by
  obtain ⟨g,hg,he,hc,hs⟩ := f.traceflow (f.interior_mem hp)
  have h : f.φ =ᶠ[𝓝 p] g := by
    filter_upwards [he,continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds hp.1),
      continuous_snd.continuousAt.preimage_mem_nhds (lt_mem_nhds hp.2)] with q hq hv hz
    exact (hq ⟨hv.le,hz⟩).symm
  rw [h.fderiv_eq]
  exact ⟨hg.congr_of_eventuallyEq h,hc,hs⟩

theorem slope_smooth {p : ℝ × ℝ} (hp : p ∈ f.interiorDomain) :
    ContDiffAt ℝ ∞ f.slope p :=
  (contDiffAt_tan.mpr (cos_pos_of_mem_Ioo (f.φ_range (f.interior_mem hp))).ne').comp p
    (f.φ_data hp).1

theorem transport {p : ℝ × ℝ} (hp : p ∈ f.interiorDomain) :
    p.2 * f.tv p + (p.1-2*p.2*f.slope p)*f.tz p = 1 + f.slope p^2 ∧ 0 ≤ f.tz p := by
  obtain ⟨h,hc,hs⟩ := f.φ_data hp
  have hd : HasDerivAt tan (1 + f.slope p ^ 2) (f.φ p) := by
    simpa only [slope,mul_one] using angle_derivative (hasDerivAt_id' (f.φ p))
      (cos_pos_of_mem_Ioo (f.φ_range (f.interior_mem hp))).ne'
  have he : fderiv ℝ f.slope p = (1 + f.slope p ^ 2) • fderiv ℝ f.φ p :=
    (hd.comp_hasFDerivAt p (h.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [tv,tz,he,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul]
  exact tangent_characteristic hc hs

end Henrot.Family
#print axioms Henrot.Family.slope_smooth
#print axioms Henrot.Family.transport
end

/-! Directional chain rules for the actual Euclidean transport field. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology
open scoped ContDiff
variable {n : ℕ} {x : Point n} {u v t : Point n → ℝ} (h : ℝ) (i : Fin n)

def line (x : Point n) (s : ℝ) := x + s • axis h i

theorem line_zero (x : Point n) : line h i x 0 = x := by simp [line]

theorem along (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun s => u (line h i x s)) (D h i u x) 0 := by
  have hl : HasDerivAt (line h i x) (axis h i) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const
      (axis h i)).const_add x)
  have hh : HasFDerivAt u (fderiv ℝ u x) (line h i x 0) := by
    rw [line_zero]; exact hu.hasFDerivAt
  exact hh.comp_hasDerivAt _ hl

theorem coeff_diff (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (ht : DifferentiableAt ℝ t x) :
    DifferentiableAt ℝ (fun y => F (u y) (v y) (t y)) x ∧
    DifferentiableAt ℝ (fun y => G (v y) (t y)) x := by
  have hb := ((derivB (t x)).comp_hasFDerivAt x ht.hasFDerivAt).differentiableAt
  have hc := ((derivC (t x)).comp_hasFDerivAt x ht.hasFDerivAt).differentiableAt
  unfold F G
  simp only [div_eq_mul_inv]
  exact ⟨(hc.mul hv).add ((hu.mul hb).mul (differentiableAt_const _)),
    (hv.neg.mul hb).mul (differentiableAt_const _)⟩

theorem D_coeff (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (ht : DifferentiableAt ℝ t x) :
    D h i (fun y => F (u y) (v y) (t y)) x =
      Fdot (u x) (v x) (t x) (D h i u x) (D h i v x) (D h i t x) ∧
    D h i (fun y => G (v y) (t y)) x =
      Gdot (v x) (t x) (D h i v x) (D h i t x) := by
  have hd := coeff_diff hu hv ht
  have he := field_derivatives (along h i hu) (along h i hv) (along h i ht)
  simp only [line_zero] at he
  exact ⟨(along h i hd.1).unique he.1,(along h i hd.2).unique he.2⟩

variable (f : Family)
def tangent (u v : Point n → ℝ) (x : Point n) := f.slope (u x,v x)
def U (u v : Point n → ℝ) (x : Point n) := F (u x) (v x) (tangent f u v x)
def W (u v : Point n → ℝ) (x : Point n) := G (v x) (tangent f u v x)

theorem tangent_diff (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hp : (u x,v x) ∈ f.interiorDomain) : DifferentiableAt ℝ (tangent f u v) x :=
  ((f.slope_smooth hp).differentiableAt (by simp)).comp x (hu.prodMk hv)

theorem D_tangent (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hp : (u x,v x) ∈ f.interiorDomain) :
    D h i (tangent f u v) x =
      D h i u x * f.tv (u x,v x) + D h i v x * f.tz (u x,v x) := by
  have ht := (f.slope_smooth hp).differentiableAt (by simp)
  have hd : fderiv ℝ (tangent f u v) x =
      (fderiv ℝ f.slope (u x,v x)).comp
        ((fderiv ℝ u x).prod (fderiv ℝ v x)) :=
    (ht.hasFDerivAt.comp x (hu.hasFDerivAt.prodMk hv.hasFDerivAt)).fderiv
  rw [D,hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  change (fderiv ℝ f.slope (u x,v x)) (D h i u x,D h i v x) = _
  rw [show (D h i u x,D h i v x) =
      D h i u x • ((1,0) : ℝ × ℝ) + D h i v x • ((0,1) : ℝ × ℝ) by simp,
    map_add,map_smul,map_smul]
  rfl

theorem D_UW (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hp : (u x,v x) ∈ f.interiorDomain) :
    D h i (U f u v) x =
      Fdot (u x) (v x) (tangent f u v x) 1 0 (f.tv (u x,v x)) * D h i u x +
      Fdot (u x) (v x) (tangent f u v x) 0 1 (f.tz (u x,v x)) * D h i v x ∧
    D h i (W f u v) x =
      Gdot (v x) (tangent f u v x) 0 (f.tv (u x,v x)) * D h i u x +
      Gdot (v x) (tangent f u v x) 1 (f.tz (u x,v x)) * D h i v x := by
  have h₁ := D_coeff h i hu hv (tangent_diff f hu hv hp)
  rw [D_tangent h i f hu hv hp] at h₁
  unfold U W
  rw [h₁.1,h₁.2]
  unfold Fdot Gdot
  constructor <;> ring

end Henrot.Euclid
#print axioms Henrot.Euclid.D_tangent
#print axioms Henrot.Euclid.D_UW
end

/-! From the Euclidean field itself to the divergence and its cutoff
correction. The input equation is Δu = −u in normalized coordinates. -/
noncomputable section
namespace Henrot.Euclid
open Real Set Filter Topology
open scoped ContDiff
variable {n : ℕ} {x : Point n} {u v : Point n → ℝ} (h : ℝ)
abbrev Vector (n : ℕ) := Fin n → Point n → ℝ

def div (X : Vector n) (x : Point n) := ∑ i, D h i (X i) x
def dot (X : Vector n) (N : Point n) (x : Point n) := ∑ i, X i x * N i
def mix (u v : Point n → ℝ) (x : Point n) := ∑ i, D h i u x * D h i v x

theorem mix_uz (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) :
    mix h u (z h u) x = z h u x * Hrad (e h u x) (M h u x) := by
  unfold mix Hrad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_radial h i hu hz,e]
  field_simp

theorem sq_z (hu : ContDiffAt ℝ ∞ u x) (hz : 0 < z h u x) :
    sq h (z h u) x = gradSq (e h u x) (M h u x) := by
  unfold sq gradSq
  simp_rw [D_radial h _ hu hz]

variable (f : Family)
def X (u : Point n → ℝ) : Vector n :=
  fun i y => U f u (z h u) y * D h i u y + W f u (z h u) y * D h i (z h u) y

def jet (u : Point n → ℝ) (x : Point n) : Jet n where
  v := u x
  t := tangent f u (z h u) x
  tv := f.tv (u x,z h u x)
  tz := f.tz (u x,z h u x)
  e := e h u x
  M := M h u x
  R := 0
  Lv := lap h u x
  Lz := lap h (z h u) x

theorem jet_compatible (hu : ContDiff ℝ ∞ u) (he : lap h u =ᶠ[𝓝 x] fun y => -u y)
    (hp : (u x,z h u x) ∈ f.interiorDomain) : (jet h f u x).Compatible (z h u x) := by
  have ht := f.transport hp
  exact ⟨unit h hp.2,hp.2,he.self_of_nhds,(bochner h hu he hp.2).trans
    (add_zero _).symm,ht.1,ht.2,le_rfl⟩

theorem field_diff (hu : ContDiffAt ℝ ∞ u x) (hp : (u x,z h u x) ∈ f.interiorDomain)
    (i : Fin n) : DifferentiableAt ℝ (X h f u i) x := by
  have hv := z_smooth h hu hp.2
  have h₁ := hu.differentiableAt (by simp)
  have h₂ := hv.differentiableAt (by simp)
  have hF := coeff_diff h₁ h₂ (tangent_diff f h₁ h₂ hp)
  exact (hF.1.mul (D_diff h i hu)).add (hF.2.mul (D_diff h i hv))

theorem div_linear (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hp : (u x,v x) ∈ f.interiorDomain) :
    (∑ i, D h i (fun y => U f u v y * D h i u y + W f u v y * D h i v y) x) =
      sq h u x * Fdot (u x) (v x) (tangent f u v x) 1 0 (f.tv (u x,v x)) +
      mix h u v x * (Fdot (u x) (v x) (tangent f u v x) 0 1 (f.tz (u x,v x)) +
        Gdot (v x) (tangent f u v x) 0 (f.tv (u x,v x))) +
      sq h v x * Gdot (v x) (tangent f u v x) 1 (f.tz (u x,v x)) +
      U f u v x * lap h u x + W f u v x * lap h v x := by
  have h₁ := hu.differentiableAt (by simp)
  have h₂ := hv.differentiableAt (by simp)
  have hF := coeff_diff h₁ h₂ (tangent_diff f h₁ h₂ hp)
  have hf : DifferentiableAt ℝ (U f u v) x := hF.1
  have hg : DifferentiableAt ℝ (W f u v) x := hF.2
  unfold sq mix lap
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hm := D_UW h i f h₁ h₂ hp
  rw [D_add h i (hf.fun_mul (D_diff h i hu)) (hg.fun_mul (D_diff h i hv)),
    D_mul h i hf (D_diff h i hu),D_mul h i hg (D_diff h i hv),hm.1,hm.2]
  ring

theorem div_jet (hu : ContDiffAt ℝ ∞ u x) (hp : (u x,z h u x) ∈ f.interiorDomain) :
    div h (X h f u) x = (jet h f u x).divergence (z h u x) := by
  have hi := div_linear h f hu (z_smooth h hu hp.2) hp
  rw [sq_z h hu hp.2, mix_uz h hu hp.2,← zz h u] at hi
  exact hi

theorem div_bound (hu : ContDiff ℝ ∞ u) (he : lap h u =ᶠ[𝓝 x] fun y => -u y)
    (hp : (u x,z h u x) ∈ f.interiorDomain) :
    div h (X h f u) x ≤ z h u x ^ 2 - (jet h f u x).remainder ∧
      0 ≤ (jet h f u x).remainder := by
  rw [div_jet h f hu.contDiffAt hp]
  exact Jet.estimate _ _ (jet_compatible h f hu he hp)

end Henrot.Euclid
#print axioms Henrot.Euclid.div_jet
#print axioms Henrot.Euclid.div_bound
end
