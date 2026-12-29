import ExtraIntegration
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar functions in the prescribed-level calibration. -/
noncomputable section
namespace Henrot
open Real

def angle (t : ℝ) : ℝ := arctan t + π / 2
def A (t : ℝ) : ℝ := ((1 + t^2) * angle t + t) / 2
def B (t : ℝ) : ℝ := 1 + t * angle t
def dB (t : ℝ) : ℝ := angle t + t / (1 + t^2)
def C (t : ℝ) : ℝ := A t - t * B t
def coeff (t : ℝ) : ℝ := (2 / π) * B t
def Y (r : ℝ) : ℝ := (r - sin r * cos r) / π
def omega (r : ℝ) : ℝ := (2 / π) * (sin r)^2

theorem angle_range (t : ℝ) : 0 < angle t ∧ angle t < π := by
  unfold angle
  constructor
  · linarith [neg_pi_div_two_lt_arctan t]
  · linarith [arctan_lt_pi_div_two t]

theorem sin_angle_pos (t : ℝ) : 0 < sin (angle t) :=
  sin_pos_of_pos_of_lt_pi (angle_range t).1 (angle_range t).2

theorem angle_neg (t : ℝ) : angle (-t) = π - angle t := by
  unfold angle
  rw [arctan_neg]
  ring

theorem cos_angle (t : ℝ) : cos (angle t) = -t * sin (angle t) := by
  unfold angle
  rw [sin_add_pi_div_two, cos_add_pi_div_two, sin_arctan, cos_arctan]
  ring

theorem sin_angle_sq (t : ℝ) : (1 + t^2) * (sin (angle t))^2 = 1 := by
  have h := sin_sq_add_cos_sq (angle t)
  rw [cos_angle] at h
  linear_combination h

theorem A_pos (t : ℝ) : 0 < A t := by
  have h := sin_lt (show 0 < 2 * angle t by linarith [(angle_range t).1])
  rw [sin_two_mul, cos_angle] at h
  have h₁ : 0 < A t * (sin (angle t))^2 := by
    unfold A
    linarith only [h, congrArg (fun d : ℝ => d * angle t) (sin_angle_sq t)]
  exact pos_of_mul_pos_left h₁ (sq_nonneg _)

theorem B_pos (t : ℝ) : 0 < B t := by
  have h := angle_range t
  have hl : angle t * cos (angle t) < sin (angle t) := by
    by_cases ht : angle t < π / 2
    · have hc := cos_pos_of_mem_Ioo (x := angle t) ⟨by linarith [h.1, pi_pos],ht⟩
      have he := lt_tan h.1 ht
      rw [tan_eq_sin_div_cos] at he
      exact (lt_div_iff₀ hc).mp he
    · have hc := cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt ht)
        (show angle t ≤ π + π / 2 by linarith [h.2, pi_pos])
      exact (mul_nonpos_of_nonneg_of_nonpos h.1.le hc).trans_lt (sin_angle_pos t)
  rw [cos_angle] at hl
  have hs : 0 < B t * sin (angle t) := by
    unfold B
    linarith only [hl]
  exact pos_of_mul_pos_left hs (sin_angle_pos _).le

theorem coeff_pos (t : ℝ) : 0 < coeff t :=
  mul_pos (div_pos (by norm_num) pi_pos) (B_pos t)

theorem AB (t : ℝ) : (1 + t^2) * B t - 2 * t * A t = 1 := by
  unfold A B
  ring

theorem AB' (t : ℝ) : (1 + t^2) * dB t = 2 * A t := by
  unfold dB A
  have he : 0 < 1 + t^2 := by positivity
  field_simp

theorem dB_pos (t : ℝ) : 0 < dB t :=
  pos_of_mul_pos_right ((AB' t).symm ▸ mul_pos (by norm_num : (0 : ℝ) < 2) (A_pos t))
    (show 0 ≤ 1 + t^2 by positivity)

theorem derivAngle (t : ℝ) : HasDerivAt angle (1 / (1 + t^2)) t :=
  (hasDerivAt_arctan t).add_const _

theorem derivA (t : ℝ) : HasDerivAt A (B t) t := by
  have hi := hasDerivAt_id' t
  have hd := (((((hi.fun_pow 2).const_add (1 : ℝ)).mul (derivAngle t)).add hi).div_const 2)
  unfold A B
  convert hd using 1
  have he : 0 < 1 + t^2 := by positivity
  field_simp
  ring

theorem derivB (t : ℝ) : HasDerivAt B (dB t) t := by
  unfold B dB
  convert (((hasDerivAt_id' t).mul (derivAngle t)).const_add 1) using 1
  ring

theorem derivC (t : ℝ) : HasDerivAt C (-t * dB t) t := by
  unfold C
  convert ((derivA t).sub ((hasDerivAt_id' t).mul (derivB t))) using 1
  ring

theorem B_strictMono : StrictMono B := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(derivB t).deriv]
  exact dB_pos t

theorem coeff_sub (t : ℝ) : coeff (-t) - coeff t = -2*t := by
  unfold coeff B
  rw [angle_neg]
  field_simp
  ring

theorem calibration (t : ℝ) : coeff (-t) * A t + coeff t * A (-t) = 1 := by
  unfold coeff B A
  rw [angle_neg]
  field_simp
  ring

theorem tangent (t : ℝ) :
    coeff (-t) * Y (angle t) + coeff t * (1 - Y (angle t)) = omega (angle t) := by
  rw [show ∀ x y z : ℝ, x * z + y * (1 - z) = (x - y) * z + y by
      intros; ring, coeff_sub]
  unfold coeff B Y omega
  rw [cos_angle]
  field_simp
  linear_combination -sin_angle_sq t

end Henrot
#print axioms Henrot.B_strictMono
#print axioms Henrot.calibration
#print axioms Henrot.tangent
end

/-! Orthogonality and normalization of all finite positive-frequency sums. -/
noncomputable section
namespace Henrot
open Real MeasureTheory
variable {k : ℕ}
def freq (i : Fin k) : ℝ := (i.val : ℝ) + 1
theorem freq_pos (i : Fin k) : 0 < freq i := by unfold freq; positivity
theorem freq_le (i : Fin k) : freq i ≤ k := by
  unfold freq
  exact_mod_cast i.isLt
theorem freq_inj : Function.Injective (@freq k) := by
  intro i j h
  apply Fin.ext
  unfold freq at h
  exact_mod_cast add_right_cancel h

theorem sin_freq (i : Fin k) : sin (freq i * π) = 0 := by
  unfold freq
  simpa only [Nat.cast_add,Nat.cast_one] using sin_nat_mul_pi (i.val+1)

theorem cos_integral_zero {a : ℝ} (ha : a ≠ 0) (hs : sin (a*π) = 0) :
    (∫ t in (0:ℝ)..π, cos (a*t)) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => sin (a*s)) (a * cos (a*t)) t := by
    convert! (hasDerivAt_sin (a*t)).comp t ((hasDerivAt_id' t).const_mul a) using 1
    ring
  have hc : Continuous (fun t => a * cos (a*t)) :=
    continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 π)
  rw [intervalIntegral.integral_const_mul,hs,mul_zero,sin_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left ha

theorem cos_diff (i j : Fin k) :
    (∫ t in (0:ℝ)..π, cos ((freq i - freq j)*t)) = if i=j then π else 0 := by
  by_cases h : i = j
  · subst j
    simp
  · rw [ite_eq_right h]
    apply cos_integral_zero (sub_ne_zero.mpr (freq_inj.ne h))
    rw [sub_mul,sin_sub,sin_freq,sin_freq]
    ring

theorem cos_sum (i j : Fin k) :
    (∫ t in (0:ℝ)..π, cos ((freq i + freq j)*t)) = 0 := by
  apply cos_integral_zero (add_pos (freq_pos i) (freq_pos j)).ne'
  rw [add_mul,sin_add,sin_freq,sin_freq]
  ring

theorem cos_integrable (a : ℝ) :
    IntervalIntegrable (fun t => cos (a*t)) volume 0 π :=
  (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

theorem sine_pair (i j : Fin k) :
    (∫ t in (0:ℝ)..π, sin (freq i*t) * sin (freq j*t)) =
      if i = j then π / 2 else 0 := by
  have hc (t : ℝ) : sin (freq i*t) * sin (freq j*t) =
      (cos ((freq i - freq j)*t) - cos ((freq i + freq j)*t))/2 := by
    rw [sub_mul,add_mul]
    linarith only [two_mul_sin_mul_sin (freq i*t) (freq j*t)]
  simp_rw [hc]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (cos_integrable _) (cos_integrable _),cos_diff,cos_sum]
  split <;> simp

theorem cosine_pair (i j : Fin k) :
    (∫ t in (0:ℝ)..π, cos (freq i*t) * cos (freq j*t)) =
      if i = j then π / 2 else 0 := by
  have hc (t : ℝ) : cos (freq i*t) * cos (freq j*t) =
      (cos ((freq i - freq j)*t) + cos ((freq i + freq j)*t))/2 := by
    rw [sub_mul,add_mul]
    linarith only [two_mul_cos_mul_cos (freq i*t) (freq j*t)]
  simp_rw [hc]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (cos_integrable _) (cos_integrable _),cos_diff,cos_sum]
  split <;> simp

theorem norm_sum {A : Fin k → ℝ → ℝ} (hA : ∀ i, Continuous (A i))
    (horth : ∀ i j, (∫ t in (0:ℝ)..π, A i t * A j t) = if i = j then π/2 else 0)
    (b : Fin k → ℝ) :
    (∫ t in (0:ℝ)..π, (∑ i, b i * A i t)^2) = (∑ i, b i ^ 2) * (π/2) := by
  let S := fun t => ∑ i, b i * A i t
  have cS : Continuous S := continuous_finsetSum _ fun i _ => continuous_const.mul (hA i)
  have h₁ (i : Fin k) : (∫ t in (0:ℝ)..π, b i * A i t * S t) = b i ^ 2 * (π/2) := by
    have e (t : ℝ) : b i * A i t * S t = ∑ j, (b i * b j) * (A i t * A j t) := by
      unfold S
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum
      (f := fun j t => (b i * b j) * (A i t * A j t))
      (fun j _ => (continuous_const.mul ((hA i).mul (hA j))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, horth]
    simp [sq]
  change (∫ t in (0:ℝ)..π, S t ^ 2) = _
  have e (t : ℝ) : S t^2 = ∑ i, b i * A i t * S t := by
    rw [← Finset.sum_mul, sq]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun i t => b i * A i t * S t)
    (fun i _ => ((continuous_const.mul (hA i)).mul cS).intervalIntegrable _ _)]
  simp_rw [h₁]
  rw [Finset.sum_mul]

end Henrot
#print axioms Henrot.sine_pair
#print axioms Henrot.cosine_pair
#print axioms Henrot.norm_sum
end

/-! The angular parameter and change of variables in the adjoint problem. -/
noncomputable section
namespace Henrot
open Real Set MeasureTheory Filter
open scoped Topology

theorem Y_zero : Y 0 = 0 := by simp [Y]
theorem Y_pi : Y π = 1 := by simp [Y,pi_ne_zero]

theorem Y_deriv (x : ℝ) : HasDerivAt Y (omega x) x := by
  unfold Y omega
  convert (((hasDerivAt_id' x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).div_const π)
    using 1
  have h := sin_sq_add_cos_sq x
  field_simp
  linarith only [h]

theorem Y_continuous : Continuous Y :=
  continuous_iff_continuousAt.mpr fun x => (Y_deriv x).continuousAt

theorem omega_pos {x : ℝ} (hx : 0 < x) (hp : x < π) : 0 < omega x :=
  mul_pos (div_pos (by norm_num) pi_pos) (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hx hp))

theorem Y_strict : StrictMono Y := by
  intro x y h
  have h₁ : sin y * cos y - sin x * cos x = sin (y-x) * cos (y+x) := by
    have e := sin_sub_sin (2*y) (2*x)
    rw [sin_two_mul, sin_two_mul, show (2*y-2*x)/2 = y-x by ring,
      show (2*y+2*x)/2 = y+x by ring] at e
    linarith only [e]
  have h₂ : |sin (y-x) * cos (y+x)| < y-x := by
    rw [abs_mul]
    have he := abs_sin_lt_abs (ne_of_gt (sub_pos.mpr h))
    rw [abs_of_pos (sub_pos.mpr h)] at he
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_lt he
  rw [← h₁] at h₂
  unfold Y
  exact (div_lt_div_iff_of_pos_right pi_pos).mpr (by linarith only [(abs_lt.mp h₂).2])

theorem Y_surjective : Function.Surjective Y := by
  intro y
  have h (x : ℝ) : |sin x * cos x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_sin_le_one _)
  have hl : Y (y*π-1) ≤ y := by
    unfold Y
    rw [div_le_iff₀ pi_pos]
    linarith only [(abs_le.mp (h (y*π-1))).1]
  have hr : y ≤ Y (y*π+1) := by
    unfold Y
    rw [le_div_iff₀ pi_pos]
    linarith only [(abs_le.mp (h (y*π+1))).2]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show y*π-1 ≤ y*π+1 by linarith)
    Y_continuous.continuousOn (show y ∈ Icc _ _ from ⟨hl,hr⟩)
  exact ⟨x,hx⟩

def Yiso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective Y Y_strict Y_surjective
def T : ℝ → ℝ := Yiso.symm
theorem Y_T (x : ℝ) : Y (T x) = x := Yiso.apply_symm_apply x
theorem T_Y (t : ℝ) : T (Y t) = t := Yiso.symm_apply_apply t
theorem T_zero : T 0 = 0 := by simpa only [Y_zero] using T_Y 0
theorem T_one : T 1 = π := by simpa only [Y_pi] using T_Y π
theorem T_continuous : Continuous T := Yiso.symm.continuous
theorem T_strict : StrictMono T := Yiso.symm.strictMono

theorem T_between {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    0 < T x ∧ T x < π := by
  simpa only [T_zero,T_one] using And.intro (T_strict hx) (T_strict hy)

theorem T_deriv {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    HasDerivAt T (omega (T x))⁻¹ x := by
  have h := T_between hx hy
  exact (Y_deriv (T x)).of_local_left_inverse T_continuous.continuousAt
    (omega_pos h.1 h.2).ne' (Eventually.of_forall Y_T)

def Phi (x : ℝ) := omega (T x)
theorem Phi_Y (x : ℝ) : Phi (Y x) = omega x := by rw [Phi,T_Y]
theorem Phi_pos {x : ℝ} (hx : 0 < x) (hy : x < 1) : 0 < Phi x :=
  omega_pos (T_between hx hy).1 (T_between hx hy).2


theorem omega_continuous : Continuous omega :=
  continuous_const.mul (continuous_sin.pow 2)

/-- The density of the image of the squared gradient and its support. -/
structure Profile where
  a : ℝ
  b : ℝ
  p : ℝ → ℝ
  ab : a < b
  pc : Continuous p
  pp : ∀ x ∈ Ioo a b, 0 < p x
  normalized : (∫ x in a..b, p x) = 1

namespace Profile
variable (P : Profile)
def y (x : ℝ) := ∫ r in P.a..x, P.p r
def τ (x : ℝ) := T (P.y x)
def speed (x : ℝ) := (omega (P.τ x))⁻¹ * P.p x

theorem y_left : P.y P.a = 0 := by simp [y]
theorem y_right : P.y P.b = 1 := P.normalized
theorem y_deriv (x : ℝ) : HasDerivAt P.y (P.p x) x :=
  (P.pc.integral_hasStrictDerivAt P.a x).hasDerivAt
theorem yc : Continuous P.y :=
  continuous_iff_continuousAt.mpr fun x => (P.y_deriv x).continuousAt
theorem tc : Continuous P.τ := T_continuous.comp P.yc

theorem y_strict : StrictMonoOn P.y (Icc P.a P.b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc P.a P.b) P.yc.continuousOn
  intro x hx
  rw [(P.y_deriv x).deriv]
  rw [interior_Icc] at hx
  exact P.pp x hx

theorem y_between {x : ℝ} (hx : x ∈ Ioo P.a P.b) : 0 < P.y x ∧ P.y x < 1 := by
  have hi := Ioo_subset_Icc_self hx
  have hl := P.y_strict (left_mem_Icc.mpr P.ab.le) hi hx.1
  have hr := P.y_strict hi (right_mem_Icc.mpr P.ab.le) hx.2
  rw [P.y_left] at hl
  rw [P.y_right] at hr
  exact ⟨hl,hr⟩

theorem τ_range {x : ℝ} (hx : x ∈ Ioo P.a P.b) : 0 < P.τ x ∧ P.τ x < π :=
  T_between (P.y_between hx).1 (P.y_between hx).2

theorem τ_deriv {x : ℝ} (hx : x ∈ Ioo P.a P.b) : HasDerivAt P.τ (P.speed x) x :=
  (T_deriv (P.y_between hx).1 (P.y_between hx).2).comp x (P.y_deriv x)

theorem ω_pos {x : ℝ} (hx : x ∈ Ioo P.a P.b) : 0 < omega (P.τ x) :=
  omega_pos (P.τ_range hx).1 (P.τ_range hx).2

theorem τ_integrable : IntervalIntegrable P.speed volume P.a P.b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le P.ab.le).mpr
  apply intervalIntegral.integrableOn_deriv_of_nonneg P.tc.continuousOn
    (fun _ hx => P.τ_deriv hx)
  intro x hx
  exact (mul_pos (inv_pos.mpr (P.ω_pos hx)) (P.pp x hx)).le

theorem transform {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in P.a..P.b, g (P.τ x) * P.p x) = ∫ t in (0:ℝ)..π, g t * omega t := by
  have hg' : Continuous (g ∘ T) := hg.comp T_continuous
  have h₁ := intervalIntegral.integral_comp_mul_deriv (a := P.a) (b := P.b)
    (fun x _ => P.y_deriv x) P.pc.continuousOn hg'
  have h₂ := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
    (fun x _ => Y_deriv x) omega_continuous.continuousOn hg'
  rw [P.y_left,P.y_right] at h₁
  rw [Y_zero,Y_pi] at h₂
  simp only [Function.comp_apply,T_Y] at h₂
  exact h₁.trans h₂.symm

end Profile
end Henrot
#print axioms Henrot.T_deriv
#print axioms Henrot.Profile.τ_integrable
#print axioms Henrot.Profile.transform
end

/-! Cubic and quadratic supporting inequalities. -/
noncomputable section
namespace Henrot
open MeasureTheory Filter

theorem cubic_support {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ t^3 * (1:ℝ) - 3*t * x^2 + 2*x^3 := by
  have h := mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ 2*x+t by positivity)
  linarith only [h]

/-- A derivative in the original level coordinate is written D.
In the angle coordinate the same derivative is H. -/
theorem absorption {p q r w D H : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hw : 0 < w) (hm : p^3 ≤ r*q^2)
    (hc : q ≤ w) (hd : D*w = p*H) (g : ℝ) :
    0 ≤ r*g^2 + 2*p*D*g + p*H^2 := by
  have h₁ := hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hc 2) hr)
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg g)
  have h₃ := mul_nonneg hp.le (sq_nonneg (p*g+w*H))
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hw)
  linarith only [h₂,h₃,congrArg (fun x : ℝ => 2*p*g*w*x) hd]

end Henrot
#print axioms Henrot.cubic_support
#print axioms Henrot.absorption
end

/-! The one-dimensional weak equation from the primitive of a density.
No differentiability of the density is imposed. -/
noncomputable section
namespace Henrot
open Set MeasureTheory

theorem triangular {a b : ℝ} (hab : a ≤ b) {w d : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) (hd : IntervalIntegrable d volume a b) :
    (∫ s in a..b, w s * ∫ x in a..s, d x) =
      ∫ x in a..b, (∫ s in x..b, w s) * d x := by
  let μ := volume.restrict (Icc a b)
  have hw' : Integrable w μ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hw
  have hd' : Integrable d μ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hd
  let K := fun (s x : ℝ) => if x ≤ s then w s * d x else 0
  have hK : Integrable (Function.uncurry K) (μ.prod μ) := by
    have h := (hw'.mul_prod hd').indicator (measurableSet_le measurable_snd measurable_fst)
    simpa only [indicator,Set.mem_ofPred_eq,Function.uncurry,K] using! h
  have hleft (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ x, K s x ∂μ) = w s * ∫ x in a..s, d x := by
    have hL : K s = (Iic s).indicator (fun x => w s * d x) := by
      ext x
      simp only [K,indicator,mem_Iic]
    have hI : Iic s ∩ Icc a b = Icc a s := by
      ext x
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩
    rw [hL,integral_indicator measurableSet_Iic]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic,hI,integral_const_mul,
      intervalIntegral.integral_of_le hs.1,integral_Icc_eq_integral_Ioc]
  have hright (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ s, K s x ∂μ) = (∫ s in x..b, w s) * d x := by
    have hR : (fun s => K s x) = (Ici x).indicator (fun s => w s * d x) := by
      ext s
      simp only [K,indicator,mem_Ici]
    have hI : Ici x ∩ Icc a b = Icc x b := by
      ext s
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
    rw [hR,integral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici,hI,integral_mul_const,
      intervalIntegral.integral_of_le hx.2,integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_congr_fun measurableSet_Icc (fun s hs => (hleft s hs).symm)).trans
    ((integral_integral_swap (f := K) hK).trans
      (setIntegral_congr_fun measurableSet_Icc (fun x hx => hright x hx)))

theorem weak_tail {a b : ℝ} (hab : a ≤ b) {p w l d : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) (hzero : (∫ x in a..b, w x) = 0)
    (hp : ∀ x ∈ Icc a b, p x = ∫ s in x..b, w s)
    (hl : ContinuousOn l (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt l (d x) x)
    (hi : IntervalIntegrable d volume a b) :
    (∫ s in a..b, w s * l s) = ∫ x in a..b, p x * d x := by
  have H (s : ℝ) (hs : s ∈ Icc a b) : (∫ x in a..s, d x) = l s - l a := by
    have hss : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hl.mono hss)
      (fun x hx => hd x ⟨hx.1,hx.2.trans_le hs.2⟩)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi).mono_set hss)
  have hl' := hw.mul_continuousOn (show ContinuousOn l (uIcc a b) by
    rwa [uIcc_of_le hab])
  calc
    _ = ∫ s in a..b, w s * l s - w s * l a := by
      rw [intervalIntegral.integral_sub hl' (hw.mul_const _),
        intervalIntegral.integral_mul_const,hzero,zero_mul,sub_zero]
    _ = ∫ s in a..b, w s * ∫ x in a..s, d x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro s hs
      simp only [H s hs,mul_sub]
    _ = _ := by
      rw [triangular hab hw hi]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      simp only [hp x hx]

end Henrot
#print axioms Henrot.triangular
#print axioms Henrot.weak_tail
end

/-! The adjoint estimate by one weak test. No derivative of the mass density
is used. The functions of the level and their derivatives are constructed
from an angular function on the interval. -/
noncomputable section
namespace Henrot
open Set MeasureTheory Real Filter

def angularMass (H : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..π, H t ^ 2 * omega t

namespace Profile
variable (P : Profile)

def primitive (H : ℝ → ℝ) (d x : ℝ) : ℝ :=
  d + ∫ s in P.a..x, H (P.τ s)

def levelMass (r f : ℝ → ℝ) : ℝ := ∫ x in P.a..P.b, f x ^ 2 * r x

/-- The tail identity is the integrated form of p' = -xr on the line. -/
structure Density (r : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable r volume P.a P.b
  nonnegative : ∀ᵐ x ∂volume.restrict (Ioo P.a P.b), 0 ≤ r x
  centered : (∫ x in P.a..P.b, x * r x) = 0
  tail : ∀ x ∈ Icc P.a P.b, P.p x = ∫ s in x..P.b, s * r s

theorem primitive_deriv {H : ℝ → ℝ} (hH : Continuous H) (d x : ℝ) :
    HasDerivAt (P.primitive H d) (H (P.τ x)) x :=
  ((hH.comp P.tc).integral_hasStrictDerivAt P.a x).hasDerivAt.const_add d

theorem primitive_cont {H : ℝ → ℝ} (hH : Continuous H) (d : ℝ) :
    Continuous (P.primitive H d) :=
  continuous_iff_continuousAt.mpr fun x => (P.primitive_deriv hH d x).continuousAt

theorem mass_identity {H : ℝ → ℝ} (hH : Continuous H) :
    P.levelMass P.p (H ∘ P.τ) = angularMass H :=
  P.transform (hH.pow 2)

theorem test_derivative {H J : ℝ → ℝ} (hH : Continuous H)
    (hJ : ∀ t, HasDerivAt H (J t) t) (L d : ℝ) {x : ℝ} (hx : x ∈ Ioo P.a P.b) :
    HasDerivAt (fun y => 2*L * H (P.τ y) * P.primitive H d y - y * H (P.τ y)^2)
      ((2*L-1) * H (P.τ x)^2 +
        P.speed x * (2*J (P.τ x)*(L * P.primitive H d x - x * H (P.τ x)))) x := by
  have hl := (hJ _).comp x (P.τ_deriv hx)
  convert! ((((hl.const_mul (2*L)).mul (P.primitive_deriv hH d x))).sub
    ((hasDerivAt_id' x).mul (hl.fun_pow 2))) using 1
  simp only [Function.comp_apply]
  ring

theorem test_pointwise {p q r w s : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hw : 0 < w) (hm : p^3 ≤ r*q^2)
    (hc : q ≤ w) (hs : s = w⁻¹ * p)
    (L f l j x : ℝ) :
    (2*L-1) * (l^2 * p) ≤
      L^2 * (f^2 * r) + j^2 * p +
        p * ((2*L-1)*l^2 + s * (2*j*(L*f - x*l))) -
          (x*r) * (2*L*l*f - x*l^2) := by
  have hd : (s*j)*w = p*j := by
    rw [hs]
    field_simp
  have h := absorption hp hr hq hw hm hc hd (L*f - x*l)
  linarith only [h]

theorem transfer {r q H J : ℝ → ℝ} (hr : P.Density r)
    (hm : ∀ᵐ x ∂volume.restrict (Ioo P.a P.b), P.p x ^ 3 ≤ r x * q x ^ 2)
    (hq : ∀ᵐ x ∂volume.restrict (Ioo P.a P.b), 0 ≤ q x ∧ q x ≤ Phi (P.y x))
    (hH : Continuous H) (hJ : ∀ t, HasDerivAt H (J t) t) (hc : Continuous J)
    (L d : ℝ) :
    (2*L-1) * angularMass H ≤ L^2 * P.levelMass r (P.primitive H d) + angularMass J := by
  let f := P.primitive H d
  let l := H ∘ P.τ
  let j := J ∘ P.τ
  let w := fun x => x * r x
  let g := fun x => 2*L*l x*f x - x*l x^2
  let dg := fun x => (2*L-1)*l x^2 + P.speed x * (2*j x*(L*f x-x*l x))
  have cf : Continuous f := P.primitive_cont hH d
  have cl : Continuous l := hH.comp P.tc
  have cj : Continuous j := hc.comp P.tc
  have cg : Continuous g :=
    ((continuous_const.mul cl).mul cf).sub (continuous_id.mul (cl.pow 2))
  have cd : Continuous (fun x => 2*j x*(L*f x-x*l x)) :=
    (continuous_const.mul cj).mul ((continuous_const.mul cf).sub (continuous_id.mul cl))
  have idg : IntervalIntegrable dg volume P.a P.b :=
    ((cl.pow 2).intervalIntegrable P.a P.b |>.const_mul (2*L-1)).add
      (P.τ_integrable.mul_continuousOn cd.continuousOn)
  have iw : IntervalIntegrable w volume P.a P.b := hr.integrable.continuousOn_mul
    continuous_id.continuousOn
  have htail := weak_tail P.ab.le iw hr.centered hr.tail cg.continuousOn
    (fun _ hx => P.test_derivative hH hJ L d hx) idg
  change (∫ x in P.a..P.b, w x * g x) = (∫ x in P.a..P.b, P.p x * dg x) at htail
  have il : IntervalIntegrable (fun x => l x^2 * P.p x) volume P.a P.b :=
    ((cl.pow 2).mul P.pc).intervalIntegrable _ _
  have ij : IntervalIntegrable (fun x => j x^2 * P.p x) volume P.a P.b :=
    ((cj.pow 2).mul P.pc).intervalIntegrable _ _
  have im : IntervalIntegrable (fun x => f x^2 * r x) volume P.a P.b :=
    hr.integrable.continuousOn_mul (cf.pow 2).continuousOn
  have ipd := idg.continuousOn_mul P.pc.continuousOn
  have iwg := iw.mul_continuousOn cg.continuousOn
  have hi := intervalIntegral.integral_mono_ae_restrict P.ab.le
    (il.const_mul (2*L-1)) ((((im.const_mul (L^2)).add ij).add ipd).sub iwg)
  have hh : (∫ x in P.a..P.b, (2*L-1)*(l x^2 * P.p x)) ≤
      ∫ x in P.a..P.b, L^2 * (f x^2 * r x) + j x^2 * P.p x +
        P.p x * dg x - w x * g x := by
    apply hi
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hr.nonnegative, hm, hq] with x hx hr' hm' hq'
    exact test_pointwise (P.pp x hx) hr' hq'.1 (P.ω_pos hx) hm' hq'.2
      (show P.speed x = _ from rfl) L (f x) (l x) (j x) x
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (((im.const_mul _).add ij).add ipd) iwg,
    intervalIntegral.integral_add ((im.const_mul _).add ij) ipd,
    intervalIntegral.integral_add (im.const_mul _) ij,
    intervalIntegral.integral_const_mul, htail,add_sub_cancel_right] at hh
  rw [← P.mass_identity hH, ← P.mass_identity hc]
  exact hh

theorem compare {r q H J : ℝ → ℝ} (hr : P.Density r)
    (hm : ∀ᵐ x ∂volume.restrict (Ioo P.a P.b), P.p x ^ 3 ≤ r x * q x ^ 2)
    (hq : ∀ᵐ x ∂volume.restrict (Ioo P.a P.b), 0 ≤ q x ∧ q x ≤ Phi (P.y x))
    (hH : Continuous H) (hJ : ∀ t, HasDerivAt H (J t) t) (hc : Continuous J)
    {L : ℝ} (hL : 0 < L) (hmode : angularMass H + angularMass J ≤ L * angularMass H)
    (d : ℝ) :
    P.levelMass P.p (H ∘ P.τ) ≤ L * P.levelMass r (P.primitive H d) := by
  rw [P.mass_identity hH]
  apply le_of_mul_le_mul_left _ hL
  linarith only [P.transfer hr hm hq hH hJ hc L d,hmode]

end Profile
end Henrot
#print axioms Henrot.Profile.transfer
#print axioms Henrot.Profile.compare
end

/-! Endpoint-regularized angular modes, their derivatives and exact diagonal forms. -/
noncomputable section
namespace Henrot
open Real MeasureTheory

def basis : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun t => basis n t * cos t + cos (((n:ℝ)+1)*t)

theorem basis_sine (n : ℕ) (t : ℝ) :
    basis n t * sin t = sin (((n:ℝ)+1)*t) := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    rw [basis, Nat.cast_succ, show ((n:ℝ)+1+1)*t = ((n:ℝ)+1)*t+t by ring, sin_add]
    linear_combination cos t * ih

theorem basis_smooth (n : ℕ) : ContDiff ℝ 1 (basis n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    exact (ih.mul contDiff_cos).add (contDiff_cos.comp (contDiff_const.mul contDiff_id))

variable {k : ℕ}

def mode (b : Fin k → ℝ) (t : ℝ) : ℝ := ∑ i, b i * basis i.val t

theorem mode_sine (b : Fin k → ℝ) (t : ℝ) :
    mode b t * sin t = ∑ i, b i * sin (freq i*t) := by
  unfold mode freq
  rw [Finset.sum_mul]
  simp only [mul_assoc, basis_sine]

theorem mode_smooth (b : Fin k → ℝ) : ContDiff ℝ 1 (mode b) := by
  exact ContDiff.sum (fun i _ => contDiff_const.mul (basis_smooth i.val))

theorem mode_deriv (b : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (mode b) (deriv (mode b) t) t :=
  ((mode_smooth b).differentiable one_ne_zero t).hasDerivAt

theorem mode_cosine (b : Fin k → ℝ) (t : ℝ) :
    deriv (mode b) t * sin t + mode b t * cos t =
      ∑ i, (b i * freq i) * cos (freq i*t) := by
  have h₁ := (mode_deriv b t).mul (hasDerivAt_sin t)
  have hd (i : Fin k) : HasDerivAt (fun x => b i * sin (freq i*x))
      ((b i * freq i) * cos (freq i*t)) t := by
    convert! (((hasDerivAt_sin (freq i*t)).comp t
      ((hasDerivAt_id' t).const_mul (freq i))).const_mul (b i)) using 1
    ring
  have h₂ : HasDerivAt (fun x => ∑ i, b i * sin (freq i*x))
      (∑ i, (b i * freq i) * cos (freq i*t)) t :=
    HasDerivAt.fun_sum (fun i _ => hd i)
  have hfun : (fun x => ∑ i, b i * sin (freq i*x)) =
      (fun x => mode b x * sin x) := funext fun x => (mode_sine b x).symm
  rw [hfun] at h₂
  exact h₁.unique h₂

theorem mass_rewrite (H : ℝ → ℝ) : angularMass H =
    (2/π) * ∫ t in (0:ℝ)..π, (H t * sin t)^2 := by
  unfold angularMass omega
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  ring

theorem mode_mass (b : Fin k → ℝ) : angularMass (mode b) = ∑ i, b i^2 := by
  rw [mass_rewrite]
  simp_rw [mode_sine]
  have h := norm_sum (A := fun i : Fin k => fun t => sin (freq i*t))
    (fun _ => continuous_sin.comp (continuous_const.mul continuous_id)) sine_pair b
  rw [h]
  field_simp

theorem weighted_identity {H J : ℝ → ℝ} (hh : Continuous H) (hj : Continuous J)
    (hd : ∀ t, HasDerivAt H (J t) t) :
    angularMass H + angularMass J =
      (2/π) * ∫ t in (0:ℝ)..π, (J t*sin t + H t*cos t)^2 := by
  let S := fun t => (H t * sin t)^2
  let P := fun t => (J t * sin t)^2
  let U := fun t => (J t * sin t + H t * cos t)^2
  let g := fun t => H t ^2 * sin t * cos t
  have hs : Continuous S := (hh.mul continuous_sin).pow 2
  have hp : Continuous P := (hj.mul continuous_sin).pow 2
  have hu : Continuous U := ((hj.mul continuous_sin).add (hh.mul continuous_cos)).pow 2
  have dg (t : ℝ) : HasDerivAt g (U t - (S t + P t)) t := by
    unfold g S P U
    convert! ((((hd t).fun_pow 2).fun_mul (hasDerivAt_sin t)).fun_mul (hasDerivAt_cos t)) using 1
    ring
  have iS := hs.intervalIntegrable (μ := volume) 0 π
  have iP := hp.intervalIntegrable (μ := volume) 0 π
  have iU := hu.intervalIntegrable (μ := volume) 0 π
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t)
    (iU.sub (iS.add iP))
  rw [intervalIntegral.integral_sub iU (iS.add iP),intervalIntegral.integral_add iS iP,
    show g π = 0 by simp [g],show g 0 = 0 by simp [g],sub_zero] at h
  rw [mass_rewrite,mass_rewrite,← mul_add]
  exact congrArg (fun x => 2/π*x) (sub_eq_zero.mp h).symm

theorem mode_energy (b : Fin k → ℝ) :
    angularMass (mode b) + angularMass (deriv (mode b)) = ∑ i, (b i * freq i)^2 := by
  rw [weighted_identity (mode_smooth b).continuous
    ((mode_smooth b).continuous_deriv le_rfl) (mode_deriv b)]
  simp_rw [mode_cosine]
  have h := norm_sum (A := fun i : Fin k => fun t => cos (freq i*t))
    (fun _ => continuous_cos.comp (continuous_const.mul continuous_id)) cosine_pair
      (fun i => b i * freq i)
  rw [h]
  field_simp

theorem mode_bound (b : Fin k → ℝ) :
    angularMass (mode b) + angularMass (deriv (mode b)) ≤ (k:ℝ)^2 * angularMass (mode b) := by
  rw [mode_energy,mode_mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow,mul_comm ((k:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (freq_pos i).le (freq_le i) 2) (sq_nonneg _)

end Henrot
#print axioms Henrot.basis_sine
#print axioms Henrot.mode_mass
#print axioms Henrot.mode_energy
#print axioms Henrot.mode_bound
end

/-! Quadratic-form definition of the Neumann variational values.

The parameter space has dimension k+1. Positivity of mass off zero
requires independence even after passing to almost-everywhere classes.
The first coordinate is available for the constant mode.
-/
noncomputable section
namespace Henrot
open MeasureTheory Set
open scoped ContDiff

abbrev Parameters (k : ℕ) := ℝ × (Fin k → ℝ)
abbrev Point (n : ℕ) := Fin n → ℝ

variable {n k : ℕ}

def IsDomain (Ω : Set (Point n)) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω

def test (Ω : Set (Point n)) (φ : Point n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def IsH1 (Ω : Set (Point n)) (f : Point n → ℝ) (g : Point n → Point n) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧
  (∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω)) ∧
  (∀ φ, test Ω φ → ∀ i : Fin n,
    (∫ x in Ω, f x * fderiv ℝ φ x (Pi.single i 1)) = -(∫ x in Ω, g x i * φ x))

def mass (Ω : Set (Point n)) (f : Point n → ℝ) : ℝ :=
  ∫ x in Ω, (f x)^2

def energy (Ω : Set (Point n)) (g : Point n → Point n) : ℝ :=
  ∫ x in Ω, ∑ i, (g x i)^2

def admissibleBounds (Ω : Set (Point n)) (k : ℕ) : Set ℝ :=
  {c | 0 ≤ c ∧
    ∃ f : Parameters k →ₗ[ℝ] (Point n → ℝ), ∃ g : Parameters k → Point n → Point n,
      (∀ w, IsH1 Ω (f w) (g w)) ∧
      (∀ w, w ≠ 0 → 0 < mass Ω (f w)) ∧
      (∀ w, energy Ω (g w) ≤ c * mass Ω (f w))}

def neumann (Ω : Set (Point n)) (k : ℕ) : ℝ := sInf (admissibleBounds Ω k)

def HenrotBound (Ω : Set (Point n)) (k : ℕ) : Prop :=
  neumann Ω k ≤ (k : ℝ)^2 * neumann Ω 1

theorem upper_from_trial {Ω : Set (Point n)} {c : ℝ} (hc : 0 ≤ c)
    (f : Parameters k →ₗ[ℝ] (Point n → ℝ)) (g : Parameters k → Point n → Point n)
    (h1 : ∀ w, IsH1 Ω (f w) (g w))
    (hm : ∀ w, w ≠ 0 → 0 < mass Ω (f w))
    (he : ∀ w, energy Ω (g w) ≤ c * mass Ω (f w)) :
    neumann Ω k ≤ c := by
  have hb : BddBelow (admissibleBounds Ω k) := ⟨0,fun _ h => h.1⟩
  exact csInf_le hb ⟨hc,f,g,h1,hm,he⟩

end Henrot
#print axioms Henrot.upper_from_trial
end

/-! Weak gradient of the restrictions of globally C¹ functions to bounded domains.
The support of each test function is kept strictly inside the domain. -/
noncomputable section
namespace Henrot
open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {Ω : Set (Point n)} {f : Point n → ℝ}

theorem cont_memL2 (hb : Bornology.IsBounded Ω) (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  exact ((hf.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure

theorem interior_ibp (hf : Differentiable ℝ f) (hc : Continuous (fderiv ℝ f))
    {φ : Point n → ℝ} (hφ : test Ω φ) (v : Point n) :
    (∫ x in Ω, f x * fderiv ℝ φ x v) = -(∫ x in Ω, fderiv ℝ f x v * φ x) := by
  have h1 : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have h2 := hφ.1.continuous_fderiv (by simp)
  have c₁ : Continuous (fun x => fderiv ℝ f x v * φ x) :=
    (hc.clm_apply continuous_const).mul h1.continuous
  have c₂ : Continuous (fun x => f x * fderiv ℝ φ x v) :=
    hf.continuous.mul (h2.clm_apply continuous_const)
  have c₃ : Continuous (fun x => f x * φ x) := hf.continuous.mul h1.continuous
  have s₁ : HasCompactSupport (fun x => fderiv ℝ f x v * φ x) :=
    hφ.2.1.mul_left (f := fun x => fderiv ℝ f x v)
  have s₂ : HasCompactSupport (fun x => f x * fderiv ℝ φ x v) :=
    (hφ.2.1.fderiv_apply ℝ v).mul_left (f := f)
  have s₃ : HasCompactSupport (fun x => f x * φ x) := hφ.2.1.mul_left (f := f)
  have l (x : Point n) (hx : x ∉ Ω) : f x * fderiv ℝ φ x v = 0 := by
    have hz : fderiv ℝ φ x = 0 := by
      by_contra hn
      exact hx (hφ.2.2 (support_fderiv_subset ℝ hn))
    simp [hz]
  have r (x : Point n) (hx : x ∉ Ω) : fderiv ℝ f x v * φ x = 0 := by
    have hz : φ x = 0 := by
      by_contra hn
      exact hx (hφ.2.2 (subset_tsupport _ hn))
    rw [hz,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero l,
    setIntegral_eq_integral_of_forall_compl_eq_zero r]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (c₁.integrable_of_hasCompactSupport s₁) (c₂.integrable_of_hasCompactSupport s₂)
    (c₃.integrable_of_hasCompactSupport s₃) hf h1

def gradient (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem restriction_H1 (hb : Bornology.IsBounded Ω) (hf : Differentiable ℝ f)
    (hc : Continuous (fderiv ℝ f)) : IsH1 Ω f (gradient f) := by
  refine ⟨cont_memL2 hb hf.continuous,fun i => ?_,fun _ hφ i => interior_ibp hf hc hφ _⟩
  exact cont_memL2 hb (hc.clm_apply continuous_const)

theorem chain_H1 {u : Point n → ℝ} {F D : ℝ → ℝ} (hb : Bornology.IsBounded Ω)
    (hu : ContDiff ℝ 1 u) (hf : ∀ t, HasDerivAt F (D t) t) (hd : Continuous D) :
    IsH1 Ω (fun x => F (u x)) (fun x i => D (u x) * gradient u x i) := by
  have h (x : Point n) := (hf (u x)).comp_hasFDerivAt x
    ((hu.differentiable one_ne_zero x).hasFDerivAt)
  have hdf : fderiv ℝ (F ∘ u) = fun x => D (u x) • fderiv ℝ u x :=
    funext fun x => (h x).fderiv
  have hc : Continuous (fderiv ℝ (F ∘ u)) := by
    rw [hdf]
    exact (hd.comp hu.continuous).smul (hu.continuous_fderiv one_ne_zero)
  have hgrad : gradient (F ∘ u) = fun x i => D (u x) * gradient u x i := by
    unfold gradient
    rw [hdf]
    rfl
  rw [← hgrad]
  exact restriction_H1 hb (fun x => (h x).differentiableAt) hc

end Henrot
#print axioms Henrot.interior_ibp
#print axioms Henrot.chain_H1
end

/-! The explicit k+1 dimensional trial family and the Neumann variational bound
from scalar pushforward data. No spectral comparison result is imported. -/
noncomputable section
namespace Henrot
open Real Set MeasureTheory

variable {n k : ℕ}
theorem mode_add (b c : Fin k → ℝ) (x : ℝ) : mode (b+c) x = mode b x + mode c x := by
  simp only [mode,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem mode_smul (s : ℝ) (b : Fin k → ℝ) (x : ℝ) : mode (s • b) x = s * mode b x := by
  simp only [mode,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

namespace Profile
variable (P : Profile) (u : Point n → ℝ)

def trial (k : ℕ) : Parameters k →ₗ[ℝ] (Point n → ℝ) where
  toFun w x := P.primitive (mode w.2) w.1 (u x)
  map_add' v w := by
    funext x
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,primitive,mode_add]
    have ih (b : Fin k → ℝ) : IntervalIntegrable (fun s => mode b (P.τ s)) volume P.a (u x) :=
      ((mode_smooth b).continuous.comp P.tc).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (ih v.2) (ih w.2)]
    ring
  map_smul' s w := by
    funext x
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,primitive,mode_smul]
    rw [intervalIntegral.integral_const_mul,mul_add]

def trialGrad (w : Parameters k) (x : Point n) (i : Fin n) : ℝ :=
  mode w.2 (P.τ (u x)) * gradient u x i

theorem trial_H1 {Ω : Set (Point n)} (hb : Bornology.IsBounded Ω)
    (hu : ContDiff ℝ 1 u) (w : Parameters k) :
    IsH1 Ω (P.trial u k w) (P.trialGrad u w) := by
  change IsH1 Ω (fun x => P.primitive (mode w.2) w.1 (u x))
    (fun x i => mode w.2 (P.τ (u x)) * gradient u x i)
  exact chain_H1 (F := P.primitive (mode w.2) w.1) (D := fun t => mode w.2 (P.τ t))
    hb hu (P.primitive_deriv (mode_smooth w.2).continuous w.1)
    ((mode_smooth w.2).continuous.comp P.tc)

end Profile
end Henrot
#print axioms Henrot.Profile.trial_H1
end

/-! The normalized weak eigenfunction and its centered integral. -/
noncomputable section
namespace Henrot
open Set MeasureTheory Real Filter

variable {n : ℕ} {Ω : Set (Point n)} {u : Point n → ℝ} {c : ℝ}

def WeakEigen (Ω : Set (Point n)) (u : Point n → ℝ) (c : ℝ) : Prop :=
  ∀ f g, IsH1 Ω f g →
    (∫ x in Ω, ∑ i, gradient u x i * g x i) = c * ∫ x in Ω, u x * f x

structure Eigen (Ω : Set (Point n)) (u : Point n → ℝ) (c : ℝ) : Prop where
  domain : IsDomain Ω
  pos : 0 < c
  smooth : ContDiff ℝ 1 u
  eig : WeakEigen Ω u c
  norm : (∫ x in Ω, u x ^ 2) = 1

theorem Eigen.centered (e : Eigen Ω u c) : (∫ x in Ω, u x) = 0 := by
  have hi := chain_H1 (F := fun _ => 1) (D := fun _ => 0)
    e.domain.2.2.1 e.smooth (fun t => hasDerivAt_const t (1:ℝ)) continuous_const
  have h := e.eig _ _ hi
  simp only [zero_mul,mul_zero,Finset.sum_const_zero,integral_zero,mul_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left e.pos.ne'

def tail (r : ℝ → ℝ) (b x : ℝ) := ∫ s in x..b, s * r s

end Henrot
#print axioms Henrot.Eigen.centered
end
