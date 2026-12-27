import RegularInterface
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth extension from square-integrable derivatives of every order

Theorem `Henrot.Extend.smooth_extension_at` gives a smooth function on the
whole ambient space, agreeing with the input at every point of the domain
in a neighborhood of the prescribed point. The final theorem supplies
`Henrot.Extension` in the notation of RegularInterface.

1. Average radial integrals with weight t^n and descend in the exponent
   by integration by parts. Every coordinate derivative is bounded on U.
2. Extrapolate by a Taylor polynomial along a fixed inward vector. Two
   consecutive scales differ by O(t^(m+1)) in every spatial derivative
   for fixed degree m, even if the finer scale uses degree m+1.
3. Localize to a collar of width t. The product estimates track one
   inverse power of t per derivative of the cutoff.
4. Let the degree increase slowly on dyadic scales. Every fixed derivative
   of the resulting increments has a summable geometric majorant in the
   tail. On the domain the sum telescopes to the original function.
-/

/-! ## Ray Average -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

theorem in_domain (ho : IsDomain U) (hf : AllOrders U f) {x : Point n} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ f x := hf.1.contDiffAt (ho.2.1.mem_nhds hx)

theorem partial_single (i : Fin n) (L : List (Fin n)) :
    partials (D 1 i f) L = partials f (L ++ [i]) := by
  induction L with
  | nil => rfl
  | cons j L ih => simp only [List.cons_append,partials,ih]

theorem partial_all (ho : IsDomain U) (hf : AllOrders U f) (i : Fin n) :
    AllOrders U (D 1 i f) := by
  refine ⟨fun x hx => (D_smooth 1 i (in_domain ho hf hx)).contDiffWithinAt,?_⟩
  intro L
  rw [partial_single]
  exact hf.2 _

theorem partial_all_list (ho : IsDomain U) (hf : AllOrders U f) (L : List (Fin n)) :
    AllOrders U (partials f L) := by
  induction L with
  | nil => exact hf
  | cons i L ih => exact partial_all ho ih i

theorem integral_all (ho : IsDomain U) (hf : AllOrders U f) : IntegrableOn f U := by
  letI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ho.2.2.1.measure_lt_top⟩
  exact (allOrders_start hf).integrable (by norm_num)

def Average (U B : Set (Point n)) (F : Point n → Point n → ℝ) :=
  ∃ C : ℝ, ∀ x ∈ U, ∃ H : Point n → ℝ,
    IntegrableOn H B ∧ (∫ y in B, H y) ≤ C ∧ ∀ y ∈ B, |F x y| ≤ H y

variable {F G : Point n → Point n → ℝ}

theorem Average.mono (h : Average U B F) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ x ∈ U, ∀ y ∈ B, |G x y| ≤ M * |F x y|) : Average U B G := by
  obtain ⟨C,h⟩ := h
  refine ⟨M*C,fun x hx => ?_⟩
  obtain ⟨H,hi,hb,ha⟩ := h x hx
  exact ⟨fun y => M*H y,hi.const_mul M, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb hm,
    fun y hy => (he x hx y hy).trans (mul_le_mul_of_nonneg_left (ha y hy) hm)⟩

theorem Average.sub (h : Average U B F) (k : Average U B G) :
    Average U B (fun x y => F x y - G x y) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,k⟩ := k
  refine ⟨C+D,fun x hx => ?_⟩
  obtain ⟨H,hi,hb,ha⟩ := h x hx
  obtain ⟨K,ki,kb,ka⟩ := k x hx
  exact ⟨fun y => H y + K y, hi.add ki, by rw [integral_add hi ki]; exact add_le_add hb kb,
    fun y hy => (abs_sub _ _).trans (add_le_add (ha y hy) (ka y hy))⟩

theorem Average.sum {ι : Type} [Fintype ι] {A : ι → Point n → Point n → ℝ}
    (h : ∀ i, Average U B (A i)) : Average U B (fun x y => ∑ i, A i x y) := by
  unfold Average at h
  choose C hc using h
  refine ⟨∑ i, C i,fun x hx => ?_⟩
  choose H hi hb ha using fun i => hc i x hx
  refine ⟨fun y => ∑ i, H i y,integrable_finset_sum _ (fun i _ => hi i),?_,?_⟩
  · rw [integral_finset_sum _ (fun i _ => hi i)]
    exact Finset.sum_le_sum fun i _ => hb i
  · intro y hy
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ha i y hy)

theorem Average.point (h : Average U B (fun x _ => f x)) (hv : 0 < volume.real B)
    (hb : volume B < ⊤) (hB : MeasurableSet B) : ∃ C : ℝ, ∀ x ∈ U, |f x| ≤ C := by
  obtain ⟨C,h⟩ := h
  refine ⟨C / volume.real B,fun x hx => ?_⟩
  obtain ⟨H,hi,hb',ha⟩ := h x hx
  have hle : (∫ _y in B, |f x|) ≤ ∫ y in B, H y := by
    apply integral_mono_ae (integrableOn_const.mpr (Or.inr hb)) hi
    filter_upwards [ae_restrict_mem hB]
      with y hy using ha y hy
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hle
  exact (le_div_iff₀ hv).mpr (hle.trans hb')

end Henrot.Extend
#print axioms Henrot.Extend.partial_all_list
#print axioms Henrot.Extend.Average.point
end

/-! ## Ray Scale -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

def ray (m : ℕ) (f : Point n → ℝ) (x y : Point n) :=
  ∫ t in Ioc (0:ℝ) 1, t^m * f (shrink x t y)

theorem on_segment (ho : IsDomain U) {x y : Point n} (hx : x ∈ U) (hy : y ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : shrink x t y ∈ U :=
  ho.2.2.2.add_smul_sub_mem hx hy ht

theorem ray_top (ho : IsDomain U) (hB : IsCompact B) (hbu : B ⊆ U)
    (hf : AllOrders U f) : Average U B (ray n f) := by
  let K := ∫ z in U, |f z|
  refine ⟨K,fun x hx => ?_⟩
  let A := fun (y : Point n) (t : ℝ) => |t^n * f (shrink x t y)|
  have hi : Integrable (Function.uncurry A)
      ((volume.restrict B).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set _ (Set.prod_mono (Subset.refl B) Ioc_subset_Icc_self)
    apply ContinuousOn.integrableOn_compact (hB.prod isCompact_Icc)
    have hh : Continuous (fun z : Point n × ℝ => shrink x z.2 z.1) :=
      continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
    exact ((continuous_snd.continuousOn.pow n).mul (hf.1.continuousOn.comp hh.continuousOn
      (fun z hz => on_segment ho hx (hbu hz.1) hz.2))).abs
  refine ⟨fun y => ∫ t in Ioc (0:ℝ) 1, A y t,hi.integral_prod_left,?_,?_⟩
  · rw [integral_integral_swap hi]
    have hle : (∫ t in Ioc (0:ℝ) 1, ∫ y in B, A y t) ≤ ∫ _t in Ioc (0:ℝ) 1, K := by
      apply integral_mono_ae hi.integral_prod_right (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hs : shrink x t '' B ⊆ U := by
        rintro _ ⟨y,hy,rfl⟩
        exact on_segment ho hx (hbu hy) ⟨ht.1.le,ht.2⟩
      have he := shrink_estimate x ht.1 hs (integral_all ho hf).abs (fun z => abs_nonneg (f z))
      have ht' : 0 < t^n := pow_pos ht.1 _
      simp only [Function.uncurry,A, abs_mul, abs_of_pos ht', integral_const_mul]
      exact (mul_le_mul_of_nonneg_left he ht'.le).trans_eq (mul_inv_cancel_left₀ ht'.ne' K)
    simpa [setIntegral_const,Measure.real,Real.volume_Ioc] using hle
  · intro y _
    simpa only [ray,A,Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Ioc (0:ℝ) 1)) (fun t => t^n * f (shrink x t y))

theorem ray_step (ho : IsDomain U) (hbu : B ⊆ U) {m : ℕ}
    (hf : ∀ i, Average U B (ray m (D 1 i f))) :
    Average U B (fun x y => ∑ i, (y-x) i * ray m (D 1 i f) x y) := by
  obtain ⟨R,hR⟩ := ho.2.2.1.exists_norm_le
  apply Average.sum
  intro i
  apply (hf i).mono (show 0 ≤ |R|+|R| by positivity)
  intro x hx y hy
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (y-x) i).trans ((norm_sub_le _ _).trans
    (add_le_add ((hR y (hbu hy)).trans (le_abs_self _)) ((hR x hx).trans (le_abs_self _))))

end Henrot.Extend
#print axioms Henrot.Extend.ray_top
#print axioms Henrot.Extend.ray_step
end

/-! ## Ray Bound -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

theorem ray_identity (ho : IsDomain U) (hf : AllOrders U f)
    {x y : Point n} (hx : x ∈ U) (hy : y ∈ U) (m : ℕ) :
    (m:ℝ) * ray (m-1) f x y + (∑ i, (y-x) i * ray m (D 1 i f) x y) =
      f y - (0:ℝ)^m * f x := by
  let A := fun t => (m:ℝ) * (t^(m-1) * f (shrink x t y))
  let G := fun i t => (y-x) i * (t^m * D 1 i f (shrink x t y))
  let g := fun (t : ℝ) => t^m * f (shrink x t y)
  have h (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt g (A t + ∑ i, G i t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hd := (in_domain ho hf (on_segment ho hx hy ht)).differentiableAt (by simp)
    have h₁ : HasDerivAt (fun s => shrink x s y) (y-x) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    have h₂ := ((hasDerivAt_id' t).pow m).mul (hd.hasFDerivAt.comp_hasDerivAt t h₁)
    convert h₂ using 1
    rw [grad_decomp,Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · simp only [A,Function.comp_apply,mul_assoc,one_mul]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [G,D,axis,one_smul,gradient]
      ring
  have ht : Continuous (fun t => shrink x t y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hu : MapsTo (fun t => shrink x t y) (Icc (0:ℝ) 1) U :=
    fun _ h => on_segment ho hx hy h
  have ia : IntegrableOn A (Ioc 0 1) :=
    ((continuous_const.continuousOn.mul ((continuous_id.continuousOn.pow _).mul
      (hf.1.continuousOn.comp ht.continuousOn hu))).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
  have ig (i : Fin n) : IntegrableOn (G i) (Ioc 0 1) :=
    ((continuous_const.continuousOn.mul ((continuous_id.continuousOn.pow _).mul
      ((partial_all ho hf i).1.continuousOn.comp ht.continuousOn hu))).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (ia.add (integrable_finset_sum _ (fun i _ => ig i))))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_add ia
      (integrable_finset_sum _ (fun i _ => ig i)),integral_finset_sum _ (fun i _ => ig i)] at q
  simpa only [g,A,G,integral_const_mul,ray,one_pow,one_mul,shrink_one,
    show shrink x 0 y = x by simp [shrink]] using q

theorem avg_endpoint (ho : IsDomain U) (hbu : B ⊆ U) (hf : AllOrders U f) :
    Average U B (fun _ y => f y) :=
  ⟨_,fun _ _ => ⟨fun y => |f y|, IntegrableOn.mono_set (integral_all ho hf).abs hbu,le_rfl,fun _ _ => le_rfl⟩⟩

theorem ray_mean (ho : IsDomain U) (hB : IsCompact B) (hbu : B ⊆ U)
    (m : ℕ) (hm : m ≤ n) (hf : AllOrders U f) : Average U B (ray m f) := by
  induction hm using Nat.decreasingInduction generalizing f with
  | self => exact ray_top ho hB hbu hf
  | @of_succ m hm ih =>
    have hg := ray_step (f := f) ho hbu (m := m+1) (fun i => ih (partial_all ho hf i))
    apply ((avg_endpoint ho hbu hf).sub hg).mono (M := ((m:ℝ)+1)⁻¹) (by positivity)
    intro x hx y hy
    have he := ray_identity ho hf hx (hbu hy) (m+1)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,zero_pow (Nat.succ_ne_zero _),
      zero_mul,sub_zero] at he
    have hpos : 0 < (m:ℝ)+1 := by positivity
    have q := eq_sub_of_add_eq he
    rw [← q,abs_mul,abs_of_pos hpos,inv_mul_cancel_left₀ hpos.ne']

theorem uniform (ho : IsDomain U) (hf : AllOrders U f) :
    ∃ C : ℝ, ∀ x ∈ U, |f x| ≤ C := by
  obtain ⟨p,hp⟩ := ho.1
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.2.1.mem_nhds hp)
  have hk := isCompact_closedBall p r
  have hv : 0 < volume.real (closedBall p r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' hk.measure_lt_top.ne
  have hg := ray_step (f := f) ho hb (m := 0) (fun i => ray_mean ho hk hb 0
    (Nat.zero_le _) (partial_all ho hf i))
  apply Average.point _ hv hk.measure_lt_top hk.measurableSet
  apply ((avg_endpoint ho hb hf).sub hg).mono (M := 1) zero_le_one
  intro x hx y hy
  have he := ray_identity ho hf hx (hb hy) 0
  simp only [Nat.cast_zero,zero_mul,zero_add,pow_zero,one_mul] at he
  rw [he,sub_sub_cancel,one_mul]

end Henrot.Extend
#print axioms Henrot.Extend.ray_identity
#print axioms Henrot.Extend.uniform
end

/-! ## Jet Bound -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {g : Point n → ℝ} {x v : Point n}

theorem p_smooth (h : ContDiffAt ℝ ∞ f x) (L : List (Fin n)) :
    ContDiffAt ℝ ∞ (partials f L) x := by
  induction L with
  | nil => exact h
  | cons i L ih => exact D_smooth 1 i ih

theorem p_congr (h : f =ᶠ[𝓝 x] g) (L : List (Fin n)) :
    partials f L =ᶠ[𝓝 x] partials g L := by
  induction L with
  | nil => exact h
  | cons i L ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    exact D_congr 1 i hy

def along (v : Point n) (f : Point n → ℝ) (x : Point n) := fderiv ℝ f x v

theorem along_smooth (h : ContDiffAt ℝ ∞ f x) (v : Point n) :
    ContDiffAt ℝ ∞ (along v f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem along_twice (h : ContDiffAt ℝ ∞ f x) (v w : Point n) :
    along v (along w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold along
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem along_comm (h : ContDiffAt ℝ ∞ f x) (v : Point n) (i : Fin n) :
    D 1 i (along v f) x = along v (D 1 i f) x := by
  change along _ (along _ _) _ = along _ (along _ _) _
  rw [along_twice h,along_twice h]
  exact h.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) _ _

theorem p_along (ho : IsDomain U) (hs : ∀ y ∈ U, ContDiffAt ℝ ∞ f y)
    (v : Point n) (L : List (Fin n)) (hx : x ∈ U) :
    partials (along v f) L x = along v (partials f L) x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [partials,partials,← along_comm (p_smooth (hs x hx) L)]
    apply D_congr
    filter_upwards [ho.2.1.mem_nhds hx] with y hy using ih hy

def BoundedJets (U : Set (Point n)) (f : Point n → ℝ) : Prop :=
  (∀ x ∈ U, ContDiffAt ℝ ∞ f x) ∧
  ∀ L, ∃ C : ℝ, ∀ x ∈ U, |partials f L x| ≤ C

theorem jet_start (ho : IsDomain U) (hf : AllOrders U f) : BoundedJets U f :=
  ⟨fun _ hx => in_domain ho hf hx, fun L => uniform ho (partial_all_list ho hf L)⟩

theorem BoundedJets.step (ho : IsDomain U) (hf : BoundedJets U f) (v : Point n) :
    BoundedJets U (along v f) := by
  refine ⟨fun x hx => along_smooth (hf.1 x hx) v, fun L => ?_⟩
  choose C hc using fun i => hf.2 (i :: L)
  refine ⟨∑ i, C i * |v i|, fun x hx => ?_⟩
  rw [p_along ho hf.1 v L hx,along,grad_decomp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := hc i x hx
  simp only [partials,D,axis,one_smul] at hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

def jet (v : Point n) (f : Point n → ℝ) : ℕ → Point n → ℝ
  | 0 => f
  | m+1 => along v (jet v f m)

theorem jet_bounded (ho : IsDomain U) (hf : BoundedJets U f) (v : Point n) (m : ℕ) :
    BoundedJets U (jet v f m) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact ih.step ho v

end Henrot.Extend
#print axioms Henrot.Extend.p_along
#print axioms Henrot.Extend.jet_bounded
end

/-! ## Jet Rules -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {g : Point n → ℝ} {x v : Point n}

def Near (f : Point n → ℝ) (x : Point n) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

theorem Near.at' (h : Near f x) : ContDiffAt ℝ ∞ f x := Filter.Eventually.self_of_nhds h

theorem Near.add (h : Near f x) (k : Near g x) : Near (fun y => f y + g y) x := by
  filter_upwards [h,k] with y hy ky using hy.add ky

theorem Near.cmul (a : ℝ) (h : Near f x) : Near (fun y => a * f y) x := by
  filter_upwards [h] with y hy using contDiffAt_const.mul hy

theorem p_add (hf : Near f x) (hg : Near g x) (L : List (Fin n)) :
    partials (fun y => f y + g y) L x = partials f L x + partials g L x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [partials]
    rw [← D_add 1 i ((p_smooth hf.at' L).differentiableAt (by simp))
      ((p_smooth hg.at' L).differentiableAt (by simp))]
    apply D_congr
    filter_upwards [Filter.Eventually.eventually_nhds hf,
      Filter.Eventually.eventually_nhds hg] with y hy ky using ih hy ky

theorem p_cmul (a : ℝ) (hf : Near f x) (L : List (Fin n)) :
    partials (fun y => a * f y) L x = a * partials f L x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [partials]
    have he : partials (fun y => a * f y) L =ᶠ[𝓝 x] fun y => a * partials f L y := by
      filter_upwards [Filter.Eventually.eventually_nhds hf] with y hy using ih hy
    rw [D_congr 1 i he, D_mul 1 i (differentiableAt_const _) ((p_smooth hf.at' L).differentiableAt (by simp)),
      D_const,mul_zero,add_zero]

theorem p_sub (hf : Near f x) (hg : Near g x) (L : List (Fin n)) :
    partials (fun y => f y - g y) L x = partials f L x - partials g L x := by
  simpa only [neg_one_mul,sub_eq_add_neg,p_cmul (-1) hg] using
    (p_add hf (hg.cmul (-1)) L).trans (congrArg (partials f L x + ·) (p_cmul (-1) hg L))

theorem p_shift (ho : IsDomain U) (hf : BoundedJets U f) (L : List (Fin n)) (hx : x+v ∈ U) :
    partials (fun y => f (y+v)) L x = partials f L (x+v) := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    have he : partials (fun y => f (y+v)) L =ᶠ[𝓝 x] fun y => partials f L (y+v) := by
      filter_upwards [(continuous_id.add continuous_const).continuousAt
        (ho.2.1.mem_nhds hx)] with y hy using ih hy
    have hd := (p_smooth (hf.1 _ hx) L).differentiableAt (by simp)
    rw [partials,partials,D_congr 1 i he,D,D]
    change fderiv ℝ (partials f L ∘ (fun y => id y+v)) x _ = _
    rw [fderiv_comp x hd ((differentiableAt_id).add_const _),fderiv_add_const]
    simp

theorem p_zero (L : List (Fin n)) : partials (fun _ => 0) L = fun _ => 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [partials,ih]; exact funext (D_const 1 i 0)

end Henrot.Extend
#print axioms Henrot.Extend.p_add
#print axioms Henrot.Extend.p_sub
#print axioms Henrot.Extend.p_cmul
#print axioms Henrot.Extend.p_shift
end

/-! ## Taylor Packet -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {x v : Point n} {t : ℝ}

theorem p_jet (ho : IsDomain U) (hf : BoundedJets U f) (v : Point n) (m : ℕ)
    (L : List (Fin n)) (hx : x ∈ U) :
    partials (jet v f m) L x = jet v (partials f L) m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [jet,jet,p_along ho (jet_bounded ho hf v m).1 v L hx,along,along]
    have he : partials (jet v f m) L =ᶠ[𝓝 x] jet v (partials f L) m := by
      filter_upwards [ho.2.1.mem_nhds hx] with y hy using ih hy
    rw [he.fderiv_eq]

def coeff : ℕ → ℝ
  | 0 => 1
  | m+1 => -coeff m / (m+1:ℝ)

/-- Truncated Taylor extrapolation from the translated interior point. -/
def packet (v : Point n) (f : Point n → ℝ) : ℕ → ℝ → Point n → ℝ
  | 0, t, y => f (y+t • v)
  | m+1, t, y => packet v f m t y + coeff (m+1) * t^(m+1) * jet v f (m+1) (y+t • v)

@[simp] theorem packet_zero (v : Point n) (f : Point n → ℝ) (m : ℕ) (x : Point n) :
    packet v f m 0 x = f x := by
  induction m with
  | zero => simp [packet]
  | succ m ih => simp [packet,ih]

theorem shifted_near (ho : IsDomain U) (hf : BoundedJets U f) (hx : x+v ∈ U) :
    Near (fun y => f (y+v)) x := by
  filter_upwards [(continuous_id.add continuous_const).continuousAt
    (ho.2.1.mem_nhds hx)] with y hy
  exact (hf.1 _ hy).comp y (contDiffAt_id.add contDiffAt_const)

theorem packet_near (ho : IsDomain U) (hf : BoundedJets U f) (m : ℕ)
    (hx : x+t • v ∈ U) : Near (packet v f m t) x := by
  induction m with
  | zero => exact shifted_near ho hf hx
  | succ m ih =>
    exact ih.add ((shifted_near ho (jet_bounded ho hf v (m+1)) hx).cmul _)

theorem p_packet (ho : IsDomain U) (hf : BoundedJets U f) (m : ℕ)
    (L : List (Fin n)) (hx : x+t • v ∈ U) :
    partials (packet v f m t) L x = packet v (partials f L) m t x := by
  induction m with
  | zero => exact p_shift ho hf L hx
  | succ m ih =>
    have hn := shifted_near ho (jet_bounded ho hf v (m+1)) hx
    have he := p_add (packet_near ho hf m hx) (hn.cmul (coeff (m+1) * t^(m+1))) L
    rw [p_cmul _ hn,p_shift ho (jet_bounded ho hf v (m+1)) L hx,p_jet ho hf,ih] at he
    exact he
    exact hx

end Henrot.Extend
#print axioms Henrot.Extend.p_jet
#print axioms Henrot.Extend.packet_near
#print axioms Henrot.Extend.p_packet
end

/-! ## Taylor Estimate -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {x v : Point n} {t : ℝ}

theorem coeff_rec (m : ℕ) : coeff (m+1) * ((m:ℝ)+1) = -coeff m := by
  rw [coeff,div_mul_cancel₀ _ (by positivity)]

theorem packet_diff (ho : IsDomain U) (hf : BoundedJets U f)
    (m : ℕ) (hx : x+t • v ∈ U) :
    HasDerivAt (fun s : ℝ => packet v f m s x)
      (coeff m * t^m * jet v f (m+1) (x+t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have hj (k : ℕ) : HasDerivAt (fun s : ℝ => jet v f k (x+s • v))
      (jet v f (k+1) (x+t • v)) t :=
    (((jet_bounded ho hf v k).1 _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
  induction m with
  | zero => rw [coeff,pow_zero,one_mul,one_mul]; exact hj 0
  | succ m ih =>
    have hs := ih.add ((((hasDerivAt_id' t).pow (m+1)).const_mul (coeff (m+1))).mul (hj (m+1)))
    convert hs using 1
    simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_one,←mul_assoc,coeff_rec]
    ring

theorem bounded_jet (ho : IsDomain U) (hf : BoundedJets U f) (v : Point n) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, |jet v f m x| ≤ C := by
  obtain ⟨C,hc⟩ := (jet_bounded ho hf v m).2 []
  exact ⟨|C|,abs_nonneg _,fun x hx => (hc x hx).trans (le_abs_self _)⟩

theorem packet_estimate (ho : IsDomain U) (hf : BoundedJets U f) (v : Point n) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Point n) (a b : ℝ), 0 ≤ a → a ≤ b →
      (∀ s ∈ Icc a b, x+s • v ∈ U) →
      |packet v f m b x - packet v f m a x| ≤ C * b^(m+1) := by
  obtain ⟨K,hK,hk⟩ := bounded_jet ho hf v (m+1)
  refine ⟨|coeff m| * K,by positivity,fun x a b ha hab h => ?_⟩
  have hb := ha.trans hab
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (C := |coeff m| * b^m*K)
    (fun s hs => (packet_diff ho hf m (h s hs)).hasDerivWithinAt)
    (fun s hs => show ‖coeff m * s^m * jet v f (m+1) (x+s • v)‖ ≤ _ by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (ha.trans hs.1)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hs.1) hs.2.le m)
        (abs_nonneg _)) (hk _ (h s (Ico_subset_Icc_self hs))) (abs_nonneg _) (by positivity))
    b (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs] at he
  apply he.trans
  calc
    _ ≤ |coeff m| * b^m*K*b := mul_le_mul_of_nonneg_left (sub_le_self _ ha) (by positivity)
    _ = _ := by ring

end Henrot.Extend
#print axioms Henrot.Extend.packet_diff
#print axioms Henrot.Extend.packet_estimate
end

/-! ## Taylor Step -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

theorem packet_step (ho : IsDomain U) (hf : BoundedJets U f) (v : Point n) (m r : ℕ)
    (hr : r = m ∨ r = m+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ (x : Point n),
      (∀ s ∈ Icc t (2*t), x+s • v ∈ U) →
      |packet v f r t x - packet v f m (2*t) x| ≤ C * t^(m+1) := by
  obtain ⟨K,hK,hk⟩ := bounded_jet ho hf v (m+1)
  obtain ⟨A,hA,ha⟩ := packet_estimate ho hf v m
  refine ⟨|coeff (m+1)| * K + A * 2^(m+1), by positivity, fun t ht x h => ?_⟩
  have ht' : t ≤ 2*t := by linarith
  have h₁ : |packet v f r t x - packet v f m t x| ≤ |coeff (m+1)| * K * t^(m+1) := by
    rcases hr with rfl|rfl
    · rw [sub_self,abs_zero]; positivity
    · rw [packet,add_sub_cancel_left,abs_mul,abs_mul,abs_pow,abs_of_pos ht,mul_right_comm _ K]
      exact mul_le_mul_of_nonneg_left (hk _ (h t (left_mem_Icc.mpr ht'))) (by positivity)
  rw [add_mul]
  refine (abs_sub_le _ (packet v f m t x) _).trans (add_le_add h₁ ?_)
  rw [abs_sub_comm,mul_assoc A,← mul_pow]
  exact ha x _ _ ht.le ht' h

def delta (v : Point n) (f : Point n → ℝ) (m r : ℕ) (t : ℝ) (x : Point n) :=
  packet v f r t x - packet v f m (2*t) x

theorem delta_bound (ho : IsDomain U) (hf : AllOrders U f) (v : Point n) (m r : ℕ)
    (hr : r = m ∨ r = m+1) (L : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ (x : Point n),
      (∀ s ∈ Icc t (2*t), x+s • v ∈ U) →
      |partials (delta v f m r t) L x| ≤ C * t^(m+1) := by
  obtain ⟨C,hC,hc⟩ := packet_step ho (jet_start ho (partial_all_list ho hf L)) v m r hr
  refine ⟨C,hC,fun t ht x h => ?_⟩
  have ht' : t ≤ 2*t := by linarith
  have ha := h t (left_mem_Icc.mpr ht')
  have hb := h (2*t) (right_mem_Icc.mpr ht')
  have hf' := jet_start ho hf
  unfold delta
  rw [p_sub (packet_near ho hf' r ha) (packet_near ho hf' m hb),
    p_packet ho hf' r L ha,p_packet ho hf' m L hb]
  exact hc t ht x h

end Henrot.Extend
#print axioms Henrot.Extend.delta_bound
end

/-! ## Scaled Jets -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {R : ℝ → Set (Point n)} {F G : ℝ → Point n → ℝ} {a b k : ℕ}

def Small (t : ℝ) := 0 < t ∧ 2*t ≤ 1

theorem Small.le_one {t : ℝ} (ht : Small t) : t ≤ 1 := by linarith [ht.1,ht.2]

def Estimate (R : ℝ → Set (Point n)) (b : ℕ) (F : ℝ → Point n → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Small t → ∀ x ∈ R t, |F t x| ≤ C * t^b

structure Tame (R : ℝ → Set (Point n)) (k b : ℕ) (F : ℝ → Point n → ℝ) : Prop where
  smooth : ∀ t, Small t → ∀ x ∈ R t, Near (F t) x
  bound : ∀ L : List (Fin n), L.length ≤ k →
    Estimate R b (fun t x => t^L.length * partials (F t) L x)

def sD (i : Fin n) (F : ℝ → Point n → ℝ) (t : ℝ) (x : Point n) := t * D 1 i (F t) x

theorem Tame.fewer (h : Tame R k b F) {l : ℕ} (hl : l ≤ k) : Tame R l b F :=
  ⟨h.smooth,fun L hL => h.bound L (hL.trans hl)⟩

theorem Tame.base (h : Tame R k b F) : Estimate R b F := by
  simpa only [List.length_nil,partials,pow_zero,one_mul] using h.bound [] (Nat.zero_le _)

theorem sD_near {t : ℝ} {x : Point n} (h : Near (F t) x) (i : Fin n) :
    Near (sD i F t) x := by
  filter_upwards [h] with y hy using contDiffAt_const.mul (D_smooth 1 i hy)

theorem p_sD {t : ℝ} {x : Point n} (h : Near (F t) x) (i : Fin n) (L : List (Fin n)) :
    t^L.length * partials (sD i F t) L x =
      t^(L ++ [i]).length * partials (F t) (L ++ [i]) x := by
  have hn : Near (D 1 i (F t)) x := by
    filter_upwards [h] with y hy using D_smooth 1 i hy
  unfold sD
  rw [p_cmul t hn,partial_single,List.length_append,List.length_singleton,pow_succ,mul_assoc]

theorem Tame.diff (h : Tame R (k+1) b F) (i : Fin n) : Tame R k b (sD i F) := by
  refine ⟨fun t ht x hx => sD_near (h.smooth t ht x hx) i,fun L hL => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound (L ++ [i]) (by simpa using hL)
  refine ⟨C,hC,fun t ht x hx => ?_⟩
  dsimp only
  rw [p_sD (h.smooth t ht x hx) i L]
  exact hc t ht x hx

theorem tame_zero (hs : ∀ t, Small t → ∀ x ∈ R t, Near (F t) x)
    (h : Estimate R b F) : Tame R 0 b F := by
  refine ⟨hs,fun L hL => ?_⟩
  have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL)
  subst L
  simpa only [List.length_nil,partials,pow_zero,one_mul] using h

theorem tame_next (h : Tame R 0 b F) (hd : ∀ i, Tame R k b (sD i F)) :
    Tame R (k+1) b F := by
  refine ⟨h.smooth,fun L hL => ?_⟩
  cases L using List.reverseRecOn with
  | nil => exact h.bound [] le_rfl
  | append_singleton L i =>
    obtain ⟨C,hC,hc⟩ := (hd i).bound L (by simpa using hL)
    refine ⟨C,hC,fun t ht x hx => ?_⟩
    dsimp only
    rw [← p_sD (h.smooth t ht x hx) i L]
    exact hc t ht x hx

end Henrot.Extend
#print axioms Henrot.Extend.Tame.diff
#print axioms Henrot.Extend.tame_next
end

/-! ## Scaled Product -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {R : ℝ → Set (Point n)} {F G : ℝ → Point n → ℝ} {a b k : ℕ}

theorem Tame.congr (h : Tame R k b F)
    (he : ∀ t, Small t → ∀ x ∈ R t, F t =ᶠ[𝓝 x] G t) :
    Tame R k b G := by
  constructor
  · intro t ht x hx
    filter_upwards [h.smooth t ht x hx,(he t ht x hx).eventuallyEq_nhds] with y hy eq
    exact hy.congr_of_eventuallyEq eq.symm
  · intro L hL
    obtain ⟨C,hC,hc⟩ := h.bound L hL
    refine ⟨C,hC,fun t ht x hx => ?_⟩
    dsimp only
    rw [← (p_congr (he t ht x hx) L).self_of_nhds]
    exact hc t ht x hx

theorem Tame.add (h : Tame R k b F) (g : Tame R k b G) :
    Tame R k b (fun t x => F t x + G t x) := by
  refine ⟨fun t ht x hx => (h.smooth t ht x hx).add (g.smooth t ht x hx),fun L hL => ?_⟩
  obtain ⟨A,hA,ha⟩ := h.bound L hL
  obtain ⟨B,hB,hb⟩ := g.bound L hL
  refine ⟨A+B,add_nonneg hA hB,fun t ht x hx => ?_⟩
  dsimp only
  rw [p_add (h.smooth t ht x hx) (g.smooth t ht x hx) L,mul_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha t ht x hx) (hb t ht x hx))

theorem Tame.mul_base (h : Tame R k a F) (g : Tame R k b G) :
    Tame R 0 (a+b) (fun t x => F t x * G t x) := by
  apply tame_zero
  · intro t ht x hx
    filter_upwards [h.smooth t ht x hx,g.smooth t ht x hx] with y hy gy using hy.mul gy
  obtain ⟨A,hA,ha⟩ := h.base
  obtain ⟨B,hB,hb⟩ := g.base
  refine ⟨A*B,mul_nonneg hA hB,fun t ht x hx => ?_⟩
  dsimp only
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  have ht' := ht.1
  exact mul_le_mul (ha t ht x hx) (hb t ht x hx) (abs_nonneg _) (by positivity)

theorem Tame.mul (h : Tame R k a F) (g : Tame R k b G) :
    Tame R k (a+b) (fun t x => F t x * G t x) := by
  induction k generalizing F G with
  | zero => exact h.mul_base g
  | succ k ih =>
    refine tame_next (h.mul_base g) fun i => ?_
    apply ((ih (h.fewer (Nat.le_succ k)) (g.diff i)).add
      (ih (h.diff i) (g.fewer (Nat.le_succ k)))).congr
    intro t ht x hx
    filter_upwards [h.smooth t ht x hx,g.smooth t ht x hx] with y hy gy
    dsimp only [sD]
    rw [D_mul 1 i (hy.differentiableAt (by simp)) (gy.differentiableAt (by simp))]
    ring

end Henrot.Extend
#print axioms Henrot.Extend.Tame.mul
end

/-! ## Transition -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {κ : ℝ → ℝ} {R : ℝ → Set (Point n)}

def Step (κ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ κ ∧ ∃ a b : ℝ, (∀ z < 0, κ z = a) ∧ (∀ z > 1, κ z = b)

theorem first_step : Step smoothTransition :=
  ⟨smoothTransition.contDiff,0,1,fun _ h => smoothTransition.zero_of_nonpos h.le,
    fun _ h => smoothTransition.one_of_one_le h.le⟩

theorem Step.diff (h : Step κ) : Step (deriv κ) := by
  obtain ⟨hd,a,b,ha,hb⟩ := h
  refine ⟨?_,0,0,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact (hd.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  · intro z hz
    have he : κ =ᶠ[𝓝 z] fun _ => a := by
      filter_upwards [gt_mem_nhds hz] with y hy using ha y hy
    rw [he.deriv_eq,deriv_const']
  · intro z hz
    have he : κ =ᶠ[𝓝 z] fun _ => b := by
      filter_upwards [lt_mem_nhds hz] with y hy using hb y hy
    rw [he.deriv_eq,deriv_const']

theorem Step.bound (h : Step κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |κ z| ≤ C := by
  obtain ⟨hd,a,b,ha,hb⟩ := h
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine ⟨|a| + |b| + |K|,by positivity,fun z => ?_⟩
  rcases lt_or_ge z 0 with h|h
  · rw [ha z h]; linarith [abs_nonneg b,abs_nonneg K]
  rcases lt_or_ge 1 z with h'|h'
  · rw [hb z h']; linarith [abs_nonneg a,abs_nonneg K]
  have hh := hK z ⟨h,h'⟩
  rw [Real.norm_eq_abs] at hh
  linarith [le_abs_self K,abs_nonneg a,abs_nonneg b]

theorem fixed_tame (hK : IsCompact B) (hR : ∀ t, Small t → R t ⊆ B) (k : ℕ)
    (hf : ContDiff ℝ ∞ f) : Tame R k 0 (fun _ => f) := by
  refine ⟨fun _ _ _ _ => Eventually.of_forall fun _ => hf.contDiffAt, fun L _ => ?_⟩
  have hc : Continuous (partials f L) := continuous_iff_continuousAt.mpr fun _ =>
    (p_smooth hf.contDiffAt L).continuousAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|,abs_nonneg _,fun t ht x hx => ?_⟩
  dsimp only
  have h := hC x (hR t ht hx)
  rw [Real.norm_eq_abs] at h
  rw [abs_mul,abs_pow,abs_of_pos ht.1,pow_zero,mul_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.le_one)).trans
    (h.trans (le_abs_self _))

end Henrot.Extend
#print axioms Henrot.Extend.Step.diff
#print axioms Henrot.Extend.fixed_tame
end

/-! ## Scaled Cutoff -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

variable {κ : ℝ → ℝ} {R : ℝ → Set (Point n)}

def layer (f : Point n → ℝ) (κ : ℝ → ℝ) (t : ℝ) (x : Point n) := κ (1 + t⁻¹ * f x)

theorem layer_smooth (hf : ContDiff ℝ ∞ f) (h : Step κ) (t : ℝ) :
    ContDiff ℝ ∞ (layer f κ t) :=
  h.1.comp (contDiff_const.add (contDiff_const.mul hf))

theorem layer_identity (hf : ContDiff ℝ ∞ f) (h : Step κ) (i : Fin n)
    (t : ℝ) (ht : Small t) (x : Point n) :
    D 1 i f x * layer f (deriv κ) t x = sD i (layer f κ) t x := by
  have hd := (((hf.differentiable (by simp) x).hasFDerivAt.const_mul t⁻¹).const_add (1:ℝ))
  have he := ((h.1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hd).fderiv
  change fderiv ℝ f x (axis 1 i) * deriv κ (1+t⁻¹*f x) =
    t * fderiv ℝ (κ ∘ (fun y => 1+t⁻¹*f y)) x (axis 1 i)
  rw [he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  have ht' := ht.1.ne'
  field_simp
  exact mul_comm _ _

theorem layer_tame (hK : IsCompact B) (hR : ∀ t, Small t → R t ⊆ B) (k : ℕ)
    (hf : ContDiff ℝ ∞ f) (h : Step κ) : Tame R k 0 (layer f κ) := by
  have hz (ψ : ℝ → ℝ) (hh : Step ψ) : Tame R 0 0 (layer f ψ) := by
    apply tame_zero
    · exact fun t _ _ _ => Eventually.of_forall fun _ => (layer_smooth hf hh t).contDiffAt
    obtain ⟨C,hC,hc⟩ := hh.bound
    exact ⟨C,hC,fun _ _ _ _ => by rw [pow_zero,mul_one]; exact hc _⟩
  induction k generalizing κ with
  | zero => exact hz κ h
  | succ k ih =>
    apply tame_next (hz κ h)
    intro i
    have hd : ContDiff ℝ ∞ (D 1 i f) :=
      contDiff_iff_contDiffAt.mpr fun _ => D_smooth 1 i hf.contDiffAt
    apply ((fixed_tame hK hR k hd).mul (ih h.diff)).congr
    intro t ht _ _
    exact Eventually.of_forall (layer_identity hf h i t ht)

end Henrot.Extend
#print axioms Henrot.Extend.layer_identity
#print axioms Henrot.Extend.layer_tame
end

/-! ## Collar -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

structure Collar (U : Set (Point n)) (z : Point n) where
  v : Point n
  ρ : ContDiffBump z
  A : Point n → ℝ
  smooth : ContDiff ℝ ∞ A
  pos : ∀ x ∈ U, 0 < A x
  inside : ∀ x ∈ closedBall z ρ.rOut, ∀ s : ℝ, 0 < s → s ≤ 1 → -s ≤ A x → x+s • v ∈ U

variable {z x : Point n}

theorem collar_exists (b : Rounded U) (z : Point n) : Nonempty (Collar U z) := by
  obtain ⟨p,hp⟩ := b.domain.1
  rw [b.set] at hp
  change b.F p < 1 at hp
  let c := (1-b.F p)/2
  let v := p-z
  have hc : 0 < c := by dsimp [c]; linarith
  have hh : {y | b.F (y+v) < 1-c} ∈ 𝓝 z := by
    have hF : Continuous (fun y => b.F (y+v)) :=
      b.smooth.continuous.comp (continuous_id.add continuous_const)
    apply (isOpen_lt hF continuous_const).mem_nhds
    change b.F (z+v) < 1-c
    rw [show z+v = p by dsimp [v]; abel]
    dsimp [c]; linarith
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  let ρ : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨v,ρ,fun y => (1-b.F y)/c,(contDiff_const.sub b.smooth).div_const _,?_,?_⟩
  · intro y hy
    rw [b.set] at hy
    exact div_pos (sub_pos.mpr hy) hc
  intro y hy s hs₀ hs₁ hA
  have hF : b.F (y+v) < 1-c := hs hy
  have hFy : b.F y ≤ 1+s*c := by
    have h := (le_div_iff₀ hc).mp hA
    linarith
  have h := b.convex.2 (mem_univ y) (mem_univ (y+v))
    (sub_nonneg.mpr hs₁) hs₀.le (sub_add_cancel 1 s)
  rw [show (1-s) • y + s • (y+v) = y+s • v by module, smul_eq_mul,smul_eq_mul] at h
  rw [b.set]
  apply h.trans_lt
  have h₁ := mul_le_mul_of_nonneg_left hFy (sub_nonneg.mpr hs₁)
  have h₂ := mul_lt_mul_of_pos_left hF hs₀
  change _ < (1:ℝ)
  nlinarith [mul_nonneg (sq_nonneg s) hc.le]

namespace Collar
variable (d : Collar U z)

def band (t : ℝ) := {x | x ∈ closedBall z d.ρ.rOut ∧ -t ≤ d.A x}

theorem segment {t : ℝ} (ht : Small t) (hx : x ∈ d.band t) :
    ∀ s ∈ Icc t (2*t), x+s • d.v ∈ U :=
  fun s hs => d.inside x hx.1 s (ht.1.trans_le hs.1) (hs.2.trans ht.2)
    ((neg_le_neg hs.1).trans hx.2)

theorem segment_zero {t : ℝ} (ht : Small t) (hx : x ∈ U) (hx' : x ∈ ball z d.ρ.rIn) :
    ∀ s ∈ Icc 0 t, x+s • d.v ∈ U := by
  intro s hs
  rcases hs.1.eq_or_lt with he|h
  · simpa only [← he,zero_smul,add_zero] using hx
  exact d.inside x (ball_subset_closedBall (ball_subset_ball d.ρ.rIn_lt_rOut.le hx')) s h
    (hs.2.trans ht.le_one) ((neg_nonpos.mpr h.le).trans (d.pos x hx).le)

end Collar

end Henrot.Extend
#print axioms Henrot.Extend.collar_exists
#print axioms Henrot.Extend.Collar.segment
#print axioms Henrot.Extend.Collar.segment_zero
end

/-! ## Mask -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

namespace Collar
variable {x z : Point n} (d : Collar U z) {t : ℝ}

def mask (t : ℝ) (x : Point n) := d.ρ x * layer d.A smoothTransition t x

theorem mask_smooth (t : ℝ) : ContDiff ℝ ∞ (d.mask t) :=
  d.ρ.contDiff.mul (layer_smooth d.smooth first_step t)

theorem mask_tame (k : ℕ) : Tame d.band k 0 d.mask := by
  have hK := isCompact_closedBall z d.ρ.rOut
  have hR : ∀ t, Small t → d.band t ⊆ closedBall z d.ρ.rOut := fun _ _ _ hx => hx.1
  exact (fixed_tame hK hR k d.ρ.contDiff).mul (layer_tame hK hR k d.smooth first_step)

theorem mask_eq (ht : Small t) (hx : x ∈ U) (hx' : x ∈ ball z d.ρ.rIn) :
    d.mask t x = 1 := by
  have hp := mul_pos (inv_pos.mpr ht.1) (d.pos x hx)
  rw [mask,d.ρ.one_of_mem_closedBall (ball_subset_closedBall hx'),one_mul,layer,
      smoothTransition.one_of_one_le (by linarith)]

theorem mask_vanish (ht : Small t) (hx : x ∉ d.band t) : d.mask t x = 0 := by
  unfold mask
  by_cases hy : x ∈ closedBall z d.ρ.rOut
  · have hn : d.A x < -t := not_le.mp (fun h => hx ⟨hy,h⟩)
    have he : 1+t⁻¹*d.A x ≤ 0 := by
      rw [← div_eq_inv_mul]
      have hh : d.A x / t ≤ -1 := (div_le_iff₀ ht.1).mpr (by linarith)
      linarith
    rw [layer,smoothTransition.zero_of_nonpos he,mul_zero]
  · rw [d.ρ.zero_of_le_dist (le_of_not_ge (fun h => hy (mem_closedBall.mpr h))),zero_mul]

theorem mask_off (ht : Small t) (hx : x ∉ d.band t) :
    d.mask t =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : IsClosed (d.band t) :=
    isClosed_closedBall.inter (isClosed_le continuous_const d.smooth.continuous)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy using d.mask_vanish ht hy

theorem masked_smooth (ht : Small t)
    (hs : ∀ x ∈ d.band t, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (fun y => d.mask t y * f y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ d.band t
  · exact (d.mask_smooth t).contDiffAt.mul (hs _ hx)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [d.mask_off ht hx] with y hy
  rw [hy,zero_mul]

end Collar

end Henrot.Extend
#print axioms Henrot.Extend.Collar.mask_tame
#print axioms Henrot.Extend.Collar.masked_smooth
end

/-! ## Masked Step -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

namespace Collar
variable {x z : Point n} (d : Collar U z) {t : ℝ} {m r : ℕ}

theorem delta_near (ho : IsDomain U) (hf : AllOrders U f)
    (m r : ℕ) (ht : Small t) (hx : x ∈ d.band t) :
    Near (delta d.v f m r t) x := by
  have h : t ≤ 2*t := by linarith [ht.1]
  have ha := d.segment ht hx t (left_mem_Icc.mpr h)
  have hb := d.segment ht hx (2*t) (right_mem_Icc.mpr h)
  have hf' := jet_start ho hf
  filter_upwards [packet_near ho hf' r ha,packet_near ho hf' m hb] with y hy ky using hy.sub ky

theorem delta_tame (ho : IsDomain U) (hf : AllOrders U f)
    (hr : r = m ∨ r = m+1) (k : ℕ) :
    Tame d.band k (m+1) (delta d.v f m r) := by
  refine ⟨fun _ ht _ hx => d.delta_near ho hf m r ht hx,fun L _ => ?_⟩
  obtain ⟨C,hC,hc⟩ := delta_bound ho hf d.v m r hr L
  refine ⟨C,hC,fun t ht x hx => ?_⟩
  dsimp only
  rw [abs_mul,abs_pow,abs_of_pos ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.le_one)).trans
    (hc t ht.1 x (d.segment ht hx))

def term (f : Point n → ℝ) (m r : ℕ) (t : ℝ) (x : Point n) :=
  d.mask t x * delta d.v f m r t x

theorem term_smooth (ho : IsDomain U) (hf : AllOrders U f)
    (m r : ℕ) (ht : Small t) : ContDiff ℝ ∞ (d.term f m r t) :=
  d.masked_smooth ht (fun _ hx => (d.delta_near ho hf m r ht hx).at')

theorem term_off (f : Point n → ℝ) (m r : ℕ) (ht : Small t)
    (hx : x ∉ d.band t) (L : List (Fin n)) : partials (d.term f m r t) L x = 0 := by
  have he : d.term f m r t =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [d.mask_off ht hx] with y hy
    rw [term,hy,zero_mul]
  rw [(p_congr he L).self_of_nhds,p_zero]

theorem term_bound (ho : IsDomain U) (hf : AllOrders U f) (hr : r = m ∨ r = m+1)
    (L : List (Fin n)) (hL : L.length+1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Small t → ∀ x, |partials (d.term f m r t) L x| ≤ C * t^2 := by
  have h := (d.mask_tame L.length).mul (d.delta_tame ho hf hr L.length)
  obtain ⟨C,hC,hc⟩ := h.bound L le_rfl
  refine ⟨C,hC,fun t ht x => ?_⟩
  by_cases hx : x ∈ d.band t
  · apply le_of_mul_le_mul_left _ (pow_pos ht.1 L.length)
    have h' := hc t ht x hx
    dsimp only at h'
    rw [abs_mul,abs_pow,abs_of_pos ht.1,Nat.zero_add] at h'
    refine h'.trans ?_
    rw [mul_left_comm _ C,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.le_one (by omega)) hC
  rw [d.term_off f m r ht hx,abs_zero]
  positivity

end Collar

end Henrot.Extend
#print axioms Henrot.Extend.Collar.term_smooth
#print axioms Henrot.Extend.Collar.term_bound
end

/-! ## Diagonal -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

/-- Raise the order by one only after all estimates at the new order persist. -/
theorem diagonal (P : ℕ → ℕ → Prop) (hp : ∀ m, ∀ᶠ j in atTop, P m j) :
    ∃ l : ℕ → ℕ, (∀ j, l (j+1) = l j ∨ l (j+1) = l j+1) ∧
      Tendsto l atTop atTop ∧ ∀ᶠ j in atTop, P (l j) j := by
  classical
  let l : ℕ → ℕ := Nat.rec 0 fun j m => if ∀ i ≥ j+1, P (m+1) i then m+1 else m
  have hl (j : ℕ) : l (j+1) = if ∀ i ≥ j+1, P (l j+1) i then l j+1 else l j := rfl
  have hs (j : ℕ) : l (j+1) = l j ∨ l (j+1) = l j+1 := by
    rw [hl]
    split <;> simp
  have hm : Monotone l := monotone_nat_of_le_succ fun j => by
    have := hs j
    omega
  have he (j : ℕ) : l j = 0 ∨ ∀ i ≥ j, P (l j) i := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [hl]
      split
      · exact Or.inr ‹_›
      · exact ih.imp_right fun h i hi => h i (by omega)
  refine ⟨l,hs,tendsto_atTop.2 ?_,?_⟩
  · intro m
    induction m with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ m ih =>
      obtain ⟨j,hj⟩ := eventually_atTop.1 (ih.and (hp (m+1)))
      have h₀ := (hj j le_rfl).1
      have h₁ : m+1 ≤ l (j+1) := by
        rcases h₀.eq_or_lt with h|h
        · rw [hl,← h,if_pos (fun i hi => (hj i (by omega)).2)]
        · exact h.trans_le (hm (Nat.le_succ _))
      exact eventually_atTop.2 ⟨j+1,fun i hi => h₁.trans (hm hi)⟩
  · filter_upwards [hp 0] with j hj
    rcases he j with h|h
    · rw [h]; exact hj
    · exact h j le_rfl

theorem words_eventually (k : ℕ) (P : List (Fin n) → ℕ → Prop)
    (hp : ∀ L, L.length ≤ k → ∀ᶠ j in atTop, P L j) :
    ∀ᶠ j in atTop, ∀ L, L.length ≤ k → P L j := by
  induction k generalizing P with
  | zero =>
    filter_upwards [hp [] le_rfl] with j hj L hL
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL)
    exact he.symm ▸ hj
  | succ k ih =>
    have h (i : Fin n) := ih (fun L => P (i :: L)) (fun L hL => hp _ (Nat.succ_le_succ hL))
    filter_upwards [hp [] (Nat.zero_le _),eventually_all.2 h] with j hj hj' L hL
    cases L with
    | nil => exact hj
    | cons i L => exact hj' i L (Nat.le_of_succ_le_succ hL)

end Henrot.Extend
#print axioms Henrot.Extend.diagonal
#print axioms Henrot.Extend.words_eventually
end

/-! ## Dyadic -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

def radius (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)

theorem radius_succ (j : ℕ) : 2 * radius (j+1) = radius j := by
  unfold radius
  rw [pow_succ _ (j+1)]
  ring

theorem radius_small (j : ℕ) : Small (radius j) := by
  unfold radius Small
  refine ⟨by positivity,?_⟩
  rw [pow_succ,mul_left_comm]
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j)
  linarith

theorem radius_le (j : ℕ) : radius (j+1) ≤ radius j := by
  linarith [(radius_small (j+1)).1,radius_succ j]

theorem radius_sum : Summable radius := by
  simpa only [radius,pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2)

theorem radius_lim : Tendsto radius atTop (𝓝 0) := radius_sum.tendsto_atTop_zero

theorem radius_estimate (C : ℝ) :
    ∀ᶠ j in atTop, C * (radius j)^2 ≤ radius j := by
  have h : Tendsto (fun j => C * radius j) atTop (𝓝 0) := by
    simpa using radius_lim.const_mul C
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with j hj
  rw [pow_two,← mul_assoc]
  exact mul_le_of_le_one_left (radius_small j).1.le hj.le

theorem radius_shift_estimate (C : ℝ) :
    ∀ᶠ j in atTop, C * (radius (j+1))^2 ≤ radius j := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (radius_estimate C)
  exact eventually_atTop.2 ⟨N,fun j hj => (hN (j+1) (by omega)).trans (radius_le j)⟩

end Henrot.Extend
#print axioms Henrot.Extend.radius_small
#print axioms Henrot.Extend.radius_sum
#print axioms Henrot.Extend.radius_estimate
end

/-! ## Schedule -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

namespace Collar
variable {z : Point n} (d : Collar U z)

def patch := ball z d.ρ.rIn

def Accurate (f : Point n → ℝ) (m j : ℕ) :=
  ∀ x ∈ U, x ∈ d.patch → |packet d.v f (m+1) (radius j) x - f x| ≤ radius j

def Controlled (f : Point n → ℝ) (m r j : ℕ) :=
  ∀ L : List (Fin n), L.length ≤ m → ∀ x,
    |partials (d.term f (m+1) (r+1) (radius (j+1))) L x| ≤ radius j

theorem accurate (ho : IsDomain U) (hf : AllOrders U f) (m : ℕ) :
    ∀ᶠ j in atTop, d.Accurate f m j := by
  obtain ⟨C,hC,hc⟩ := packet_estimate ho (jet_start ho hf) d.v (m+1)
  filter_upwards [radius_estimate C] with j hj x hx hx'
  have h := radius_small j
  have he := hc x 0 (radius j) le_rfl h.1.le (d.segment_zero h hx hx')
  rw [packet_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h.1.le h.le_one (by omega : 2 ≤ m+1+1)) hC).trans hj)

theorem controlled (ho : IsDomain U) (hf : AllOrders U f) (m r : ℕ)
    (hr : r = m ∨ r = m+1) : ∀ᶠ j in atTop, d.Controlled f m r j := by
  apply words_eventually m
    (fun L j => ∀ x, |partials (d.term f (m+1) (r+1) (radius (j+1))) L x| ≤ radius j)
  intro L hL
  obtain ⟨C,_,hc⟩ := d.term_bound ho hf (r := r+1) (m := m+1) (by omega) L
    (Nat.succ_le_succ hL)
  filter_upwards [radius_shift_estimate C] with j hj x
  exact (hc _ (radius_small (j+1)) x).trans hj

def increment (f : Point n → ℝ) (l : ℕ → ℕ) (j : ℕ) :=
  d.term f (l j+1) (l (j+1)+1) (radius (j+1))

theorem schedule (ho : IsDomain U) (hf : AllOrders U f) :
    ∃ l : ℕ → ℕ, (∀ᶠ j in atTop, d.Accurate f (l j) j) ∧
      ∀ k : ℕ, ∀ᶠ j in atTop, ∀ L : List (Fin n), L.length ≤ k →
        ∀ x, |partials (d.increment f l j) L x| ≤ radius j := by
  let P (m j : ℕ) := d.Accurate f m j ∧ d.Controlled f m m j ∧ d.Controlled f m (m+1) j
  have hp (m : ℕ) : ∀ᶠ j in atTop, P m j :=
    (d.accurate ho hf m).and ((d.controlled ho hf m m (Or.inl rfl)).and
      (d.controlled ho hf m (m+1) (Or.inr rfl)))
  obtain ⟨l,hs,hl,hp'⟩ := diagonal P hp
  refine ⟨l,hp'.mono (fun _ h => h.1),fun k => ?_⟩
  filter_upwards [hp',hl.eventually (eventually_ge_atTop k)] with j hj hk L hL x
  unfold increment
  rcases hs j with h|h
  · rw [h]; exact hj.2.1 L (hL.trans hk) x
  · rw [h]; exact hj.2.2 L (hL.trans hk) x

end Collar

end Henrot.Extend
#print axioms Henrot.Extend.Collar.accurate
#print axioms Henrot.Extend.Collar.controlled
#print axioms Henrot.Extend.Collar.schedule
end

/-! ## Smooth Sum -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

theorem basis_bound (A : Point n →L[ℝ] ℝ) (v : Point n) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, ‖A (axis 1 i)‖ ≤ M) :
    ‖A v‖ ≤ (n:ℝ) * M * ‖v‖ := by
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, M * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      have he : (Pi.single i (v i) : Point n) = v i • axis 1 i := by
        ext j
        simp only [axis,one_smul,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
        split <;> simp
      rw [he,map_smul,norm_smul,mul_comm]
      exact mul_le_mul (h i) (norm_le_pi_norm v i) (norm_nonneg _) hM
    _ = _ := by simp [mul_assoc]

theorem derivative_bound (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : Point n)
    {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ L : List (Fin n), L.length = k → |partials f L x| ≤ t) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ (n:ℝ)^k * t := by
  induction k generalizing f with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs]
    exact hp [] rfl
  | succ k ih =>
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro w
    rw [iteratedFDeriv_succ_apply_right]
    have he (i : Fin n) :
        ‖iteratedFDeriv ℝ k (fderiv ℝ f) x (Fin.init w) (axis 1 i)‖ ≤
          (n:ℝ)^k * t * ∏ j, ‖Fin.init w j‖ := by
      have hd : ContDiff ℝ ∞ (D 1 i f) :=
        contDiff_iff_contDiffAt.mpr fun _ => D_smooth 1 i hf.contDiffAt
      have hh := ih hd (fun L hl => by
        rw [partial_single]
        exact hp _ (by simp [hl]))
      have hk : (k:WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top)
      rw [← iteratedFDeriv_clm_apply_const_apply (hf.fderiv_right (m := ∞) (by simp)) hk]
      exact ((iteratedFDeriv ℝ k (D 1 i f) x).le_opNorm (Fin.init w)).trans
        (mul_le_mul_of_nonneg_right hh (by positivity))
    refine (basis_bound _ _ (M := (n:ℝ)^k * t * ∏ j, ‖Fin.init w j‖) (by positivity) he).trans ?_
    rw [Fin.prod_univ_castSucc (fun j => ‖w j‖),pow_succ]
    change (n:ℝ) * ((n:ℝ)^k * t * ∏ j : Fin k, ‖w j.castSucc‖) * ‖w (Fin.last k)‖ ≤ _
    exact le_of_eq (by ring)

theorem smooth_series {u : ℕ → Point n → ℝ} {b : ℕ → ℝ}
    (hs : ∀ j, ContDiff ℝ ∞ (u j)) (hb : Summable b) (hn : ∀ j, 0 ≤ b j)
    (hp : ∀ k : ℕ, ∀ᶠ j in atTop, ∀ L : List (Fin n), L.length ≤ k →
      ∀ x, |partials (u j) L x| ≤ b j) :
    ContDiff ℝ ∞ (fun x => ∑' j, u j x) := by
  refine contDiff_tsum_of_eventually (v := fun k j => (n:ℝ)^k * b j) hs
    (fun k _ => hb.mul_left _) (fun k _ => ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hp k] with j hj x
  exact derivative_bound (hs j) k x (hn j) (fun L h => hj L h.le x)

end Henrot.Extend
#print axioms Henrot.Extend.derivative_bound
#print axioms Henrot.Extend.smooth_series
end

/-! ## Smooth Extension -/

noncomputable section
namespace Henrot.Extend
open Real Set Filter Topology MeasureTheory Metric Euclid
open scoped ContDiff
variable {n : ℕ} {U B : Set (Point n)} {f : Point n → ℝ}

theorem telescope {u a : ℕ → ℝ} {b : ℝ}
    (hu : Summable u) (he : ∀ j, u j = a (j+1) - a j)
    (ha : ∀ᶠ j in atTop, |a j - b| ≤ radius j) :
    b = a 0 + ∑' j, u j := by
  have hl : Tendsto a atTop (𝓝 b) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ha,radius_lim.eventually (gt_mem_nhds hε)] with j hj h
    rw [Real.dist_eq]
    exact hj.trans_lt h
  have ht : Tendsto (fun j => a 0 + ∑ i ∈ Finset.range j, u i) atTop
      (𝓝 (a 0 + ∑' i, u i)) := tendsto_const_nhds.add hu.hasSum.tendsto_sum_nat
  have eq (j : ℕ) : a 0 + ∑ i ∈ Finset.range j, u i = a j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ,← add_assoc,ih,he]; ring
  simp_rw [eq] at ht
  exact tendsto_nhds_unique hl ht

theorem smooth_extension_at (b : Rounded U) (hf : AllOrders U f) (z : Point n) :
    ∃ V : Set (Point n), IsOpen V ∧ z ∈ V ∧
      ∃ g : Point n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ U, x ∈ V → f x = g x := by
  obtain ⟨d⟩ := collar_exists b z
  obtain ⟨l,ha,hp⟩ := d.schedule b.domain hf
  let u := d.increment f l
  let a (j : ℕ) := packet d.v f (l j+1) (radius j)
  have hs (j) : ContDiff ℝ ∞ (u j) :=
    d.term_smooth b.domain hf _ _ (radius_small (j+1))
  have hsum := smooth_series hs radius_sum (fun j => (radius_small j).1.le) hp
  have h₀ : ContDiff ℝ ∞ (fun x => d.mask (radius 0) x * a 0 x) := by
    apply d.masked_smooth (radius_small 0)
    intro x hx
    have ht := radius_small 0
    have he := d.segment ht hx (radius 0) (left_mem_Icc.mpr (by linarith [ht.1]))
    exact (packet_near b.domain (jet_start b.domain hf) (l 0+1) he).at'
  refine ⟨d.patch,isOpen_ball,mem_ball_self d.ρ.rIn_pos,_,
    h₀.add hsum,fun x hx hx' => ?_⟩
  dsimp only
  rw [d.mask_eq (radius_small 0) hx hx',one_mul]
  apply telescope (u := fun j => u j x) (a := fun j => a j x)
  · apply Summable.of_norm_bounded_eventually_nat radius radius_sum
    filter_upwards [hp 0] with j hj
    rw [Real.norm_eq_abs]
    exact hj [] le_rfl x
  · intro j
    unfold u Collar.increment Collar.term delta
    rw [d.mask_eq (radius_small (j+1)) hx hx',one_mul,radius_succ]
  · exact ha.mono fun _ h => h x hx hx'

theorem extension (n : ℕ) : Henrot.Extension n := by
  intro U b _ f hf x _
  obtain ⟨V,hV,hx,g,hg,he⟩ := smooth_extension_at b hf x
  refine ⟨V,hV,hx,g,hg.contDiffOn,?_⟩
  filter_upwards [ae_restrict_mem b.domain.2.1.measurableSet] with y hy using he y hy

end Henrot.Extend
#print axioms Henrot.Extend.smooth_extension_at
#print axioms Henrot.Extend.extension
end
