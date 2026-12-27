import Cuts

/-! Strong derivatives detected on compact portions of the domain. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)} {f : Point n → Point n → ℝ}
    {z : Point n → Scalar U} {v : Fin n → Point n → Scalar U}

def Models (V : Set (Point n)) (z : Point n → Scalar U) (f : Point n → Point n → ℝ) : Prop :=
  ∀ t ∈ V, ⇑(z t) =ᵐ[volume.restrict U] f t

theorem Joint.mono (h : Joint V U f) {S : Set (Point n)} (hs : S ⊆ U) : Joint V S f :=
  fun t ht y hy => h t ht y (hs hy)

def liftC (b : Rounded U) (m : ℕ) := (mult (K b m) U).flip (Graph.unit b.domain)

theorem cut_model (b : Rounded U) (m : ℕ) (hj : Joint V U f)
    (hz : Models V z f) {t : Point n} (ht : t ∈ V) :
    cut b m (z t) = liftC b m (pack (K b m) f t) := by
  apply Lp.ext
  have hu : ⇑(Graph.unit b.domain) =ᵐ[volume.restrict U] (fun _ => (1:ℝ)) :=
    (constant_H1 b.domain).1.coeFn_toLp
  change ⇑(cut b m (z t)) =ᵐ[volume.restrict U]
    ⇑(mult (K b m) U (pack (K b m) f t) (Graph.unit b.domain))
  filter_upwards [cut_coe b m (z t),mult_coe (pack (K b m) f t) (Graph.unit b.domain),
    hz t ht,hu] with y h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,mul_one]
  by_cases h : y ∈ K b m
  · rw [indicator_of_mem h,extend_eq _ h,(hj.mono (K_sub b m)).pack_eq ht,h₃]
  rw [indicator_of_not_mem h,extend_off _ h]

variable (b : Rounded U) (hv : IsOpen V) (hj : Joint V U f)
    (hz : Models V z f) (hd : ∀ i, Models V (v i) (time i f))
include b hv hj hz hd

theorem tested_model (t : Point n) (ht : t ∈ V) (m : ℕ) :
    HasFDerivAt (cut b m ∘ z) ((cut b m).comp (assemble (fun i => v i t))) t := by
  have he : (cut b m).comp (assemble (fun i => v i t)) =
      (liftC b m).comp (diffPack (K b m) f t) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,diffPack,
      assemble_apply,assemble_apply,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,cut_model b m (hj.time_smooth i) (hd i) ht]
  rw [he]
  apply ((liftC b m).hasFDerivAt.comp t ((hj.mono (K_sub b m)).pack_deriv hv ht)).congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds ht] with s hs
  exact cut_model b m hj hz hs

theorem strong_model {t : Point n} (ht : t ∈ V)
    (hc : ContinuousAt (fun u => assemble fun i => v i u) t) :
    HasFDerivAt z (assemble fun i => v i t) t :=
  (norming_cut b).deriv hv (D := fun u => assemble fun i => v i u)
    (tested_model b hv hj hz hd) ht hc

theorem cont_model {t : Point n} (ht : t ∈ V)
    (hb : ∃ B ≥ (0:ℝ), ∀ᶠ s in 𝓝 t, ‖assemble (fun i => v i s)‖ ≤ B) :
    ContinuousAt z t := by
  obtain ⟨B,hB,h⟩ := hb
  exact (norming_cut b).cont hv (D := fun u => assemble fun i => v i u)
    (tested_model b hv hj hz hd) ht hB h

theorem succ_model (k : ℕ) (hdiff : ∀ i, ∀ t ∈ V, ContDiffAt ℝ k (v i) t)
    (t : Point n) (ht : t ∈ V) : ContDiffAt ℝ (↑k+1) z t := by
  have hs (u : Point n) (hu : u ∈ V) := assemble_contDiffAt (g := v) (fun i => hdiff i u hu)
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨V,hv.mem_nhds ht,?_⟩,hs t ht⟩
  exact fun s hs' => strong_model b hv hj hz hd hs' (hs s hs').continuousAt

end Henrot.Slide
#print axioms Henrot.Slide.succ_model
#print axioms Henrot.Slide.cont_model
end
