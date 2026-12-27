import RegularInterface

/-! Local differentiability detected by norming families. The two uses
will be evaluation on a compact set and truncation inside a domain. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric Asymptotics
open scoped ContDiff
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} (P : ι → H →L[ℝ] Y)

structure Norming : Prop where
  small : ∀ i, ‖P i‖ ≤ 1
  norm : ∀ x : H, ∀ B : ℝ, 0 ≤ B → (∀ i, ‖P i x‖ ≤ B) → ‖x‖ ≤ B

variable {P} {f : E → H} {D : E → E →L[ℝ] H} {V : Set E}
    (hP : Norming P) (hV : IsOpen V)
    (ht : ∀ t ∈ V, ∀ i, HasFDerivAt (P i ∘ f) ((P i).comp (D t)) t)
include hP hV ht

theorem Norming.bound {t : E} (tv : t ∈ V) (A : E →L[ℝ] H)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ᶠ s in 𝓝 t, ‖D s - A‖ ≤ C) :
    ∀ᶠ s in 𝓝 t, ‖f s - f t - A (s-t)‖ ≤ C * ‖s-t‖ := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hV.mem_nhds tv) h)
  filter_upwards [ball_mem_nhds t hr] with s hs
  apply hP.norm _ _ (mul_nonneg hc (norm_nonneg _))
  intro i
  have h₁ (u) (hu : u ∈ ball t r) :
      ‖(P i).comp (D u) - (P i).comp A‖ ≤ C := by
    rw [←ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hP.small i)).trans (hb hu).2)
  have hl := (convex_ball t r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun u hu => (ht u (hb hu).1 i).hasFDerivWithinAt) h₁ (mem_ball_self hr) hs
  rw [map_sub,map_sub]
  exact hl

theorem Norming.deriv {t : E} (tv : t ∈ V) (hd : ContinuousAt D t) :
    HasFDerivAt f (D t) t := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro c hc
  have he := hd.eventually (ball_mem_nhds (D t) hc)
  have hl := hP.bound hV ht tv (D t) hc.le (he.mono fun s hs => by
    rw [←dist_eq_norm]
    exact (show dist (D s) (D t) < c from hs).le)
  have hh : Tendsto (fun x => t+x) (𝓝 0) (𝓝 t) := by
    simpa only [id_eq,add_zero] using ((continuous_const.add continuous_id).tendsto (0:E) :
      Tendsto (fun x => t+x) _ (𝓝 (t+0)))
  simpa only [add_sub_cancel_left] using hh.eventually hl

theorem Norming.cont {t : E} (tv : t ∈ V) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ s in 𝓝 t, ‖D s‖ ≤ C) : ContinuousAt f t := by
  have hl := hP.bound hV ht tv 0 hc (by simpa only [sub_zero] using h)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun s => C * ‖s-t‖) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq,sub_self,norm_zero,mul_zero] using
      ((continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto t :
        Tendsto (fun s => C * ‖s-t‖) _ (𝓝 (C*‖t-t‖)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _)
  simpa only [ContinuousLinearMap.zero_apply,sub_zero] using hl

end Henrot.Slide
#print axioms Henrot.Slide.Norming.deriv
#print axioms Henrot.Slide.Norming.cont
end
