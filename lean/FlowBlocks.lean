import BlockMatrix

/-! The graph and equation operators in moving coordinates. -/
noncomputable section
namespace Henrot.Slide
open Real Set Filter Topology Metric MeasureTheory Graph Euclid
open scoped ContDiff Classical
variable {n : ℕ} {U V : Set (Point n)}

theorem joint_mul {a c : Point n → Point n → ℝ} (ha : Joint V U a) (hc : Joint V U c) :
    Joint V U (fun t y => a t y * c t y) :=
  fun _ ht _ hy => (ha _ ht _ hy).mul (hc _ ht _ hy)

theorem weight_start (ho : IsDomain U) {a : Point n → Point n → ℝ}
    (ha : Joint V (closure U) a) (hv : 0 ∈ V) {c : ℝ} (h : ∀ y, a 0 y = c)
    (u : Scalar U) : weight ho a 0 u = c • u := by
  apply Lp.ext
  filter_upwards [weight_coe ho ha hv u,Lp.coeFn_smul c u] with y hh hy
  simp only [hh,hy,h,Pi.smul_apply,smul_eq_mul]

namespace Flow
variable (P : Flow U V) (ho : IsDomain U)

def M (i j : Fin n) (t y : Point n) := D 1 i (fun z => P.T t z j) y
def N (i j : Fin n) (t y : Point n) := jac P.T t y * D 1 j (fun z => P.S t z i) (P.T t y)

theorem M_smooth (i j : Fin n) : Joint V (closure U) (P.M i j) := by
  have h := P.smoothT.coord univ j
  intro t ht y _
  apply ((h.space_smooth i) t ht y (mem_univ _)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (P.openV.mem_nhds ht)] with p hp
  exact (h.space_eq hp (mem_univ p.2) i).symm

theorem N_smooth (i j : Fin n) : Joint V (closure U) (P.N i j) := by
  have h := P.smoothS.coord univ i
  apply joint_mul (P.smoothT.jac_smooth _)
  intro t ht y _
  have g := ((h.space_smooth j) t ht (P.T t y) (mem_univ _)).comp
    (t,y) (f := fun p : Point n × Point n => (p.1,P.T p.1 p.2))
    (contDiffAt_fst.prodMk (P.smoothT t ht y))
  apply g.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (P.openV.mem_nhds ht)] with p hp
  exact (h.space_eq hp (mem_univ (P.T p.1 p.2)) j).symm

def L (t : Point n) := block (1 : Scale U) (fun i j => weight ho (P.M i j) t)
def R (t : Point n) :=
  block (weight ho (jac P.T) t) (fun i j => weight ho (P.N i j) t)
def B (t : Point n) := (put U none).comp (weight ho (jac P.T) t)

theorem L_smooth (t : Point n) (ht : t ∈ V) : ContDiffAt ℝ ∞ (P.L ho) t :=
  block_smooth (a := fun _ => (1 : Scale U))
    (B := fun s i j => weight ho (P.M i j) s) contDiffAt_const
    (fun i j => weight_smooth ho P.openV (P.M_smooth i j) ht)

theorem R_smooth (t : Point n) (ht : t ∈ V) : ContDiffAt ℝ ∞ (P.R ho) t :=
  block_smooth (a := weight ho (jac P.T))
    (B := fun s i j => weight ho (P.N i j) s)
    (weight_smooth ho P.openV (P.smoothT.jac_smooth _) ht)
    (fun i j => weight_smooth ho P.openV (P.N_smooth i j) ht)

theorem B_smooth (t : Point n) (ht : t ∈ V) : ContDiffAt ℝ ∞ (P.B ho) t :=
  contDiffAt_const.clm_comp (weight_smooth ho P.openV (P.smoothT.jac_smooth _) ht)

theorem jac_start (y : Point n) : jac P.T 0 y = 1 := by
  rw [jac,P.startT,fderiv_id,ContinuousLinearMap.det]
  exact LinearMap.det_id

theorem L_start : P.L ho 0 = 1 := by
  refine block_one _ _ (fun _ => rfl) ?_
  intro i j u
  have hh (y : Point n) : P.M i j 0 y = if i = j then (1:ℝ) else 0 := by
    rw [M,P.startT,D]
    simp only [id_eq]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j y).fderiv]
    change axis 1 i j = _
    simp [axis,Pi.single_apply,eq_comm]
  rw [weight_start ho (P.M_smooth i j) P.base hh]
  split <;> simp

theorem R_start : P.R ho 0 = 1 := by
  refine block_one _ _ (fun u => ?_) ?_
  · rw [weight_start ho (P.smoothT.jac_smooth _) P.base P.jac_start,one_smul]
  intro i j u
  have hh (y : Point n) : P.N i j 0 y = if i = j then (1:ℝ) else 0 := by
    rw [N,P.jac_start,one_mul,P.startS,D]
    simp only [id_eq]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) i (P.T 0 y)).fderiv]
    change axis 1 j i = _
    simp [axis,Pi.single_apply]
  rw [weight_start ho (P.N_smooth i j) P.base hh]
  split <;> simp

end Flow
end Henrot.Slide
#print axioms Henrot.Slide.Flow.L_start
#print axioms Henrot.Slide.Flow.R_start
#print axioms Henrot.Slide.Flow.R_smooth
end
