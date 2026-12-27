import Complete

/-! Indexing and statement audit.  Multiplicity is counted by the dimension
of a trial family in L².  Check dimension, separation of the parameters in
L², the zero mode and monotonicity independently of the upper bound. -/
noncomputable section
namespace Henrot
open Set MeasureTheory
variable {n j k : ℕ} {Ω : Set (Point n)}

theorem parameter_dimension (k : ℕ) : Module.finrank ℝ (Parameters k) = k+1 := by
  simp [Parameters,Module.finrank_prod,Module.finrank_pi,add_comm]

theorem separates {f : Parameters k →ₗ[ℝ] (Point n → ℝ)}
    (h : ∀ w, w ≠ 0 → 0 < mass Ω (f w)) {v w : Parameters k}
    (he : f v =ᵐ[volume.restrict Ω] f w) : v = w := by
  by_contra hn
  have hz : mass Ω (f (v-w)) = 0 := by
    unfold mass
    rw [map_sub]
    apply integral_eq_zero_of_ae
    filter_upwards [he] with x hx
    simp [hx]
  exact (h (v-w) (sub_ne_zero.mpr hn)).ne' hz

def zeroth : Parameters 0 →ₗ[ℝ] (Point n → ℝ) where
  toFun w _ := w.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zero_mode (ho : IsDomain Ω) : (0:ℝ) ∈ admissibleBounds Ω 0 := by
  refine ⟨le_rfl,zeroth,fun _ _ _ => 0,?_,?_,?_⟩
  · intro w
    have hc := chain_H1 (F := fun _ => w.1) (D := fun _ => 0)
      ho.2.2.1 (u := fun _ => (0:ℝ)) contDiff_const
      (fun t => hasDerivAt_const t w.1) continuous_const
    simpa only [zero_mul] using hc
  · intro w hw
    have hp : w.1 ≠ 0 := by
      intro h
      exact hw (Prod.ext h (Subsingleton.elim _ _))
    have hh := mul_pos (sq_pos_of_ne_zero hp) (volume_pos ho)
    rw [←integral_const_mul] at hh
    simpa only [mul_one] using hh
  · intro w
    simp [energy]

theorem neumann_zero (ho : IsDomain Ω) : neumann Ω 0 = 0 := by
  have hb : BddBelow (admissibleBounds Ω 0) := ⟨0,fun _ h => h.1⟩
  exact le_antisymm (csInf_le hb (zero_mode ho))
    (le_csInf ⟨0,zero_mode ho⟩ fun _ h => h.1)

def pad (_h : j ≤ k) : Parameters j →ₗ[ℝ] Parameters k where
  toFun w := (w.1,fun i => if h' : i.val < j then w.2 ⟨i.val,h'⟩ else 0)
  map_add' u v := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    by_cases hi : i.val < j <;> simp [hi]
  map_smul' t u := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    by_cases hi : i.val < j <;> simp [hi]

theorem monotone_neumann (hn : 0 < n) (ho : IsDomain Ω) : Monotone (neumann Ω) := by
  intro j k hj
  by_cases hk : k = 0
  · rw [show j = k by omega]
  have hb : BddBelow (admissibleBounds Ω j) := ⟨0,fun _ h => h.1⟩
  apply le_csInf (trials_exist hn ho (Nat.pos_of_ne_zero hk))
  rintro c ⟨hc,f,g,ht,hm,he⟩
  apply csInf_le hb
  refine ⟨hc,f.comp (pad hj),g ∘ pad hj,fun w => ht _,?_,fun w => he _⟩
  intro w hw
  apply hm
  intro h
  apply hw
  refine Prod.ext ?_ ?_
  · have h₀ := congrArg (fun u : Parameters k => u.1) h
    exact h₀
  funext i
  have h₁ := congrArg (fun u : Parameters k => u.2 (i.castLE hj)) h
  simpa [pad] using h₁

/-- Statement with all domain hypotheses and the indexing convention visible. -/
theorem checked {Ω : Set (Fin n → ℝ)} (hn : 0 < n) (hne : Ω.Nonempty)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω) (hk : 0 < k) :
    Module.finrank ℝ (Parameters k) = k+1 ∧ (admissibleBounds Ω k).Nonempty ∧
    neumann Ω 0 = 0 ∧ 0 < neumann Ω 1 ∧ Monotone (neumann Ω) ∧
    neumann Ω k ≤ (k:ℝ)^2 * neumann Ω 1 ∧ neumann Ω k / neumann Ω 1 ≤ (k:ℝ)^2 := by
  have h : IsDomain Ω := ⟨hne,ho,hb,hc⟩
  exact ⟨parameter_dimension k,trials_exist hn h hk,neumann_zero h,first_positive hn h,
    monotone_neumann hn h,henrot hn h hk,henrot_ratio hn h hk⟩

end Henrot
#print Henrot.IsDomain
#print Henrot.test
#print Henrot.IsH1
#print Henrot.mass
#print Henrot.energy
#print Henrot.admissibleBounds
#print Henrot.neumann
#check Henrot.checked
#print axioms Henrot.parameter_dimension
#print axioms Henrot.separates
#print axioms Henrot.zero_mode
#print axioms Henrot.neumann_zero
#print axioms Henrot.monotone_neumann
#print axioms Henrot.checked
end
