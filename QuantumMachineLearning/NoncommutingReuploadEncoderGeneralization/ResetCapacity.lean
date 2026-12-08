module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetEndpoints

set_option autoImplicit false
set_option warningAsError true

/-!
# Two-sided empirical capacity of the full fixed-width reset-bank class

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Width, row budgets and write budget constrain one and the same ordered
list of channels, before choosing the training record. -/
@[expose] public def fixedResetClass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (B r : ℝ) : Set (E → ℝ) :=
  {f | ∃ gs : List (ResetGate E), gs.length = m ∧ writeBudget gs ≤ B ∧
    (∀ g ∈ gs, g.probability ∈ Set.Icc 0 1 ∧ ‖g.first‖ ≤ r ∧ ‖g.second‖ ≤ r) ∧
    f = resetDifference gs}

/-- The convex update of target Z stays inside its physical range at every gate. -/
public theorem resetScore_range (gs : List (ResetGate E)) (b : Bool) (x : E)
    (h : ∀ g ∈ gs, g.probability ∈ Set.Icc 0 1) : |resetScore b x gs| ≤ 1 := by
  induction gs with
  | nil => simp [resetScore]
  | cons g gs ih =>
    obtain ⟨hp, hp'⟩ := h g (by simp)
    have hrest := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp'), abs_of_nonneg hp]
    exact (add_le_add (mul_le_mul_of_nonneg_left hrest (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hp)).trans_eq (by ring)

/-- Both endpoints of the same legal family participate in the signed
supremum of the full width-m+1 model, on each individual sign record. -/
public theorem fixedResetClass_lower (m : ℕ) {B r : ℝ} (hB : 0 ≤ B) (hr : Real.pi/2 ≤ r)
    (x : E) (hx : ‖x‖ = 1) {n : ℕ} (hn : 0 < n) :
    ((min 1 B / 2) * Real.sqrt ((n : ℝ)/3)) / n ≤
      empiricalSignedComplexity (fixedResetClass E (m+1) B r) (fun _ : Fin n => x) := by
  let f₀ := resetDifference (paddedBank m (min 1 B) (0 : E))
  let f₁ := resetDifference (paddedBank m (min 1 B) ((Real.pi/2) • x))
  have mem (w : E) (hw : ‖w‖ ≤ r) :
      resetDifference (paddedBank m (min 1 B) w) ∈ fixedResetClass E (m+1) B r := by
    obtain ⟨hl, hb, hg⟩ := paddedBank_admissible m hB w hw
    exact ⟨_, hl, hb, hg, rfl⟩
  have hsub : ({f₀,f₁} : Set (E → ℝ)) ⊆ fixedResetClass E (m+1) B r := by
    apply Set.pair_subset
    · exact mem _ (by simpa using (show 0 ≤ r by linarith [Real.pi_pos]))
    · exact mem _ (by simpa [norm_smul, hx, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le] using hr)
  refine (reset_repeated_lower m hB x hx hn).trans ?_
  unfold empiricalSignedComplexity
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.expect_le_expect
  intro σ _
  let total := fun f : E → ℝ => ∑ i, fairSign (σ i) * f x
  have bound : BddAbove (total '' fixedResetClass E (m+1) B r) := by
    refine ⟨∑ _ : Fin n, (2 : ℝ), ?_⟩
    rintro z ⟨f, ⟨gs, _, _, ha, rfl⟩, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    have h (b : Bool) := resetScore_range gs b x fun g hg => (ha g hg).1
    have h0 := abs_le.mp (h false)
    have h1 := abs_le.mp (h true)
    cases he : σ i <;> simp [fairSign, resetDifference] <;> linarith
  change sSup (total '' ({f₀,f₁} : Set (E → ℝ))) ≤ _
  exact csSup_le_csSup bound (Set.Nonempty.image total (Set.insert_nonempty _ _)) (Set.image_mono hsub)

/-- The uniform affine upper bound and the repeated-input lower bound concern
the identical fixed-width class and budgets. -/
public theorem fixedResetClass_bounds {ι : Type*} [Fintype ι] (m : ℕ)
    {B r R : ℝ} (hB : 0 ≤ B) (hr : Real.pi/2 ≤ r) (hR : 1 < R) {n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1)
    (x₀ : EuclideanSpace ℝ ι) (hunit : ‖x₀‖ = 1) :
    empiricalSignedComplexity (fixedResetClass (EuclideanSpace ℝ ι) (m+1) B r) x ≤
      ((Real.exp (R*r) + Real.exp (R*(r+r))) * min 1 B) *
        Real.sqrt ((1-R⁻¹^2)⁻¹) / Real.sqrt n ∧
    ((min 1 B/2) * Real.sqrt ((n : ℝ)/3)) / n ≤
      empiricalSignedComplexity (fixedResetClass (EuclideanSpace ℝ ι) (m+1) B r)
        (fun _ : Fin n => x₀) := by
  refine ⟨?_, fixedResetClass_lower m hB hr x₀ hunit hn⟩
  apply empiricalSignedComplexity_fourier_le hn hR (mul_nonneg (by positivity)
    (le_min (by norm_num) hB))
  · have hw : ‖(0 : EuclideanSpace ℝ ι)‖ ≤ r := by simp; linarith [Real.pi_pos]
    obtain ⟨hl, hb, hg⟩ := paddedBank_admissible m hB (0 : EuclideanSpace ℝ ι) hw
    exact ⟨_, _, hl, hb, hg, rfl⟩
  · exact hx
  · rintro f ⟨gs, _, hb, ha, rfl⟩
    refine ⟨resetAtoms gs, (resetAtoms_mass gs (zero_le_one.trans hR.le) ha).trans ?_,
      fun i => (resetAtoms_eval gs (x i)).symm⟩
    exact mul_le_mul_of_nonneg_left
      ((writeProbability_bounds gs (fun g hg => (ha g hg).1)).2.trans (min_le_min_left 1 hb))
      (by positivity)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
