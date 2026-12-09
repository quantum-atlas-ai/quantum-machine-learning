module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.Accuracy

/-!

# Independent validation concentration

For every fixed trained predictor, fresh independent tests give a normalized
zero-one validation score.  The proved finite-product Hoeffding interface gives
an upper-deviation bound at the actual population accuracy.  Instantiating the
deviation by `γ / 2` yields the `exp (-m * γ² / 2)` term needed by the
above-ceiling validation argument.  This theorem does not itself assert the
real-versus-ideal hard-bit indistinguishability needed for unseen learners.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The normalized number of successes in independent tests of the same fixed predictor. -/
@[nolint unusedArguments]
def validationScore {X : Type} [Fintype X] [DecidableEq X]
    (_μ : FinDist X) (E : X → Prop) [DecidablePred E] (m : ℕ)
    (samples : Fin m → X) : ℝ :=
  weightedSum (fun _ : Fin m => (m : ℝ)⁻¹)
    (fun _ x => if E x then (1 : ℝ) else 0) samples

/-- The expected validation score is exactly the one-test event probability. -/
theorem validationScore_expectation {X : Type} [Fintype X] [DecidableEq X]
    (μ : FinDist X) (E : X → Prop) [DecidablePred E] {m : ℕ} (hm : 0 < m) :
    (independentBlock μ m).expect (validationScore μ E m) = eventMass μ E := by
  unfold validationScore independentBlock
  rw [Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces.independent_weighted_expectation]
  change (∑ _i : Fin m, (m : ℝ)⁻¹ * μ.expect (fun x => if E x then (1 : ℝ) else 0)) = _
  rw [← eventMass_eq_expect_indicator]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp

/-- The sum of squared weights for a normalized independent validation score is `1 / m`. -/
theorem validationScore_weight_sq_sum {m : ℕ} (hm : 0 < m) :
    (∑ _i : Fin m, ((m : ℝ)⁻¹) ^ 2 * ((1 : ℝ) - 0) ^ 2) = (m : ℝ)⁻¹ := by
  simp only [sub_zero, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp

/-- A normalized independent validation score has upper-deviation tail at most
`exp (-2 * m * u²)` about its actual event probability. -/
theorem validation_upper_tail {X : Type} [Fintype X] [DecidableEq X]
    (μ : FinDist X) (E : X → Prop) [DecidablePred E] {m : ℕ} (hm : 0 < m)
    {u : ℝ} (hu : 0 < u) :
    eventMass (independentBlock μ m)
        (fun samples => u ≤ validationScore μ E m samples - eventMass μ E) ≤
      Real.exp (-2 * m * u ^ 2) := by
  classical
  have hden := validationScore_weight_sq_sum hm
  have h := independent_weighted_hoeffding_signed (fun _ : Fin m => μ)
    (fun _ : Fin m => (m : ℝ)⁻¹) (fun _ x => if E x then (1 : ℝ) else 0)
    (fun _ => 0) (fun _ => 1) u 1 (fun _ => by norm_num)
    (fun _ x => by by_cases hx : E x <;> simp [hx]) hu (by norm_num)
    (by rw [hden]; positivity)
  have hv := validationScore_expectation μ E hm
  unfold validationScore independentBlock at hv
  rw [hv, hden] at h
  have hexponent : -2 * u ^ 2 / (m : ℝ)⁻¹ = -2 * m * u ^ 2 := by
    have hr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp
  rw [hexponent] at h
  simp only [one_mul] at h
  unfold independentBlock validationScore
  convert h using 1

/-- If a predictor's real population accuracy exceeds a ceiling by `γ`, a validation score
exceeding the midpoint has probability at most `exp (-m * γ² / 2)` below that ceiling. -/
theorem validation_midpoint_tail {X : Type} [Fintype X] [DecidableEq X]
    (μ : FinDist X) (E : X → Prop) [DecidablePred E] {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 0 < γ) :
    eventMass (independentBlock μ m)
        (fun samples => γ / 2 ≤ validationScore μ E m samples - eventMass μ E) ≤
      Real.exp (-(m : ℝ) * γ ^ 2 / 2) := by
  have h := validation_upper_tail μ E hm (half_pos hγ)
  convert h using 1
  ring

end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
