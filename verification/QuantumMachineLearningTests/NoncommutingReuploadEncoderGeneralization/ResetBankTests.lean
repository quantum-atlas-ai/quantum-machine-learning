module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetChannel
import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetCapacity

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- Both outcomes of the reset channel give the claimed physical target observable. -/
example (p : ℝ) : mixedCopyAdjoint p (wireZ true) =
    ((1-p : ℝ) : ℂ) • wireZ true + (p : ℂ) • wireZ false := mixedCopy_targetZ p

/-- Both independently trained uploads and all write probabilities can vary
on the same deterministic Euclidean sample. -/
example {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n) {B R r : ℝ}
    (hB : 0 ≤ B) (hR : 1 < R) (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1) :
    empiricalSignedComplexity
      {f | ∃ gs : List (ResetGate (EuclideanSpace ℝ ι)), writeBudget gs ≤ B ∧
        (∀ g ∈ gs, g.probability ∈ Set.Icc 0 1 ∧ ‖g.first‖ ≤ r ∧ ‖g.second‖ ≤ r) ∧
        f = resetDifference gs} x ≤
      ((Real.exp (R*r) + Real.exp (R*(r+r))) * min 1 B) *
        Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n :=
  empiricalSignedComplexity_reset_le hn hB hR x hx

/-- Two admissible endpoint encoders at each positive width realize the lower
bound on the same reset-score difference and the same empirical complexity. -/
example {ι : Type*} [Fintype ι] (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) {n : ℕ} (hn : 0 < n) :
    ((min 1 B / 2) * Real.sqrt ((n : ℝ)/3)) / n ≤
      empiricalSignedComplexity
        {resetDifference (paddedBank m (min 1 B) (0 : EuclideanSpace ℝ ι)),
         resetDifference (paddedBank m (min 1 B) ((Real.pi/2) • x))}
        (fun _ : Fin n => x) :=
  reset_repeated_lower m hB x hx hn

/-- The full class has an upper bound on every record and a lower bound on the
repeated unit record, under one width, one row bound and one probability budget. -/
example {ι : Type*} [Fintype ι] (m : ℕ) {B r R : ℝ} (hB : 0 ≤ B)
    (hr : Real.pi/2 ≤ r) (hR : 1 < R) {n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1)
    (x₀ : EuclideanSpace ℝ ι) (hunit : ‖x₀‖ = 1) :
    empiricalSignedComplexity (fixedResetClass (EuclideanSpace ℝ ι) (m+1) B r) x ≤
      ((Real.exp (R*r) + Real.exp (R*(r+r))) * min 1 B) *
        Real.sqrt ((1-R⁻¹^2)⁻¹) / Real.sqrt n ∧
    ((min 1 B/2) * Real.sqrt ((n : ℝ)/3)) / n ≤
      empiricalSignedComplexity (fixedResetClass (EuclideanSpace ℝ ι) (m+1) B r)
        (fun _ : Fin n => x₀) :=
  fixedResetClass_bounds m hB hr hR hn x hx x₀ hunit

#print axioms fixedResetClass_bounds
#print axioms copyAdjoint_one
#print axioms copyAdjoint_targetZ
#print axioms empiricalSignedComplexity_reset_le
#print axioms paddedBank_admissible
#print axioms reset_repeated_lower

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
