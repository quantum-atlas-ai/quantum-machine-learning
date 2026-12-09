module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!

# Source statements for arXiv:2101.02464v2

This statement bank records the three theoretical claims used from Huang et al.,
*Information-theoretic bounds on quantum advantage in machine learning*.
No declaration here is an axiom or a proved source theorem.  Task-level accuracy
and success predicates are explicit parameters so that the numerical resource
claims cannot be detached from their learning semantics.

Theorem 1 is a limitation on average-case advantage.  Theorems 2 and 3 concern
worst-case prediction with coherent quantum memory; mixing these settings would
change the source claims.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

noncomputable section
@[expose] public section

/-- **Theorem 2**, quantum sample upper bound: for any `M` Pauli observables,
`O(log(M/δ)/ε⁴)` copies suffice.  The arguments of `samples` are `n`, `M`, `δ`,
and `ε`; accuracy and confidence are supplied separately by the task predicate. -/
def quantumPauliSampleUpperBound_statement
    (samples : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) (δ ε : ℝ),
    0 < δ → δ < 1 → 0 < ε → ε ≤ 1 →
      samples n M δ ε ≤ C * Real.log (M / δ) / ε ^ 4

/-- **Theorem 3**, classical exponential lower bound under constant worst-case
error and constant success probability, including adaptive single-copy POVMs.
The `solves` predicate must retain those accuracy and adaptivity conventions. -/
def classicalPauliExponentialLowerBound_statement
    (samples : ℕ → ℝ) (solves : ℕ → Prop) : Prop :=
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀,
    solves n → 2 ^ (c * n) ≤ samples n

/-- The worst-input Pauli prediction separation obtained by combining Theorems
2 and 3.  It is a source proposition, not a Lean-proved separation theorem. -/
def worstCasePauliAdvantage_statement
    (quantumSamples : ℕ → ℕ → ℝ → ℝ → ℝ)
    (classicalSamples : ℕ → ℝ) (quantumSolves classicalSolves : ℕ → Prop) : Prop :=
  quantumPauliSampleUpperBound_statement quantumSamples
    ∧ (∃ N₀ : ℕ, ∀ n ≥ N₀, quantumSolves n)
    ∧ classicalPauliExponentialLowerBound_statement classicalSamples classicalSolves

/-- **Theorem 1**, uniform average-case classical simulation statement.  If a
quantum learner has squared `D`-average error at most `ε`, a restricted classical
learner uses `O(m*NQ/ε)` experiments, has `O(ε)` error, and satisfies the same
high-probability task predicate.  This is the source's no-large-average-advantage
boundary, not a worst-case statement. -/
def averageCaseClassicalSimulation_statement
    (quantumAccess classicalAccess quantumError classicalError : ℕ → ℝ)
    (m : ℕ) (ε : ℕ → ℝ) (classicalGuarantee : ℕ → Prop) : Prop :=
  ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n ≥ N₀,
    0 < ε n → quantumError n ≤ ε n →
      classicalAccess n ≤ C * m * quantumAccess n / ε n
      ∧ classicalError n ≤ C * ε n
      ∧ classicalGuarantee n

end
end
end QuantumMachineLearning.Papers.InformationBounds21
