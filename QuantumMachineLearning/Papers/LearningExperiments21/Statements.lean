module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!

# Source statements for arXiv:2112.00778v1

This statement bank records Theorems 1--3 of Huang et al., *Quantum advantage
in learning from experiments*.  The conventional scenario measures each copy
separately, while the quantum-enhanced scenario can store and jointly process
copies.  The `solves` predicates retain the task-specific error and success
requirements.  No source theorem is asserted as an axiom or as a proved Lean
theorem in this module.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

noncomputable section
@[expose] public section

/-- A constant eventual upper bound on the number of quantum-enhanced experiments. -/
def ConstantQuantumExperiments (samples : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n ≥ N₀, samples n ≤ C

/-- A polynomial eventual upper bound on the number of quantum-enhanced experiments. -/
def PolynomialQuantumExperiments (samples : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (k N₀ : ℕ), 0 < C ∧ ∀ n ≥ N₀,
    samples n ≤ C * ((n + 1 : ℕ) : ℝ) ^ k

/-- An exponential lower bound for every conventional learner satisfying the
specified task predicate.  `scale = 1` gives `2^Ω(n)` and `scale = 1/2` gives
`2^Ω(n/2)` after the hidden positive constant is renamed. -/
def ExponentialConventionalLowerBound (scale : ℝ)
    (samples : ℕ → ℝ) (solves : ℕ → Prop) : Prop :=
  ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n ≥ N₀,
    solves n → 2 ^ (c * scale * n) ≤ samples n

/-- **Theorem 1**, predicting the absolute value of one selected observable:
constantly many quantum-enhanced experiments versus `2^Ω(n)` conventional
experiments, with unlimited classical postprocessing allowed in the latter. -/
def predictingObservablesAdvantage_statement
    (quantumSamples conventionalSamples : ℕ → ℝ)
    (quantumSolves conventionalSolves : ℕ → Prop) : Prop :=
  ConstantQuantumExperiments quantumSamples
    ∧ ExponentialConventionalLowerBound 1 conventionalSamples conventionalSolves
    ∧ (∃ N₀ : ℕ, ∀ n ≥ N₀, quantumSolves n)

/-- **Theorem 2**, learning a fixed property of the principal component:
constantly many quantum-enhanced experiments versus `2^Ω(n/2)` conventional
experiments.  This is an experiment-count bound, not a claim about algorithms
with entrywise access to an exponentially precise classical matrix. -/
def quantumPCAAdvantage_statement
    (quantumSamples conventionalSamples : ℕ → ℝ)
    (quantumSolves conventionalSolves : ℕ → Prop) : Prop :=
  ConstantQuantumExperiments quantumSamples
    ∧ ExponentialConventionalLowerBound (1 / 2) conventionalSamples conventionalSolves
    ∧ (∃ N₀ : ℕ, ∀ n ≥ N₀, quantumSolves n)

/-- **Theorem 3**, average-case approximate learning of a polynomial-time
physical process: polynomially many quantum-enhanced experiments versus
`2^Ω(n)` conventional experiments. -/
def quantumProcessLearningAdvantage_statement
    (quantumSamples conventionalSamples : ℕ → ℝ)
    (quantumSolves conventionalSolves : ℕ → Prop) : Prop :=
  PolynomialQuantumExperiments quantumSamples
    ∧ ExponentialConventionalLowerBound 1 conventionalSamples conventionalSolves
    ∧ (∃ N₀ : ℕ, ∀ n ≥ N₀, quantumSolves n)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
