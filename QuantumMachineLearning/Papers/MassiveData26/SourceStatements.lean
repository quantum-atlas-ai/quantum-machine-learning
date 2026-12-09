module

public import QuantumMachineLearning.Papers.MassiveData26.Model
public import QuantumMachineLearning.Papers.MassiveData26.ResourceArithmetic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!

# Source claims and proved resource arithmetic for arXiv:2604.07639v2

The declarations ending in `_statement` are source-level propositions recording
numerical claims from Theorems E.2, F.11, F.21 and Lemma E.39 of Zhao et al.
Their `Solves` arguments are interfaces to task semantics, not constructions of
the paper's learning algorithms.  They are not axioms and are not proved in
this module.  In particular, importing this file does not make any
quantum-advantage conclusion available as a theorem.  Lemma E.41 is proved
separately in `NoisyEncoding.lean`.

`ResourceArithmetic.lean` separately proves the elementary numerical comparison.
The asymptotic application statements below use abstract learning-performance
predicates and resource curves; they do not replace the NOPE model or claim a
hardware-level gate model.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Filter Asymptotics
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

noncomputable section
@[expose] public section

/-- **Theorem E.2**, source statement: under the stated encoding and query
hardness assumptions, every randomized branching program solving NOPE with the
specified advantage obeys `M*S = Ω(QC*T*b)`.  The natural-number thresholds
`N₀` and `Q₀` make the source's "sufficiently large" quantifiers explicit. The source uses binary logarithms. -/
def classicalSampleSpaceLowerBound_statement {N T b : ℕ} (task : NOPE N T b)
    (Q N₀ Q₀ : ℕ) (δ η : ℝ) : Prop :=
  N₀ ≤ N → Q₀ ≤ Q → 0 < T → 0 < η → η ≤ 2 →
    ((865 / η ^ 2) * Real.logb 2 (865 / η ^ 2) * Real.logb 2 (N : ℝ) ≤ b) →
    RectangleDiscrepancyAtMost task.encoding (2 ^ (-η * b)) →
    task.RandomizedQueryLowerBound Q δ →
    ∃ c : ℝ, 0 < c ∧ ∀ {M S r : ℕ} (learner : task.RandomizedMachine M S r),
      task.SolvesWithSuccess learner (1 - δ + 2 ^ (-η * b / 8)) →
        c * (Q : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) * (S : ℝ)

/-- **Lemma E.39**, source statement for the distributional Forrelation
separation.  `forr δ` is the Forrelation family and is instantiated at
`δ = 2^(-5K)`; the two distributions are supported on their respective promise
sets.  The `Solves` arguments retain the algorithms' correctness semantics.
Quantum and classical constants are independent, as in the source's asymptotic
notation, and `N₀` makes the large-`n` quantifier explicit. -/
def forrelationDistributionalQuerySeparation_statement (n K N₀ : ℕ) (η : ℝ)
    (p : Bool → FinDist (Fin (K * 2 ^ n) → Bool))
    (forr : ℝ → (Fin (K * 2 ^ n) → Bool) → Bool)
    (quantumSpace quantumGates quantumQueries quantumSuccess : ℝ)
    (classicalQueries classicalSuccess : ℝ) (quantumSolves classicalSolves : Prop) : Prop :=
  N₀ ≤ n → 2 ≤ K → 0 < η → η ≤ 1 / 3 →
    (∀ γ o, (p γ).prob o ≠ 0 → forr (2 ^ (-(5 : ℝ) * K)) o = γ) ∧
    quantumSolves ∧
    ∃ Cq Cc : ℝ, 0 < Cq ∧ 0 < Cc ∧
      quantumSpace ≤ Real.log (2 ^ n : ℝ) + Cq * K ∧
      quantumGates ≤ Cq * K * 2 ^ (10 * K) * Real.log (2 ^ n : ℝ) * Real.log (1 / η) ∧
      quantumQueries ≤ Cq * K * 2 ^ (10 * K) * Real.log (1 / η) ∧
      1 - η ≤ quantumSuccess ∧
      (classicalSolves → 2 / 3 ≤ classicalSuccess →
        Cc / (K : ℝ) ^ 29 *
          ((2 ^ n : ℝ) / Real.log (K * 2 ^ n : ℝ)) ^ (1 - 1 / (K : ℝ)) ≤
            classicalQueries)

/-- Polynomial-in-logarithm asymptotic bound on a resource curve. -/
def PolyLogBounded (resource dimension : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, resource =O[atTop] fun n => (Real.log (dimension n) + 2) ^ k

/-- Big-`O` with a suppressed fixed polylogarithmic factor in the supplied scale. -/
def SoftBigO (resource bound scale : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, resource =O[atTop]
    fun n => bound n * (Real.log (scale n) + 2) ^ k

/-- An error bounded eventually by a fixed inverse power of `log D + 2`. -/
def InversePolyLogError (error dimension : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ, ∀ n ≥ N,
    error n ≤ 1 / (Real.log (dimension n) + 2) ^ k

/-- **Theorem F.11**, source statement for binary classification.  `quantumSolves`
and `classicalSolves` carry the actual task accuracy semantics; the numerical
success curve is separately constrained to the source's `1/2 + N^{-ω(1)}`
ceiling for every sub-`D` classical space regime. -/
def binaryClassificationAdvantage_statement
    (R N D quantumSamples quantumSpace quantumTime classicalSpace classicalSuccess : ℕ → ℝ)
    (quantumSolves classicalSolves : ℕ → Prop) : Prop :=
  SoftBigO quantumSamples (fun n => R n * N n) (fun n => R n * N n * D n)
  ∧ PolyLogBounded quantumSpace D ∧ PolyLogBounded quantumTime D
  ∧ (∃ N₀ : ℕ, ∀ n ≥ N₀, quantumSolves n)
  ∧ ∀ ζ : ℝ, 0 < ζ →
      classicalSpace =o[atTop] (fun n => D n ^ (1 - ζ)) →
      ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ N n ∧
        (classicalSolves n → classicalSuccess n ≤ 1 / 2 + 1 / (N n) ^ k)

/-- **Theorem F.21**, source statement for dimension reduction with guiding
vector quality `χ`.  The same inverse-polylogarithmic accuracy requirement is
used on both sides; the classical success ceiling is the source's `0.67`. -/
def dimensionReductionAdvantage_statement (χ : ℝ)
    (R N D quantumSamples quantumSpace quantumTime quantumError : ℕ → ℝ)
    (classicalSpace classicalSuccess classicalError : ℕ → ℝ)
    (quantumSolves classicalSolves : ℕ → Prop) : Prop :=
  0 < χ → χ ≤ 1 →
    SoftBigO quantumSamples (fun n => R n * N n * D n ^ (1 - χ))
      (fun n => R n * N n * D n)
    ∧ PolyLogBounded quantumSpace D ∧ PolyLogBounded quantumTime D
    ∧ InversePolyLogError quantumError D
    ∧ (∃ N₀ : ℕ, ∀ n ≥ N₀, quantumSolves n)
    ∧ ∀ ζ : ℝ, 0 < ζ →
        classicalSpace =o[atTop] (fun n => D n ^ ((1 - ζ) * χ)) →
        InversePolyLogError classicalError D →
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          (classicalSolves n → classicalSuccess n ≤ 0.67)

end
end
end QuantumMachineLearning.Papers.MassiveData26
