module

public import QuantumMachineLearning.Papers.LearningExperiments21.Statements
public import QuantumMachineLearning.Papers.LearningExperiments21.ObservableBellBasis
public import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalSampleBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!

# The concrete observable-magnitude endpoints of Theorem 1

The quantum endpoint is the 5120-record two-copy Bell experiment.  The
conventional endpoint is an indexed family of adaptive finite-outcome POVM
policies and estimators.  Both correctness tasks bound the probability of an error of at least one
quarter by one fifth.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath (Reg)
open QuantumMachineLearning.Papers.InformationBounds21
open scoped ComplexOrder
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)

noncomputable section
@[expose] public section

/-- The quantum-enhanced sample count used by the concrete Bell experiment. -/
def observableAdvantageQuantumSamples : ℕ → ℝ :=
  fun _ => 5120

/-- The conventional sample count selected by the indexed budget function. -/
def observableAdvantageConventionalSamples (budget : ℕ → ℕ) : ℕ → ℝ :=
  fun n => budget n

/-- The physical law of one 5120-record two-copy Bell experiment. -/
def observableAdvantageQuantumLaw {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    FinDist (Fin n → Bool × Bool) :=
  bellWordLaw (reindexForBell ρ) (hρ.submatrix (bellRegisterToBool n))
    ((reindexForBell_trace ρ).trans htrace)

/-- Failure means absolute-magnitude error at least one quarter. -/
abbrev observableAdvantageQuantumFailure {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (a : Fin n → Fin 4) (record : Fin 5120 → (Fin n → Bool × Bool)) : Prop :=
  (1 : ℝ) / 4 ≤ abs (Real.sqrt (max 0 (empiricalScore (bellWordScore a) record)) -
    abs (Matrix.trace (Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord a * ρ)).re)

/-- The exact quantum correctness task for one state and observable. -/
def observableAdvantageQuantumTask {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (a : Fin n → Fin 4) : Prop :=
  (observableAdvantageQuantumLaw ρ hρ htrace).probEvent
    (observableAdvantageQuantumFailure ρ a) ≤ 1 / 5

/-- The quantum endpoint solves the exact task for every state and label. -/
def observableAdvantageQuantumSolves : ℕ → Prop :=
  fun n => ∀ ρ (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (a : Fin n → Fin 4),
    observableAdvantageQuantumTask ρ hρ htrace a

theorem observableAdvantageQuantumSolves_spec :
    ∀ n, observableAdvantageQuantumSolves n := by
  intro n ρ hρ htrace a
  exact bellObservableMagnitude_bool_quarter_tail ρ hρ htrace a

/-- A family of adaptive single-copy policies with a finite outcome space at each size. -/
structure ObservableAdvantageConventionalFamily (budget : ℕ → ℕ)
    (O : ℕ → Type*) [∀ n, Fintype (O n)] where
  policy : (n : ℕ) → ConventionalPauliPolicy n (budget n) (O n)
  estimator : (n : ℕ) → NonidentityPauli n → (Fin (budget n) → O n) → ℝ

/-- The physical adaptive single-copy Born law of a conventional policy. -/
def observableAdvantageConventionalLaw {n t : ℕ} {O : Type*} [Fintype O]
    (policy : ConventionalPauliPolicy n t O) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) : FinDist (Fin t → O) :=
  layerTreeLaw (policy.learningTree ρ hρ htrace)

/-- Failure means absolute-magnitude error at least one quarter. -/
@[nolint unusedArguments]
def observableAdvantageConventionalFailure {n t : ℕ} {O : Type*} [Fintype O]
    (estimate : NonidentityPauli n → (Fin t → O) → ℝ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (a : NonidentityPauli n)
    (record : Fin t → O) : Bool :=
  decide ((1 : ℝ) / 4 ≤ abs (estimate a record -
    abs (Matrix.trace (Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord a.val * ρ)).re))

/-- The exact conventional correctness task for one state and revealed label. -/
def observableAdvantageConventionalTask {n t : ℕ} {O : Type*} [Fintype O]
    (policy : ConventionalPauliPolicy n t O)
    (estimate : NonidentityPauli n → (Fin t → O) → ℝ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace = 1) (a : NonidentityPauli n) : Prop :=
  acceptanceProb (observableAdvantageConventionalLaw policy ρ hρ htrace)
    (observableAdvantageConventionalFailure estimate ρ a) ≤ 1 / 5

/-- The conventional endpoint solves the exact task for every state and label. -/
def ObservableAdvantageConventionalSolves (budget : ℕ → ℕ)
    {O : ℕ → Type*} [∀ n, Fintype (O n)]
    (family : ObservableAdvantageConventionalFamily budget O) : ℕ → Prop :=
  fun n => 0 < n ∧ ∀ ρ (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (a : NonidentityPauli n),
    observableAdvantageConventionalTask (family.policy n) (family.estimator n)
      ρ hρ htrace a

/-- The only arithmetic comparison used to select the explicit classical
growth constant. -/
theorem observable_advantage_growth_arithmetic {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) / 2) ≤
      (3 / 5 : ℝ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 := by
  have hroot : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : (1 : ℝ) ≤ (n : ℝ) / 2 := by linarith
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hsplit : ((2 : ℝ) ^ n) = ((2 : ℝ) ^ ((n : ℝ) / 2)) *
      ((2 : ℝ) ^ ((n : ℝ) / 2)) := by
    rw [show ((2 : ℝ) ^ n) = ((2 : ℝ) ^ ((n : ℝ))) from
        (Real.rpow_natCast ((2 : ℝ)) n).symm]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hsplit]
  field_simp
  nlinarith [hroot]

/-- The concrete quantum and conventional endpoints instantiate the stated
Theorem 1 comparison, with no weakening of its sample-count inequality. -/
theorem observableAdvantage_statement {budget : ℕ → ℕ}
    {O : ℕ → Type*} [∀ n, Fintype (O n)]
    (family : ObservableAdvantageConventionalFamily budget O) :
    predictingObservablesAdvantage_statement
      observableAdvantageQuantumSamples
      (observableAdvantageConventionalSamples budget)
      observableAdvantageQuantumSolves
      (ObservableAdvantageConventionalSolves budget family) := by
  refine ⟨⟨5120, 0, by norm_num, fun _ _ => le_rfl⟩, ?_, ?_⟩
  · refine ⟨1 / 2, 2, by norm_num, ?_⟩
    intro n hn hsolves
    obtain ⟨hnpos, herror⟩ := hsolves
    have hbound := conventional_pauli_estimation_bound hnpos
      (family.policy n) (family.estimator n) (1 / 5) herror
    have hgrowth := observable_advantage_growth_arithmetic hn
    rw [show ((1 / 2 : ℝ) * 1 * (n : ℝ)) = ((n : ℝ) / 2) by ring]
    refine hgrowth.trans ?_
    change _ ≤ (budget n : ℝ)
    convert hbound using 1
    ring
  · exact ⟨0, fun n _ => observableAdvantageQuantumSolves_spec n⟩

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
