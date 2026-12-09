module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationQueryTree
public import QuantumMachineLearning.Papers.MassiveData26.SampleSpaceTransfer
import Mathlib.Tactic.FieldSimp

/-!

# The sample–space lower bound with explicit numerical hypotheses

A query tree compiled from the capped simulator returns the learner's
Boolean result whenever the simulator has one. Mapping the error
result to false is a bounded readout of the output law. The tree's
uniform depth meets the source query budget and supplies the final
answer simulation used by the sample-space transfer.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace BoundedOracleTree

variable {σ Z : Type} [Fintype σ] [DecidableEq σ] [Fintype Z]

/-- Correctness agrees with the indicator of the result of the
structurally evaluated tree. -/
theorem correctProb_asRandDecisionTree {d : ℕ} (p : FinDist (BoundedOracleTree σ Z d))
    (dummy : σ) (fallback : Z) (read : Z → Bool) (label : (σ → Bool) → Bool) (oracle : σ → Bool) :
    (asRandDecisionTree p dummy fallback read).correctProb label oracle =
      (observe p (eval oracle d)).expect (fun z => if read z = label oracle then 1 else 0) := by
  let P := observe p (eval oracle d)
  rw [RandDecisionTree.correctProb, acceptProb_asRandDecisionTree]
  cases label oracle
  · simp only [Bool.false_eq_true, ite_false]
    change 1 - P.expect (fun z => if read z then 1 else 0) =
      P.expect (fun z => if read z = false then 1 else 0)
    conv_lhs =>
      congr
      · rw [← P.sum_one]
      · skip
    simp only [FinDist.expect, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    cases read z <;> simp
  · simp only [ite_true]

end BoundedOracleTree

namespace NOPE

open BoundedOracleTree

variable {N T b M S : ℕ} {task : NOPE N T b}

/-- The worst-case query depth of the padded tree is at most the
explicit constant times the source sample-space expression. -/
theorem simulationQueryCap_sampleSpace_le (task : NOPE N T b) (η : ℝ) (hη : 0 < η) (hS : 1 ≤ S) :
    (simulationQueryCap η b (M / T) S : ℝ) ≤
      (34600 / η + 1) * ((M : ℝ) * S / ((T : ℝ) * b) + 1) := by
  let r := M / T
  let x := (M : ℝ) * S / ((T : ℝ) * b)
  have hT : (0 : ℝ) < T := by exact_mod_cast task.Tpos
  have hb : (0 : ℝ) < b := by exact_mod_cast task.bpos
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hr : (r : ℝ) ≤ (M : ℝ) / T := (le_div_iff₀ hT).mpr (by exact_mod_cast Nat.div_mul_le_self M T)
  have hs : (r : ℝ) * S ≤ (M : ℝ) * S / T := by
    calc
      _ ≤ ((M : ℝ) / T) * S := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg S)
      _ = _ := by ring
  have hrS : (r : ℝ) ≤ r * S := le_mul_of_one_le_right (Nat.cast_nonneg r) hS'
  have hshape : ((r : ℝ) * S + 4 * r + 3 * b) / b ≤ 5 * (x + 1) := by
    apply (div_le_iff₀ hb).mpr
    rw [show 5 * (x + 1) * b = 5 * ((M : ℝ) * S / T) + 5 * b by
      dsimp only [x]
      field_simp [hT.ne', hb.ne']]
    linarith only [hs, hrS, hb]
  let score := (6920 / η) * (((r : ℝ) * S + 4 * r + 3 * b) / b)
  have hscore : 0 ≤ score := by dsimp only [score]; positivity
  change (⌈score⌉₊ : ℝ) ≤ (34600 / η + 1) * (x + 1)
  calc
    _ ≤ score + 1 := (Nat.ceil_lt_add_one hscore).le
    _ ≤ (6920 / η) * (5 * (x + 1)) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hshape (by positivity)) le_rfl
    _ = (34600 / η) * (x + 1) + 1 := by ring
    _ ≤ _ := by
      rw [add_mul, one_mul]
      have hx : 0 ≤ x := by dsimp only [x]; positivity
      linarith

/-- On non-error genuine outputs, the Boolean completion of the
simulator's result agrees with the original learner success test. -/
private theorem genuineLearnerOutputLaw_expect_correct {r : ℕ}
    (learner : task.RandomizedMachine M S r) (o : task.Oracle) :
    (genuineLearnerOutputLaw learner o).expect
      (fun z => if z.getD false = task.property o.val then 1 else 0) =
      task.successProbability learner o := by
  rw [genuineLearnerOutputLaw, finiteMixtureLaw_expect]
  simp only [observe_expect, Option.getD_some]
  simp only [FinDist.expect, learnerSeedLaw, successProbability, RandomizedMachine.success, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro draw _
  apply Finset.sum_congr rfl
  intro seed _
  ring

/-- Input-independent construction of the E.24 decision tree for
any parameters satisfying its numerical comparison hypotheses. -/
private theorem hasFinalAnswerSimulation_of_parameters (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (params : task.FixedSimulationParameters)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) :
    task.HasFinalAnswerSimulation (34600 / η + 1) ((2 : ℝ) ^ (-η * b / 8)) := by
  intro M S r learner hS hM
  let depth := simulationQueryCap η b (M / T) S
  have hM' : M ≤ (2 * N * b) * T := by simpa only [Nat.mul_right_comm] using hM
  let p := compileLearnerTreeLaw params learner η hη.le
  let A := asRandDecisionTree p ⟨0, task.Npos⟩ none (fun y => y.getD false)
  refine ⟨depth, Fintype.card (BoundedOracleTree (Fin N) (Option Bool) depth), A,
    simulationQueryCap_sampleSpace_le task (M := M) η hη hS, ?_⟩
  intro o
  let K := observe p (eval o.val depth)
  let L := genuineLearnerOutputLaw learner o
  let f := fun z : Option Bool => if z.getD false = task.property o.val then (1 : ℝ) else 0
  have hf₀ (z : Option Bool) : 0 ≤ f z := by dsimp only [f]; split <;> norm_num
  have hf₁ (z : Option Bool) : f z ≤ 1 := by dsimp only [f]; split <;> norm_num
  have htv : tvDist K L ≤ (2 : ℝ) ^ (-η * b / 8) :=
    compileLearnerTreeLaw_tv_le params learner η hη hη₂ hκ hM' hlocal o
  have hsym : tvDist L K = tvDist K L := by simp only [tvDist, abs_sub_comm]
  have h₁ := (bounded_expect_gap_le_tv K L f hf₀ hf₁).trans htv
  have h₂ := (bounded_expect_gap_le_tv L K f hf₀ hf₁).trans (hsym.trans_le htv)
  change |(asRandDecisionTree p ⟨0, task.Npos⟩ none (fun y => y.getD false)).correctProb
    task.property o.val - task.successProbability learner o| ≤ _
  rw [correctProb_asRandDecisionTree, ← genuineLearnerOutputLaw_expect_correct learner o]
  change |K.expect f - L.expect f| ≤ _
  exact abs_le.mpr ⟨by linarith only [h₂], h₁⟩

/-- The E.24 decision tree at the source width for the inner-product gadget. -/
theorem source_hasFinalAnswerSimulation (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hN : 2 ≤ N) (henc : task.encoding = innerProductNoise)
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b) :
    task.HasFinalAnswerSimulation (34600 / η + 1) ((2 : ℝ) ^ (-η * b / 8)) := by
  obtain ⟨params, hκ, hlocal⟩ := exists_sourceInnerProductSimulationParameters
    η hη hη₁ hN henc hwidth hlogWidth
  exact hasFinalAnswerSimulation_of_parameters η hη (by linarith) params hκ hlocal

/-- The E.24 decision tree for an arbitrary encoding satisfying the
source discrepancy and width hypotheses. -/
theorem sourceLowDiscrepancy_hasFinalAnswerSimulation (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ≤ N) (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b) :
    task.HasFinalAnswerSimulation (34600 / η + 1) ((2 : ℝ) ^ (-η * b / 8)) := by
  obtain ⟨params, hκ, hlocal⟩ := exists_sourceLowDiscrepancySimulationParameters
    η hη hη₂ hN hg hwidth hlogWidth
  exact hasFinalAnswerSimulation_of_parameters η hη hη₂ params hκ hlocal

/-- E.2 specialized to the inner-product encoding and the source width
conditions, with the positive-space hypothesis and an explicit
query-hardness threshold. -/
theorem sourceInnerProduct_sampleSpace_lower {Q r : ℕ} (learner : task.RandomizedMachine M S r)
    (η δ : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hN : 2 ≤ N)
    (henc : task.encoding = innerProductNoise)
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b)
    (hS : 1 ≤ S) (hQN : Q ≤ N) (hQ : 2 * (34600 / η + 1) ≤ (Q : ℝ))
    (hhard : task.RandomizedQueryLowerBound Q δ)
    (hsolves : task.SolvesWithSuccess learner (1 - δ + (2 : ℝ) ^ (-η * b / 8))) :
    min 2 (1 / (2 * (34600 / η + 1))) * (Q : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) * S :=
  sample_space_lower_of_simulation task (by positivity) hQN hQ hhard
    (source_hasFinalAnswerSimulation η hη hη₁ hN henc hwidth hlogWidth) learner hS hsolves

/-- The positive-space sample–space bound for arbitrary low-discrepancy
encodings, with explicit numerical width and hardness thresholds. -/
theorem sourceLowDiscrepancy_sampleSpace_lower {Q r : ℕ} (learner : task.RandomizedMachine M S r)
    (η δ : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2) (hN : 2 ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b)
    (hS : 1 ≤ S) (hQN : Q ≤ N) (hQ : 2 * (34600 / η + 1) ≤ (Q : ℝ))
    (hhard : task.RandomizedQueryLowerBound Q δ)
    (hsolves : task.SolvesWithSuccess learner (1 - δ + (2 : ℝ) ^ (-η * b / 8))) :
    min 2 (1 / (2 * (34600 / η + 1))) * (Q : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) * S :=
  sample_space_lower_of_simulation task (by positivity) hQN hQ hhard
    (sourceLowDiscrepancy_hasFinalAnswerSimulation η hη hη₂ hN hg hwidth hlogWidth)
    learner hS hsolves

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
