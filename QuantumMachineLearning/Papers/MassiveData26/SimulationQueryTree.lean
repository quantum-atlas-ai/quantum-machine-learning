module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationTreeCompiler

/-!

# The NOPE simulator as a randomized decision tree

The sampled deterministic trees are indexed by a finite seed type,
padded to a common query bound, and exposed through the same randomized
decision-tree model used by the source hardness results.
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

/-- Reindex the finite tree law as a randomized decision tree with the
published interface for querying and reading a Boolean output. -/
def asRandDecisionTree {d : ℕ} (p : FinDist (BoundedOracleTree σ Z d))
    (dummy : σ) (fallback : Z) (read : Z → Bool) :
    RandDecisionTree σ (Fintype.card (BoundedOracleTree σ Z d)) d where
  weight s := p.prob ((Fintype.equivFin (BoundedOracleTree σ Z d)).symm s)
  weight_nonneg _ := p.nonneg _
  weight_sum := by
    rw [Fintype.sum_equiv (Fintype.equivFin (BoundedOracleTree σ Z d)).symm _ p.prob (fun _ => rfl)]
    exact p.sum_one
  query s := queryAt dummy d ((Fintype.equivFin (BoundedOracleTree σ Z d)).symm s)
  output s w := read (outputAt fallback d ((Fintype.equivFin (BoundedOracleTree σ Z d)).symm s) w)

/-- Acceptance under the reindexed finite seed law is exactly the
probability that a sampled structural tree evaluates to an accepting
output. -/
theorem acceptProb_asRandDecisionTree {d : ℕ} (p : FinDist (BoundedOracleTree σ Z d))
    (dummy : σ) (fallback : Z) (read : Z → Bool) (oracle : σ → Bool) :
    (asRandDecisionTree p dummy fallback read).acceptProb oracle =
      (observe p (eval oracle d)).expect (fun z => if read z then 1 else 0) := by
  let e := (Fintype.equivFin (BoundedOracleTree σ Z d)).symm
  let A := asRandDecisionTree p dummy fallback read
  have hh (s : Fin (Fintype.card (BoundedOracleTree σ Z d))) (n : ℕ) :
      Qatlib.Papers.Forrelation14.MainResults.Model.transcript A s oracle n =
        answerHistory (queryAt dummy d (e s)) oracle n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Qatlib.Papers.Forrelation14.MainResults.Model.transcript, answerHistory, ih]
      rfl
  rw [RandDecisionTree.acceptProb, observe_expect]
  calc
    _ = ∑ s, p.prob (e s) * (if read (eval oracle d (e s)) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro s _
      change p.prob (e s) * (if read (outputAt fallback d (e s)
        (Qatlib.Papers.Forrelation14.MainResults.Model.transcript A s oracle d)) then 1 else 0) = _
      rw [hh, eval_eq_outputAt]
    _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)

end BoundedOracleTree

namespace NOPE

open BoundedOracleTree

variable {N T b M S : ℕ} {task : NOPE N T b}

/-- The source cap is monotone in the number of nonterminal segments. -/
theorem simulationQueryCap_mono_rounds {η : ℝ} (hη : 0 ≤ η) (b S : ℕ)
    {r s : ℕ} (hrs : r ≤ s) : simulationQueryCap η b r S ≤ simulationQueryCap η b s S := by
  unfold simulationQueryCap
  apply Nat.ceil_le_ceil
  have h : (r : ℝ) ≤ s := by exact_mod_cast hrs
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hη)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg S))
    (mul_le_mul_of_nonneg_left h (by norm_num))) le_rfl

/-- A fixed record is compiled at its own cap and padded to the cap
for all possible records of the same sample size. -/
def compileRecordTreeLaw (params : task.FixedSimulationParameters) (machine : task.Machine M S)
    (η : ℝ) (hη : 0 ≤ η) (record : task.SimulationRecord M) :
    FinDist (BoundedOracleTree (Fin N) (Option Bool) (simulationQueryCap η b (M / T) S)) :=
  let schedule := fixedSituationSchedule record.2.val
  let state := initialFixedSimulationState (params := params) schedule.first machine.initial
  let cutoff := simulationSuffixCutoff N b η
  let floor := ((2 : ℝ) ^ (schedule.segments.length * S + b))⁻¹
  let localCap := simulationQueryCap η b schedule.segments.length S
  let cap := simulationQueryCap η b (M / T) S
  let hcap : localCap ≤ cap := simulationQueryCap_mono_rounds hη b S
    (fixedSituationSchedule_nonterminal_le record.2)
  observe (compileFixedCappedTreeLaw machine record.1 cutoff floor schedule.last
    schedule.segments (some state) 1 localCap) (fun t =>
      cast (Nat.add_sub_of_le hcap) (pad ⟨0, task.Npos⟩ t (cap - localCap)))

/-- The uniform padding does not change the exact output law of the
capped simulator conditional on the record. -/
theorem observe_eval_compileRecordTreeLaw (params : task.FixedSimulationParameters)
    (machine : task.Machine M S) (η : ℝ) (hη : 0 ≤ η)
    (record : task.SimulationRecord M) (o : Fin N → Bool) :
    observe (compileRecordTreeLaw params machine η hη record) (eval o (simulationQueryCap η b (M / T) S)) =
      recordCappedOutputLaw params machine o η record := by
  rw [compileRecordTreeLaw, observe_comp_readout]
  simp only [Function.comp_def, eval_cast, eval_pad]
  rw [observe_eval_compileFixedCappedTreeLaw]
  rfl

/-- The randomized learner's seed has its actual finite probability law. -/
def learnerSeedLaw {r : ℕ} (learner : task.RandomizedMachine M S r) : FinDist (Fin r) where
  prob := learner.weight
  nonneg := learner.weight_nonneg
  sum_one := learner.weight_sum

/-- Independently sample the learner seed and the simulator's random
record, then compile the resulting finite-tree law. -/
def compileLearnerTreeLaw {r : ℕ} (params : task.FixedSimulationParameters)
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 ≤ η) :
    FinDist (BoundedOracleTree (Fin N) (Option Bool) (simulationQueryCap η b (M / T) S)) :=
  finiteMixtureLaw (learnerSeedLaw learner) (fun s => finiteMixtureLaw (uniformLaw (task.SimulationRecord M))
    (compileRecordTreeLaw params (learner.machine s) η hη))

/-- The compiler realizes the already-verified averaged capped law for
each choice of the learner's actual seed. -/
theorem observe_eval_compileLearnerTreeLaw {r : ℕ} (params : task.FixedSimulationParameters)
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 ≤ η) (o : Fin N → Bool) :
    observe (compileLearnerTreeLaw params learner η hη) (eval o (simulationQueryCap η b (M / T) S)) =
      finiteMixtureLaw (learnerSeedLaw learner) (fun s =>
        finiteMixtureLaw (uniformLaw (task.SimulationRecord M)) (recordCappedOutputLaw params (learner.machine s) o η)) := by
  rw [compileLearnerTreeLaw, observe_finiteMixtureLaw]
  congr 1
  funext s
  rw [observe_finiteMixtureLaw]
  congr 1
  funext record
  exact observe_eval_compileRecordTreeLaw params (learner.machine s) η hη record o

/-- The true output law includes the same randomized learner seed as
the compiler and the original NOPE data law. -/
def genuineLearnerOutputLaw {r : ℕ} (learner : task.RandomizedMachine M S r) (o : task.Oracle) :
    FinDist (Option Bool) :=
  finiteMixtureLaw (learnerSeedLaw learner) (fun s =>
    observe (task.dataLaw o M) (fun draw =>
      some (Machine.predict task (learner.machine s) (task.transcript draw))))

/-- The law of evaluating the compiled simulator has the verified TV
distance from the ordinary randomized learner's prediction. -/
theorem compileLearnerTreeLaw_tv_le {r : ℕ} (params : task.FixedSimulationParameters)
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1) (hM : M ≤ (2 * N * b) * T)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) (o : task.Oracle) :
    tvDist (observe (compileLearnerTreeLaw params learner η hη.le)
      (eval o.val (simulationQueryCap η b (M / T) S))) (genuineLearnerOutputLaw learner o) ≤
      (2 : ℝ) ^ (-η * b / 8) := by
  rw [observe_eval_compileLearnerTreeLaw, genuineLearnerOutputLaw]
  exact finiteMixtureLaw_tv_le _ _ _ _ (fun s =>
    cappedOutputLaw_average_tv_le (learner.machine s) o η hη hη₂ hκ hM hlocal)

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
