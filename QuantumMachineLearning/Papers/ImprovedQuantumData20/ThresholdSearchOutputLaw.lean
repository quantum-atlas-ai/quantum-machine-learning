module

public import QuantumMachineLearning.Papers.ImprovedQuantumData20.ThresholdSearch
import Mathlib.Tactic.Ring

/-!
# Output law of a fresh-block search

The actual outcome weights of the search sum to one. Averaging over a
classical input record gives a finite law that can be repeated on fresh
records and fresh quantum registers.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.ImprovedQuantumData20.ThresholdSearchTree

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

noncomputable section
@[expose] public section

variable {I K : Type} [Fintype I] [DecidableEq I] {q d : ℕ}

private theorem eventWeight_univ (T : ThresholdSearchTree I K q d) (ρ : MState I) :
    T.eventWeight ρ (fun _ => True) = 1 := by
  induction T with
  | leaf k => simp [eventWeight]
  | step M yes no ihYes ihNo =>
    simp only [eventWeight, ihYes, ihNo, mul_one]
    ring

private theorem eventWeight_sum_singletons [Fintype K] [DecidableEq K]
    (T : ThresholdSearchTree I K q d) (ρ : MState I)
    (P : K → Prop) [DecidablePred P] :
    T.eventWeight ρ P = ∑ k ∈ Finset.univ.filter P, T.eventWeight ρ (fun j => j = k) := by
  induction T with
  | leaf k =>
    simp [eventWeight]
  | step M yes no ihYes ihNo =>
    simp only [eventWeight, Finset.sum_add_distrib, ← Finset.mul_sum, ← ihYes, ← ihNo]

/-- The distribution of the candidate output by a fixed search tree. -/
def outputLaw [Fintype K] [DecidableEq K] (T : ThresholdSearchTree I K q d)
    (ρ : MState I) : FinDist K where
  prob k := T.eventWeight ρ (fun j => j = k)
  nonneg k := (eventWeight_mem ρ (fun j => j = k) T).1
  sum_one := by
    simpa only [Finset.filter_true] using
      ((eventWeight_sum_singletons T ρ (fun _ => True)).symm.trans (eventWeight_univ T ρ))

/-- Summing the output law over an event reproduces its Born weight. -/
theorem outputLaw_event [Fintype K] [DecidableEq K] (T : ThresholdSearchTree I K q d)
    (ρ : MState I) (P : K → Prop) [DecidablePred P] :
    (∑ k ∈ Finset.univ.filter P, (T.outputLaw ρ).prob k) = T.eventWeight ρ P :=
  (eventWeight_sum_singletons T ρ P).symm

/-- Output distribution after sampling the public input record and measuring
fresh copies of the state associated with that record. -/
def averageOutputLaw {X : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (law : FinDist X) (T : X → ThresholdSearchTree I K q d) (ρ : X → MState I) : FinDist K where
  prob k := ∑ x, law.prob x * ((T x).outputLaw (ρ x)).prob k
  nonneg k := Finset.sum_nonneg fun x _ =>
    mul_nonneg (law.nonneg x) (((T x).outputLaw (ρ x)).nonneg k)
  sum_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, FinDist.sum_one, mul_one]

/-- The repeated learner can use the same output law for each independent
run, with its event probability calculated by averaging the Born weights. -/
theorem averageOutputLaw_event {X : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (law : FinDist X) (T : X → ThresholdSearchTree I K q d) (ρ : X → MState I)
    (P : K → Prop) [DecidablePred P] :
    (∑ k ∈ Finset.univ.filter P, (averageOutputLaw law T ρ).prob k) =
      ∑ x, law.prob x * (T x).eventWeight (ρ x) P := by
  change (∑ k ∈ Finset.univ.filter P, ∑ x, law.prob x * ((T x).outputLaw (ρ x)).prob k) = _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, outputLaw_event]

end
end
end QuantumMachineLearning.Papers.ImprovedQuantumData20.ThresholdSearchTree
