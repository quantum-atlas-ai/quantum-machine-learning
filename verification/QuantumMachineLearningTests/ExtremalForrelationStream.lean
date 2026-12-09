module

import QuantumMachineLearning.ExtremalForrelationStream.Calibration
import QuantumMachineLearning.ExtremalForrelationStream.Recovery
import QuantumMachineLearning.ExtremalForrelationStream.Upper
import QuantumMachineLearning.ExtremalForrelationStream.Witness

set_option autoImplicit false
set_option warningAsError true

open ExtremalForrelationStream
open scoped BigOperators

-- Check the frozen predicate aliases and independently spell out their expected types.
example : ExactTwoBitRecovery := exactTwoBitRecovery
example : OneBitRandomOrderConjecture := oneBitRandomOrder

example (m : ℕ) (trial : Trial m) :
    predictSign (modThreeMachine m) trial = trial.1.sign :=
  exactTwoBitRecovery_at m trial

example : ∃ start : ℕ, 0 < start ∧ ∀ m ≥ start, ∀ machine : Machine m 1,
    3 * wins machine < 2 * Fintype.card (Trial m) :=
  oneBitRandomOrder_lt_two_thirds

example {m : ℕ} (hm : 3 ≤ m) (machine : Machine m 1) :
    32 * wins machine ≤ 21 * Fintype.card (Trial m) :=
  oneBitRandomOrderBound hm machine

example {m : ℕ} (θ : Bool) (cal : Trial m) :
    3 * (Fintype.card (Trial m) : ℚ) ≤
      4 * ∑ test : Trial m,
        correctBit (predictSign (calibratedMachine cal (Bool.xor cal.1.sign θ)) test)
          (Bool.xor test.1.sign θ) :=
  calibrated_one_pass θ cal

example (s : Seed 2) (order : Fin 5 → Equiv.Perm (Key 2)) :
    fivePassPredict s order = fivePassDecision.eval (value s) :=
  fivePass_eval s order

example (order : Fin 5 → Equiv.Perm (Key 2)) :
    16 * (∑ s : Seed 2, if fivePassPredict s order = s.sign then (1 : ℚ) else 0) =
      11 * (Fintype.card (Seed 2) : ℚ) :=
  fivePass_m2 order

#print axioms ExtremalForrelationStream.exactTwoBitRecovery
#print axioms ExtremalForrelationStream.exactTwoBitRecovery_at
#print axioms ExtremalForrelationStream.oneBitRandomOrder
#print axioms ExtremalForrelationStream.oneBitRandomOrder_lt_two_thirds
#print axioms ExtremalForrelationStream.oneBitRandomOrderBound
#print axioms ExtremalForrelationStream.calibrated_one_pass
#print axioms ExtremalForrelationStream.fivePass_eval
#print axioms ExtremalForrelationStream.fivePass_m2
