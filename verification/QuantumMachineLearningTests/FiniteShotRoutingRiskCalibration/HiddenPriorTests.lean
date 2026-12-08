module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuxiliaryTree
import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.HiddenTailLaws

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration
open AuditTree

/-- A real signed branch uses exactly the same product prior and a nonzero
comparison bias. Every threshold in the population class is quantified. -/
example {L d : ℕ} (i : Fin L) (j : Fin (d+1)) (h : 64 ≤ (L:ℝ)*marginThreshold d^2) :
    (scalePrior d).probEvent (fun w : Fin L → HiddenScale d =>
      ¬CriticalClass (Function.update (hiddenMean w) i (1/2-marginThreshold j))) ≤ 1/100 ∧
    (scalePrior d).probEvent (fun w : Fin L → HiddenScale d =>
      ¬CriticalClass (Function.update (hiddenMean w) i (1/2+marginThreshold d))) ≤ 1/100 := by
  constructor
  · apply forced_class_failure i j _ _ h
    rw [show 1/2-marginThreshold j-1/2 = -marginThreshold j by ring,abs_neg,abs_of_pos (marginThreshold_pos _)]
  · apply forced_class_failure i ⟨d,by omega⟩ _ _ h
    simp [abs_of_pos (marginThreshold_pos d)]

/-- The chosen seed law can assign zero mass to arbitrary plans. Distinct alternative
means are evaluated on the same replay, while the unit price charges only address i. -/
example {I S : Type} [Fintype S] (ρ : FinDist S) (t : S → AuditTree I) (i : I)
    (p : S → I → ℝ) (hp : ∀ s x, 0 < p s x ∧ p s x < 1) (b : ℝ) :
    charge (auxMean b) (fun z => if z=none then 1 else 0)
      (randomize ρ (fun s => replay i (p s) (hp s) (t s))) =
      ρ.expect (fun s => charge (Function.update (p s) i b) (fun z => if z=i then 1 else 0) (t s)) := by
  rw [← value_cost,randomize_value]
  simp_rw [replay_value]
  simp only [value_cost]

#print axioms all_forced_shells
#print axioms forced_class_failure
#print axioms forced_negativeRisk
#print axioms forced_positiveRisk
#print axioms replay_value
#print axioms randomize_value
