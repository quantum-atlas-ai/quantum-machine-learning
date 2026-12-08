module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ReferencePhases

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The depth envelope is consumed for the actual integer reference counts. -/
example (d : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range (d+1), (referenceCount d j : ℝ) * marginThreshold j ^ s) ≤
      8 * (1/4:ℝ)^s * phaseEnvelope d s := by
  rw [countMoment_eq]
  exact mul_le_mul_of_nonneg_left (intensitySum_le_envelope d s) (by positivity)

/-- The critical exponent has an explicitly evaluated depth cost. -/
example {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (d : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    blockLedger w p a (referenceSchedule d) d C 2 ≤
      (∑ x, w x) * (referenceCount d 0 : ℝ) + (referenceCount d d : ℝ) * priceRisk w p a +
      (C * (2:ℝ)^(2:ℝ) * (1+Real.Gamma (1+2/2))) * (2:ℝ)^(2:ℝ) *
        (8 * (1/4:ℝ)^(2:ℝ) * (((d+1:ℕ):ℝ) * (Real.log (16*(2+(d:ℝ))^2)+1))) := by
  simpa only [phaseEnvelope, lt_irrefl, ite_false] using concreteLedger_phases w hw p a d C 2 hC (by norm_num)

#print axioms scheduled_residual_le
#print axioms countMoment_eq
#print axioms concreteLedger_phases
