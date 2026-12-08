module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ReferenceSchedule
import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ReferenceCharge

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- The unrounded population error is controlled using exactly the rounded dyadic stages. -/
example {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (d : ℕ) :
    (1-1/8) * priceRisk w p a ≤ ∑ x, w x * flagProbability (referenceSchedule d) d (p x) (a x) :=
  concrete_priceRisk_lower w hw p a d

/-- Strictly consume the total cost on each real prefix of the very same candidate. -/
example (d : ℕ) (a : Bool) (p : FinDist Bool) :
    (∑ z : Fin ((referenceSchedule d).shots d) → Bool,
      p.probOf z * rowCharge (referenceSchedule d) a (streamFromRecord z) d) =
      (referenceSchedule d).shots 0 +
      ∑ j ∈ Finset.range d, extraShots (referenceSchedule d) j * flagProbability (referenceSchedule d) j p a :=
  rowCharge_expect (referenceSchedule d) a p d d le_rfl

/-- An externally supplied per-block ceiling applies to the sum of actual row costs. -/
example {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X) (cost : X → ℝ)
    (hn : ∀ x, 0 ≤ cost x) (m : ℕ) (q : ℝ) (hq : 0 < q) :
    ρ.probEvent (fun z : Fin m → X => q < ∑ i, cost (z i)) ≤ m * ρ.expect cost / q :=
  hardCap_clip_probability ρ cost hn m q hq

#print axioms reference_error_sum
#print axioms concrete_priceRisk_lower
#print axioms rowCharge_expect
#print axioms populationCharge_upper
#print axioms hardCap_clip_probability
