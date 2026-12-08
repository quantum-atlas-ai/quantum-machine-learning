module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.HiddenCritical

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearningTests.FiniteShotQuantumExpertRouting

open QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Stopping at the known floor retains higher precision in the error bound. -/
example {X : Type} [Fintype X] (Q : RoutingPopulation X) (A P J : ℕ) (hA : 0 < A)
    (C₀ C₁ s : ℝ) (hC₁ : 0 ≤ C₁) (hs : 0 < s) (hRatio : linearErrorRatio A s < 1)
    (htail : ∀ t > 0, marginMass Q.inputs.prob Q.margin t ≤ C₀ * t ^ (2 : ℝ))
    (hweighted : ∀ t > 0, marginMass Q.weightedMass Q.margin t ≤ C₁ * t ^ s)
    (hfloor : ∀ x, marginThreshold J ≤ Q.margin x) :
    let K := min P J
    Q.precisionBudget A P K hA ≤ RoutingPopulation.reachCoefficient C₀ 2 * (A : ℝ) * ((P : ℝ) + 1) * ((K : ℝ) + 1) ∧
    (∀ bits, (linearSchedule A P hA).usedShots K bits ≤ A * (4 ^ (K + 2) * (P - K + 1))) ∧
    Q.precisionRegret A P K hA ≤
      (C₁ * (2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2) / (1 - linearErrorRatio A s)) *
        marginThreshold P ^ s :=
  Q.hiddenCritical_rule A P J hA C₀ C₁ s hC₁ hs hRatio htail hweighted hfloor

#print axioms RoutingPopulation.hiddenCritical_rule

end QuantumMachineLearningTests.FiniteShotQuantumExpertRouting
