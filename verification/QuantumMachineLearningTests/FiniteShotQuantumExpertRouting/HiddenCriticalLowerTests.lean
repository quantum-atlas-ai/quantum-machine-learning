module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.HiddenCriticalLower

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearningTests.FiniteShotQuantumExpertRouting

open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

/-- The lower witness may be specialized to any chosen finite prefix of the hard population. -/
example {S : Type} [Fintype S] {r : ℕ} (hr : 0 < r)
    (law : FinDist S) (policy : Fin r → S → BernoulliPolicy) (g : Fin r → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4)
    {W eps B β : ℝ} (hW : 0 < W) (heps : 0 < eps)
    (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (herror : ∀ j : Fin r, W * Real.exp (-β * (j.val : ℝ)) *
      law.expect (fun s => hardErrorSum (policy j s) (g j)) ≤ 2 * eps) :
    W / 4 * Real.exp (-(64 * B / (3 * (r : ℝ)) + β * ((r : ℝ) - 1) / 2)) ≤ eps :=
  criticalPrefixRegret_lower hr law policy g hg hgq hW heps hbudget herror

#print axioms criticalPrefixRegret_lower
#print axioms criticalSingleScaleCap_lower

end QuantumMachineLearningTests.FiniteShotQuantumExpertRouting
