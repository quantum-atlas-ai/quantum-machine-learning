module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.ExponentialTesting

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

/-- The bound charges the lengths of actual stopping records of the seeded policy. -/
example {S : Type} [Fintype S] (law : FinDist S) (policy : S → BernoulliPolicy) {t : ℝ}
    (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4) :
    Real.exp (-(16 * t ^ 2 * law.expect (fun s => expectedCost (1 / 2 + t) (policy s)))) / 2 ≤
      law.expect (fun s => hardErrorSum (policy s) t) :=
  randomizedHardErrorSum_exp_lower law policy ht hquarter

#print axioms finite_testing_exp_lower
#print axioms hardErrorSum_exp_lower
#print axioms randomizedHardErrorSum_exp_lower
