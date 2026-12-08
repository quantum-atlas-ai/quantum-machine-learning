module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.CriticalSpending

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- The same all-positive geometrically spaced populations contribute their real stopped
costs, with no assumption giving the procedure advance knowledge of each query's gap. -/
example (sch : ScheduledShots) (d : ℕ) (p : ℕ → FinDist Bool)
    (hp : ∀ j ≤ d, orientedMargin true ((p j).prob true) = marginThreshold j/32)
    (a : ℕ → ℝ) (ha : ∀ j ≤ d, Real.exp (-2*(sch.shots j:ℝ)*marginThreshold j^2) ≤ a j)
    (hsp : (∑ j ∈ Finset.range (d+1), a j) ≤ 1/4) :
    (3/(16*32^2):ℝ) * ((d+1:ℕ):ℝ) * Real.log (4*((d+1:ℕ):ℝ)) ≤
      ∑ j ∈ Finset.range (d+1), ((3/4:ℝ)*(marginThreshold j/32)^2) *
        ∑ z : Fin (sch.shots d) → Bool, (p j).probOf z * rowCharge sch true (streamFromRecord z) d :=
  critical_actual_shells_lower sch d p hp a ha hsp

#print axioms earlyAgreement_le
#print axioms critical_shell_charge
#print axioms critical_sum_exposure
#print axioms critical_actual_shells_lower
