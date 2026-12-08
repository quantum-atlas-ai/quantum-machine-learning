module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AddressedRecord

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration
open AuditTree

/-- A finite uniform shell with unknown addresses must spend its multiple of the
single-address price on one common adaptive tree. -/
example (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (g δ : ℝ) (hg : 0 < g) (hquarter : g ≤ 1/4) (hp0 : ∀ i, p i = 1/2 + g)
    (t : AuditTree (Fin n))
    (he : ∀ i, FiniteInformationDivergence.errorSum (t.leafLaw p hp)
      (t.leafLaw (flipAt p i g) (flipAt_valid p hp i g hg hquarter))
      (fun z => !(t.lowReport z)) ≤ 2*δ) :
    (n : ℝ) * (-Real.log (4*δ) / (16*g^2)) ≤ charge p (fun _ => 1) t := by
  simpa using sameNull_charge_lower p (fun _ => g) hp Finset.univ
    (fun _ => hg) (fun _ => hquarter) (fun i _ => hp0 i) δ t (fun i _ => he i)

#print axioms divergence_eq_charge
#print axioms sameNull_charge_lower
