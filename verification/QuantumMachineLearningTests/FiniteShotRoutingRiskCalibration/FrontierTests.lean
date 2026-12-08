module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PrecisionFrontier
import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.LowerPopulation

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- The precision comparison works at the protocol's actual hard-budget-selected depth. -/
example (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type} [MeasurableSpace X] (P : AuditPopulation X)
      (Q m r : ℕ) (ε : ℝ), 100000 ≤ Q → 0 < ε → 1 ≤ (m:ℝ)*ε → (m:ℝ)*ε ≤ 2 →
      P.risk ≤ ε → P.Tail C s → K*precisionProfile (budgetDepth Q) s ≤ ε →
      let sch := referenceSchedule (budgetDepth Q)
      let row := P.records (sch.shots (budgetDepth Q))
      let report := auditReport (realizedCharge id sch (budgetDepth Q)) (realizedFlag id sch (budgetDepth Q))
        m Q (Real.log 64)
      (iidBlockLaw row m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow Bool (sch.shots (budgetDepth Q)) =>
        sortedBlockMedian r (report ∘ z) < P.risk ∨ 32*ε < sortedBlockMedian r (report ∘ z)) ≤
        Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  obtain ⟨K,hK,h⟩ := exists_precision_frontier C s hC hs
  refine ⟨K,hK,?_⟩
  intro X _ P Q m r ε hQ hε hm hm' hr ht hprec
  have hb : 100000*(4:ℝ)^(budgetDepth Q) ≤ Q := by exact_mod_cast (budgetDepth_bounds Q hQ).1
  exact h P (budgetDepth Q) m r ε Q hε (Nat.cast_pos.mpr (by omega)) hm hm' hb hr ht hprec

/-- The lower family, including its residual anchor, stays in one tail class at all depths. -/
example (s : ℝ) (hs : 0 < s) (d : ℕ) (u : ℝ) (hu : 0 < u) :
    (if (1/2:ℝ) ≤ u then 1-∑ j ∈ Finset.range (d+1), shellMass s j else 0) +
      (∑ j ∈ Finset.range (d+1), if marginThreshold j ≤ u then shellMass s j else 0) ≤ (2:ℝ)^s*u^s :=
  anchored_sublevel s hs d u hu

#print axioms exists_precision_frontier
#print axioms budgetDepth_bounds
#print axioms tree_lower_phase
#print axioms shellPrice_critical
#print axioms one_address_mass
#print axioms missed_mass_count
