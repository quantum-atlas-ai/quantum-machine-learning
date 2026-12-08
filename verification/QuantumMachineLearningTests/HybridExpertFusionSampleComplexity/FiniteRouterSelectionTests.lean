module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FiniteRouterSelection

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting

/-- Unrestricted training functions may pick the router and expert tuple from the same observations. -/
example {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    {H : J → Type} [∀ j, Fintype (H j)] [∀ j, Nonempty (H j)] {n k : ℕ} (hn : 0 < n)
    (p : FinDist X) (route : Fin k → X → J) (loss : (j : J) → H j → X → ℝ)
    (hbounded : ∀ j a x, 0 ≤ loss j a x ∧ loss j a x ≤ 1)
    (select : (Fin n → X) → Fin k) (fit : (Fin n → X) → (∀ j, H j)) (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X =>
      (∑ j, saturatedCapacity n (regionMass p (route (select s)) j) (Fintype.card (H j))) + u <
        riskGap p (routedLoss (route (select s)) loss (fit s)) s) ≤
      (k : ℝ) * Real.exp (-2 * (n : ℝ) * u ^ 2) :=
  selected_finite_router_saturated_upper hn p route loss hbounded select fit u hu

#print axioms finite_router_family_saturated_upper
#print axioms selected_finite_router_saturated_upper
