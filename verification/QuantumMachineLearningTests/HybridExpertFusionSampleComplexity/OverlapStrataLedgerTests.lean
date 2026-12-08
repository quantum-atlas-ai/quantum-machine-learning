module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapStrataLedger

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting

/-- Coarsening the actual input router gives the column mass of each optimizer bucket. -/
example {X J G : Type} [Fintype X] [Fintype J] [Fintype G] [DecidableEq J]
    (p : FinDist X) (route : X → J) (incident : J → G → Prop)
    (w : SupportedAllocation (routedRegionLaw p route) incident) (d : G → ℝ)
    (hd : ∀ g, 0 < d g) (hne : ∀ j, ∃ g, incident j g)
    (hop : ∀ v : SupportedAllocation (routedRegionLaw p route) incident,
      overlapQuadraticEnergy d w ≤ overlapQuadraticEnergy d v)
    (N q : ℝ) (hN : 0 < N) (hq : 0 < q) (hq' : q < 1) :
    ∃ (L : ℕ) (row : J → Option (Fin L)) (column : G → Option (Fin L)),
      (∀ i, regionMass p (row ∘ route) i =
        ∑ g, if column g = i then (allocatedBlockLaw w).prob g else 0) ∧
      (∀ j g i, row j = some i → incident j g → ∃ k, column g = some k ∧ i ≤ k) := by
  obtain ⟨L, row, column, hsame, _, _, hscope⟩ :=
    exists_balanced_stratification w d hd hne hop N hN hq hq'
  exact ⟨L, row, column, fun i => (regionMass_composed p route row i).trans
    (allocation_layer_mass_eq w row column hsame i), hscope⟩

#print axioms allocation_layer_mass_eq
#print axioms regionMass_composed
#print axioms exists_balanced_stratification
