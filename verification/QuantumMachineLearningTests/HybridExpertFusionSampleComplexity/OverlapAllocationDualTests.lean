module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapAllocationDual

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- Regional prices dominating all incident slopes supply an upper certificate
for the saturated column profile of an arbitrary supported allocation. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (w : SupportedAllocation p incident) (t c : G → ℝ) (r : J → ℝ)
    (ht : ∀ g, 0 ≤ t g) (hc : ∀ g, 0 < c g ∧ c g ≤ 1)
    (hm : ∀ j g, incident j g → c g ≤ r j) :
    (∑ g, min (∑ j, w.weight j g) (Real.sqrt ((∑ j, w.weight j g) * t g))) ≤
      (∑ j, p.prob j * r j) + ∑ g, t g * (if c g < 1 / 2 then 1 / (4 * c g) else 1 - c g) :=
  overlapAllocationValue_le_dual t c r ht hc hm w

#print axioms columnProfile_le_affine
#print axioms overlapAllocationValue_le_dual
#print axioms overlapAllocation_optimal_of_prices

/-- A single certified allocation maximizes the full saturation profile for every positive sample size. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (w : SupportedAllocation p incident) (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (hne : ∀ j, ∃ g, incident j g)
    (hload : ∀ j g, 0 < w.weight j g → ∀ h, incident j h →
      (∑ i, w.weight i g) / d g ≤ (∑ i, w.weight i h) / d h) :
    ∀ (N : ℝ), 0 < N → ∀ v : SupportedAllocation p incident,
      (∑ g, min (∑ j, v.weight j g) (Real.sqrt ((∑ j, v.weight j g) * (d g / N)))) ≤
        ∑ g, min (∑ j, w.weight j g) (Real.sqrt ((∑ j, w.weight j g) * (d g / N))) :=
  overlapAllocation_optimal_at_all_sizes d hd hne w hload

#print axioms overlapAllocation_optimal_at_all_sizes
