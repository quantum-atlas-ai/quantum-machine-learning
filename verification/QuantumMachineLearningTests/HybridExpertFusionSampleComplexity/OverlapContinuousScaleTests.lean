module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapContinuousScale

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearningTests.HybridExpertFusionSampleComplexity

open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The finite sequence of scale-dependent allocations can vary at every level. -/
example {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop}
    (levels : ℕ) (threshold : G → ℝ) (w : SupportedAllocation p incident)
    (hw : ∀ u : SupportedAllocation p incident,
      overlapAllocationValue threshold u ≤ overlapAllocationValue threshold w)
    (u : ℕ → SupportedAllocation p incident) :
    (∑ k ∈ Finset.range levels,
      overlapAllocationValue (fun g => (2 * ((k : ℝ) + 2)) * threshold g) (u k) /
        (2 : ℝ) ^ (k + 1)) ≤ 3 * overlapAllocationValue threshold w :=
  dyadicOverlapCapacity_le levels threshold w hw u

#print axioms columnProfile_scale_le
#print axioms dyadicOverlapCapacity_le

end QuantumMachineLearningTests.HybridExpertFusionSampleComplexity
