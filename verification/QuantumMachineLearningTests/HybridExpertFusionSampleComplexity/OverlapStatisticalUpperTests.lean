module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapStatisticalUpper

/-! # Strict consumer for the statistical upper bound of an optimized overlap profile -/

open scoped Classical BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open IndependentCount

namespace QuantumMachineLearningTests.HybridExpertFusionSampleComplexity

example {X J G : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype G]
    {n : ℕ} (hn : 0 < n) (p : FinDist X) (route : X → J)
    (active : J → Finset G) (hne : ∀ j, (active j).Nonempty)
    (K : G → Type) [∀ g, Fintype (K g)] [∀ g, Nonempty (K g)]
    (loss : (j : J) → ((g : active j) → K g.val) → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (q A : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (hA : 0 ≤ A)
    (hcard : ∀ g, Real.log (Fintype.card (K g) : ℝ) ≤ A * d g)
    (u : ℝ) (hu : 0 < u) :
    ∃ w : SupportedAllocation (routedRegionLaw p route) (fun j g => g ∈ active j),
      (∀ v : SupportedAllocation (routedRegionLaw p route) (fun j g => g ∈ active j),
        overlapAllocationValue (fun g => d g / (n : ℝ)) v ≤
          overlapAllocationValue (fun g => d g / (n : ℝ)) w) ∧
      p.probEvent (fun s : Fin n → X => ∃ θ : (g : G) → K g,
        max 1 (2 * Real.sqrt A / (q ^ 2 * (1 - q))) *
            overlapAllocationValue (fun g => d g / (n : ℝ)) w + u <
          p.expect (fun x => loss (route x) (fun g => θ g.val) x) -
            (∑ i, loss (route (s i)) (fun g => θ g.val) (s i)) / (n : ℝ)) ≤
        Real.exp (-2 * (n : ℝ) * u ^ 2) :=
  overlap_incidence_saturated_upper hn p route active hne K loss hloss d hd q A hq₀ hq₁ hA
    hcard u hu

#print axioms columnProfile_sum_eq_parts
#print axioms overlap_incidence_saturated_upper

end QuantumMachineLearningTests.HybridExpertFusionSampleComplexity
