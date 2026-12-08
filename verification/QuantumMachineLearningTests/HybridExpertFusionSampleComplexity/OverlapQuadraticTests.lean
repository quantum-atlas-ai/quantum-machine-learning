module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapQuadratic

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The quadratic minimizer works for each positive sample size with the original constraints. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (d : G → ℝ) (hd : ∀ g, 0 < d g) (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : SupportedAllocation p incident,
      (∀ v : SupportedAllocation p incident,
        (∑ g, (∑ j, w.weight j g) ^ 2 / d g) ≤ ∑ g, (∑ j, v.weight j g) ^ 2 / d g) ∧
      ∀ (N : ℝ), 0 < N → ∀ v : SupportedAllocation p incident,
        overlapAllocationValue (fun g => d g / N) v ≤
          overlapAllocationValue (fun g => d g / N) w :=
  exists_overlapQuadratic_optimal_at_all_sizes d hd hne

/-- The lower-bound distribution keeps the router marginal and is fixed as the sample size varies. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : SupportedAllocation p incident,
      (∀ j, addressMass (allocatedInputLaw w d hd) Prod.fst j = p.prob j) ∧
      ∀ (n : ℕ), 0 < n → ∀ v : SupportedAllocation p incident,
        (1 : ℝ) / 20 ≤ (fairLabelLaw (allocatedInputLaw w d hd)).probEvent
          (fun s : Fin n → (J × (Σ g, Fin (d g))) × Bool =>
            overlapAllocationValue (fun g => (d g : ℝ) / n) v / 8 ≤
              sampleGap Prod.snd (fun _ => true) s) :=
  exists_overlapQuadratic_sharp_law d hd hne

#print axioms leastLoad_of_min_overlapQuadraticEnergy
#print axioms exists_overlapQuadratic_optimal_at_all_sizes
#print axioms exists_overlapQuadratic_sharp_law
