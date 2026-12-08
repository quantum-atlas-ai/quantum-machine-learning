module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapAllocationLower

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The original router marginal and the incident-block support both hold for the sampled inputs. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (w : SupportedAllocation p incident) (d : G → ℕ) (hd : ∀ g, 0 < d g) :
    (∀ j, addressMass (allocatedInputLaw w d hd) Prod.fst j = p.prob j) ∧
    (∀ z, 0 < (allocatedInputLaw w d hd).prob z → incident z.1 z.2.1) :=
  ⟨allocatedInputLaw_regionMass w d hd, allocatedInputLaw_support w d hd⟩

/-- The shared sign table attains the lower bound with column sums of one feasible allocation. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (w : SupportedAllocation p incident) (d : G → ℕ) (hd : ∀ g, 0 < d g)
    {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 20 ≤ (fairLabelLaw (allocatedInputLaw w d hd)).probEvent
      (fun s : Fin n → (J × (Σ g, Fin (d g))) × Bool =>
        (∑ g, min (∑ j, w.weight j g)
            (Real.sqrt ((∑ j, w.weight j g) * (d g : ℝ) / (n : ℝ)))) / 8 ≤
          sampleGap Prod.snd (fun _ => true) s) :=
  allocation_attainable_gap_lower w d hd hn

#print axioms allocatedInputLaw_regionMass
#print axioms allocatedInputLaw_support
#print axioms allocation_attainable_gap_lower
