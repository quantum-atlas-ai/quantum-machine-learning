module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.ContinuousOverlapLower

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearningTests.HybridExpertFusionSampleComplexity

open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The single-law lower certificate uses cube-valued parameters and exact rotation readouts. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) {b : ℕ} (hb : 0 < b)
    (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : SupportedAllocation p incident,
      (∀ j, addressMass (allocatedInputLaw w (fun g => d g * b) (fun g => Nat.mul_pos (hd g) hb))
        Prod.fst j = p.prob j) ∧
      ∀ (n : ℕ), 0 < n → ∀ v : SupportedAllocation p incident,
        let q := fairLabelLaw (allocatedInputLaw w (fun g => d g * b) (fun g => Nat.mul_pos (hd g) hb))
        (1 : ℝ) / 20 ≤ q.probEvent
          (fun s : Fin n → (J × ((g : G) × Fin (d g * b))) × Bool =>
            ∃ θ : ContinuousBlockParameter d,
              (1 / 2 : ℝ) * (overlapAllocationValue (fun g => ((d g * b : ℕ) : ℝ) / n) v / 8) ≤
                q.expect (fun z => signLoss ((1 / 2 : ℝ) * continuousBlockScore d b θ z.1.2) z.2) -
                (∑ i, signLoss ((1 / 2 : ℝ) * continuousBlockScore d b θ (s i).1.2) (s i).2) / (n : ℝ)) :=
  exists_continuous_overlap_sharp_law p incident d hd hb hne (a := 1 / 2) (by norm_num)

#print axioms continuousBlockLoss_abs_sub_le
#print axioms continuousBlockLoss_mem_unitInterval
#print axioms exists_continuous_overlap_sharp_law

end QuantumMachineLearningTests.HybridExpertFusionSampleComplexity
