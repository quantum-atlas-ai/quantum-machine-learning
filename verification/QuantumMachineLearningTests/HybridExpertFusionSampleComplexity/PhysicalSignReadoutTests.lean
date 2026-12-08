module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.PhysicalSignReadout

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The same normalized law and actual one-qubit readout realize all positive sample-size lower bounds. -/
example {J G : Type} [Fintype J] [Fintype G] (p : FinDist J) (incident : J → G → Prop)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : SupportedAllocation p incident,
      (∀ j, addressMass (allocatedInputLaw w d hd) Prod.fst j = p.prob j) ∧
      ∀ (n : ℕ), 0 < n → ∀ v : SupportedAllocation p incident,
        (1 : ℝ) / 20 ≤ (fairLabelLaw (allocatedInputLaw w d hd)).probEvent
          (fun s : Fin n → (J × (Σ g, Fin (d g))) × Bool =>
            ∃ h : (Σ g, Fin (d g)) → Bool,
              overlapAllocationValue (fun g => (d g : ℝ) / n) v / 8 ≤
                (fairLabelLaw (allocatedInputLaw w d hd)).expect
                  (fun z => signLoss (quantumSignPredict Prod.snd (fun _ => true) h z.1) z.2) -
                (∑ i, signLoss
                  (quantumSignPredict Prod.snd (fun _ => true) h (s i).1) (s i).2) / (n : ℝ)) :=
  exists_overlap_qubit_sharp_law p incident d hd hne

#print axioms signGate_unitary
#print axioms exists_overlap_qubit_sharp_law
