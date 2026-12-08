import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MeasurePopulation

open MeasureTheory
open QuantumMachineLearning.SoftExpertFusionSharedCapacity
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- A genuine input distribution controls fitting over a whole finite paired class. -/
example {X S : Type} [MeasurableSpace X] [Fintype S] [Nonempty S] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (w : X → ℝ) (a b : S → X → ℝ)
    (hf : ∀ s, Measurable (fused w a b s)) (hb : ∀ s x, |fused w a b s x| ≤ 1)
    (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ s, Measurable (fun x => loss x (fused w a b s x)))
    (hl : ∀ s x, loss x (fused w a b s x) ∈ Set.Icc 0 1)
    (hc : ∀ x u v, |loss x u-loss x v| ≤ L*|u-v|) (t : ℝ) (ht : 0 < t) :
    let law := Measure.pi (fun _ : Fin n => μ)
    let B := ∫ xs, empiricalSignedComplexity (Set.range (fused w a b)) xs ∂law
    law.real {xs | ∃ s, 2*L*B+t < (∫ x, loss x (fused w a b s x) ∂μ) -
      FinDist.avg (fun x => loss x (fused w a b s x)) xs} ≤ Real.exp (-2*(n:ℝ)*t^2) :=
  measurable_population_upper μ hn (fused w a b) hf hb loss L hL hg hl hc t ht

#print axioms measurable_population_upper
#print axioms finite_observation_quantizer
#print axioms binned_record_event
#print axioms width_perturbation
#print axioms scaled_empirical_width
