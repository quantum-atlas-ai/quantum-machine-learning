import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MeasureAffineTail

open MeasureTheory ProbabilityTheory
open QuantumMachineLearning.SoftExpertFusionSharedCapacity
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The lower event compares actual integral population loss against actual fitted
empirical loss, for two experts paired by the same parameter and the original input law. -/
example {X S : Type} [MeasurableSpace X] [Fintype S] [Nonempty S] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (w : X → ℝ) (a b : S → X → ℝ)
    (hf : ∀ θ, Measurable (fused w a b θ)) (hb : ∀ θ x, |fused w a b θ x| ≤ 1) :
    let f := fused w a b
    let law := Measure.pi (fun _ : Fin n => μ)
    let B := ∫ xs, empiricalSignedComplexity (Set.range f) xs ∂law
    let ν := μ.prod (uniformOn (Set.univ : Set Bool))
    (1:ℝ)/24 ≤ (Measure.pi (fun _ : Fin n => ν)).real {xs |
      (B+1/Real.sqrt n)/120 ≤ sSup (Set.range fun θ =>
        (∫ z, affineLoss (f θ z.1) z.2 ∂ν) -
        FinDist.avg (fun z => affineLoss (f θ z.1) z.2) xs)} := by
  dsimp only
  simp_rw [fun θ => measurable_affine_risk μ _ (hf θ) (hb θ)]
  exact measurable_affine_lower μ _ hf hb hn

#print axioms measurable_affine_risk
#print axioms measurable_affine_lower
#print axioms binned_fair_labels
#print axioms closed_tail_of_slack
