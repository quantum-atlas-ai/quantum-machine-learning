import QuantumMachineLearning.SoftExpertFusionSharedCapacity.LinearFusion
import QuantumMachineLearning.SoftExpertFusionSharedCapacity.LabelledUpper

open MeasureTheory
open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.SoftExpertFusionSharedCapacity
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The column estimate measures the same paired signs shared by both experts. -/
example {X : Type} {d n : ℕ} (w p q : X → ℝ) (A B : Fin d → X → ℝ) (xs : Fin n → X) :
    let c := fun j x => w x*A j x+(1-w x)*B j x
    let H := (∑ j, Real.sqrt (∑ i, (c j (xs i))^2))/(n:ℝ)
    let R := empiricalSignedComplexity (Set.range (fused w (linearExpert p A) (linearExpert q B))) xs
    H/Real.sqrt 3 ≤ R ∧ R ≤ H := linear_fusion_bounds w p q A B xs

/-- A global setting is selectable on the entire labelled sample. The feature-only
width uses the original feature marginal of an arbitrary joint input-label law. -/
example {X Y S : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype S] [Nonempty S]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (w : X → ℝ) (a b : S → X → ℝ)
    (hf : ∀ s, Measurable (fused w a b s)) (hb : ∀ s x, |fused w a b s x| ≤ 1)
    (loss : X × Y → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ s, Measurable (fun z : X × Y => loss z (fused w a b s z.1)))
    (hl : ∀ s (z : X × Y), loss z (fused w a b s z.1) ∈ Set.Icc 0 1)
    (hc : ∀ z u v, |loss z u-loss z v| ≤ L*|u-v|) (t : ℝ) (ht : 0 < t) :
    let B := ∫ xs, empiricalSignedComplexity (Set.range (fused w a b)) xs
      ∂Measure.pi (fun _ : Fin n => μ.map Prod.fst)
    (Measure.pi (fun _ : Fin n => μ)).real {zs | ∃ s, 2*L*B+t <
      (∫ z, loss z (fused w a b s z.1) ∂μ) -
      FinDist.avg (fun z => loss z (fused w a b s z.1)) zs} ≤ Real.exp (-2*(n:ℝ)*t^2) :=
  labelled_population_upper μ hn _ hf hb loss L hL hg hl hc t ht

#print axioms labelled_population_upper
#print axioms linear_signed_width
#print axioms linear_fusion_bounds
