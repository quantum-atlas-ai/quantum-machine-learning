module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredLaw

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory

/-- Two occurrence coordinates share exactly one selected ReLU row. The
learner also chooses the layout from the same separable parameter space.
The event and the integral concern the actual measured bounded loss. -/
example {X Θ A E : Type} [MeasurableSpace X] [PseudoMetricSpace Θ]
    [TopologicalSpace.SeparableSpace Θ] [Nonempty Θ]
    [NormedRing A] [NormedAlgebra ℂ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] {n D : ℕ} (hn : 0<n)
    (data : X → E) (hx : ∀ z, ‖data z‖ ≤ 1) {r t B : ℝ}
    (hr : 0≤r) (ht : 0<t) (hB : 0≤B) (row : Θ → ReluAngle E r)
    (state : A →ₗ[ℂ] ℂ) (s : Θ → List (CircuitStep A 2)) (o : A)
    (hm : ∀ θ, occurrenceMass t (measuredAtoms state (s θ) o) ≤ B)
    (hd : ∀ θ, ((s θ).map stepDegree).sum ≤ D)
    (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0≤L) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => (state (evaluateCircuit (fun _ => reluValue (data z) (row θ)) (s θ) o)).re
    let g := fun θ z => loss z (f θ z)
    let ρ := Real.exp (-t)
    let K := B*((1-ρ)⁻¹ + 8*r*ρ/(1-ρ)^2)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ z, |f θ z| ≤ 1) →
    (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z a b, |loss z a - loss z b| ≤ L*|a-b|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*L*K+u <
      (∫ z, g θ z ∂μ)-FinDist.avg (g θ) x} ≤ Real.exp (-2*(n:ℝ)*u^2) :=
  measured_relu_general_law μ hn data hx hr ht hB (fun θ _ => row θ) state s o hm hd loss L hL u hu

#print axioms measuredAtoms_degree
#print axioms measured_population_risk
#print axioms relu_ball_width
#print axioms measured_relu_risk
#print axioms separable_population_upper
#print axioms measured_relu_general_law

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
