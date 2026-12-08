module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.LocalPopulation

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder Classical

variable {W : Type} [Fintype W] [DecidableEq W] {k : ℕ}

/-- Two angle coordinates reuse one trainable row. Each physical local gate
may depend on the same selected parameter, and its individual diamond bound
is evaluated on the small system before attaching spectator wires. -/
example {X Θ E : Type} [MeasurableSpace X] [PseudoMetricSpace Θ]
    [TopologicalSpace.SeparableSpace Θ] [Nonempty Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0<n)
    (data : X → E) (hx : ∀ z, ‖data z‖ ≤ 1) {r t B : ℝ}
    (hr : 0≤r) (ht : 0<t) (row : Θ → ReluAngle E r)
    (ρ o : WireMatrix W) (hp : ρ.PosSemidef) (hρ : ρ.trace=1) (S : Finset W)
    (ho : o ∈ onSupport S) (hone : ‖o‖≤1) (s : Θ → List (PhysicalStep W 2 k))
    (L : ℕ) (hl : ∀ θ, layerCount (s θ) ≤ L) (hb : ∀ θ, comparisonBudget (s θ) ≤ B)
    (loss : X → ℝ → ℝ) (lip : ℝ) (hL : 0≤lip) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => (stateTrace ρ (evaluateCircuit (fun _ => reluValue (data z) (row θ))
      (physicalLayout (s θ)) o)).re
    let g := fun θ z => loss z (f θ z)
    let C := 1+2*Real.exp t
    let M := (C^L)^S.card * Real.exp (((C^L)^(k-1))*B)
    let a := Real.exp (-t)
    let K := M*((1-a)⁻¹ + 8*r*a/(1-a)^2)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z v w, |loss z v - loss z w| ≤ lip*|v-w|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*lip*K+u <
      (∫ z, g θ z ∂μ)-FinDist.avg (g θ) x} ≤ Real.exp (-2*(n:ℝ)*u^2) :=
  local_cptp_population μ hn data hx hr ht (fun θ _ => row θ) ρ o hp hρ S ho hone
    s L hl hb loss lip hL u hu

#print axioms amplified_dual_norm
#print axioms channel_dual_difference
#print axioms LocalKraus.local_diamond_difference
#print axioms uploadLayout_mass
#print axioms physicalLayout_mass
#print axioms local_born_mass
#print axioms physical_score_bounded
#print axioms local_cptp_population

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
