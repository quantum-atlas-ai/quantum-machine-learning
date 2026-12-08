module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.DenseResetFamily

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory Matrix
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- All m gates have positive probability at the displayed setting; they
and all independent slopes belong to the same trained complete-score model. -/
example {m : ℕ} (hm : 0<m) {C : Type} [Fintype C] (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (c : C → Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ)
    (hc : ∀ θ, ∃ i, (preparedDensity (fun j => inner ℝ (denseBank v θ j).first v)-c i).traceNorm < 1/2) :
    2^m ≤ Fintype.card C ∧
    (let gs := denseBank v (binarySetting (fun _ : Fin m => true))
     1-Real.exp (-1) ≤ indexedBorn gs (List.finRange m) 0 - indexedBorn gs (List.finRange m) v) :=
  ⟨denseBank_cover v hv c hc,denseBank_signal hm v hv⟩

/-- The same denseBank in the signal and count comparison supplies the
complete readouts in the population-risk event for every training setting. -/
example {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (data : X → EuclideanSpace ℝ ι) (hx : ∀ z, ‖data z‖≤1)
    {R : ℝ} (hR : 1<R) (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0≤L) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => indexedBorn (denseBank v θ) (List.finRange m) (data z)
    let g := fun θ z => loss z (f θ z)
    let K := Real.exp (R*(Real.pi/2))*Real.sqrt ((1-R⁻¹^2)⁻¹)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z a b, |loss z a-loss z b|≤L*|a-b|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*L*K+u<(∫ z, g θ z ∂μ)-FinDist.avg (g θ) x}
      ≤ Real.exp (-2*(n:ℝ)*u^2) :=
  by
    let : Nonempty (ResetSettings m) := ⟨binarySetting (fun _ => false)⟩
    exact complete_reset_population μ hn data hx (denseBank v) (List.finRange m)
      (r := Real.pi/2) (by positivity) hR (denseBank_legal hm v hv) loss L hL u hu

#print axioms complete_reset_population
#print axioms denseBank_budget
#print axioms denseBank_signal
#print axioms denseBank_cover

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
