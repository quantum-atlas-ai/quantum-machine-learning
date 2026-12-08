module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.SameResetFamily
import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetEntanglement

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory Matrix
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The unit input, unit direction, register labels, admitted data-loading
rows, fixed address and freely trained active gate are shared between the
actual target measurement and the costly first-layer state cover. -/
example {m : ℕ} {C : Type} [Fintype C] (j : Fin m) (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (c : C → Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ)
    (hc : ∀ θ, ∃ a, (firstDensity j v θ-c a).traceNorm < 1/2) :
    2^m ≤ Fintype.card C ∧
    (let gs := fittedBank j v (binarySetting (fun _ => true))
     indexedBorn gs (allSlots j) 0 - indexedBorn gs (allSlots j) v = 1) :=
  ⟨fittedBank_cover j v hv c hc,fittedBank_signal j v hv⟩

/-- The same fittedBank in the signal and count comparison supplies the
complete readouts in the population-risk event for every training setting. -/
example {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n m : ℕ} (hn : 0<n) (j : Fin m)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (data : X → EuclideanSpace ℝ ι) (hx : ∀ z, ‖data z‖≤1)
    {R : ℝ} (hR : 1<R) (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0≤L) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => indexedBorn (fittedBank j v θ) (allSlots j) (data z)
    let g := fun θ z => loss z (f θ z)
    let K := Real.exp (R*(Real.pi/2))*Real.sqrt ((1-R⁻¹^2)⁻¹)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z a b, |loss z a-loss z b|≤L*|a-b|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*L*K+u<(∫ z, g θ z ∂μ)-FinDist.avg (g θ) x}
      ≤ Real.exp (-2*(n:ℝ)*u^2) :=
  fittedBank_population μ hn j v hv data hx hR loss L hL u hu

#print axioms fittedBank_population
#print axioms fittedBank_cover
#print axioms fittedBank_signal
#print axioms reset_outputs
#print axioms copiedKet_entangled
#print axioms zero_target_gateorder

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
