module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.NonlinearRisk

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

/-- Two nonlinear uploads use the same row on the actual labeled law, while
the quantum coefficients and the chosen row vary together over all settings. -/
example {X H Θ : Type} [Fintype X] [DecidableEq X] [Nonempty H] [Nonempty Θ]
    {n D : ℕ} (hn : 0<n) (law : FinDist X) (val : X → H → ℝ) (row : Θ → H)
    (p : Θ → OccurrenceAtoms 2) {t A M W : ℝ} (ht : 0<t) (hA : 0≤A)
    (hM : 0≤M) (hv : ∀ z h, |val z h| ≤ M) (hm : ∀ θ, occurrenceMass t (p θ) ≤ A)
    (hd : ∀ θ a, a ∈ p θ → occurrenceDegree a.2 ≤ D)
    (hw : ∀ x : Fin n → X, absoluteWidth (fun i => val (x i)) ≤ W)
    (loss : X → ℝ → ℝ) (hl : ∀ z q, loss z q ∈ Set.Icc 0 1)
    (hc : ∀ z q q', |loss z q - loss z q'| ≤ |q-q'|) (u : ℝ) (hu : 0<u) :
    let ρ := Real.exp (-t)
    let K := A*((1-ρ)⁻¹*Real.sqrt n + (ρ/(1-ρ)^2)*(4*W))/n
    let l := fun θ z => loss z (occurrenceScore (p θ) (fun _ => val z (row θ)))
    law.probEvent (fun s : Fin n → X => ∃ θ, 2*K+u < law.expect (l θ)-FinDist.avg (l θ) s) ≤
      Real.exp (-2*(n:ℝ)*u^2) :=
  nonlinear_population_risk hn law val (fun θ _ => row θ) p ht hA hM hv hm hd hw loss hl hc u hu

#print axioms absoluteWidth_contraction
#print axioms degreeTrig_width
#print axioms empiricalSignedComplexity_word_le
#print axioms wordScore_occurrence
#print axioms wordMass_occurrence
#print axioms nonlinear_population_risk

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
