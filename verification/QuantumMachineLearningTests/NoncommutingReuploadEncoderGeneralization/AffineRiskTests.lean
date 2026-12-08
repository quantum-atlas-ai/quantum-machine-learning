module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.AffineRisk
import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.RegisterCopy
import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetRiskWitness

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

/-- Use the same row twice with distinct biases on the two occurrence angles.
The one-Lipschitz bounded loss may still depend on every labeled observation. -/
example {X Θ ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty Θ]
    {n : ℕ} (hn : 0 < n) {A r R : ℝ} (hA : 0 ≤ A) (hR : 1 < R)
    (x : X → EuclideanSpace ℝ ι) (hx : ∀ z, ‖x z‖ ≤ 1) (p : FinDist X)
    (modes : Θ → OccurrenceAtoms 2) (w : Θ → EuclideanSpace ℝ ι) (b : Θ → Fin 2 → ℝ)
    (hm : ∀ θ, occurrenceMass (R*r) (modes θ) ≤ A) (hw : ∀ θ, ‖w θ‖ ≤ r)
    (loss : X → ℝ → ℝ) (hl : ∀ z q, loss z q ∈ Set.Icc 0 1)
    (hc : ∀ z q q', |loss z q-loss z q'| ≤ |q-q'|) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => loss z (occurrenceScore (modes θ) (fun j => inner ℝ (w θ) (x z) + b θ j))
    p.probEvent (fun s : Fin n → X => ∃ θ,
      2*(A * Real.sqrt ((1-R⁻¹^2)⁻¹)/Real.sqrt n) + u < p.expect (f θ) - FinDist.avg (f θ) s)
      ≤ Real.exp (-2*(n:ℝ)*u^2) :=
  affine_population_risk hn hA hR x hx p modes (fun θ _ => w θ) b hm
    (fun θ _ => hw θ) loss hl hc u hu

/-- Any selected control wire acts on the full register, including all spectators. -/
example (m : ℕ) (j : Fin m) (z : (Fin m → Bool) × Bool → ℂ) :
    registerCopy (fun word => word j) (Matrix.diagonal z) =
      Matrix.diagonal (fun i => z (i.1,i.1 j)) :=
  registerCopy_diagonal _ _

#print axioms registerCopy_diagonal
#print axioms registerCopy_one
#print axioms registerMixed_diagonal
#print axioms nonconstant_loss_confidence
#print axioms affine_population_risk
#print axioms relative_gap_eq
#print axioms reset_loss_confidence

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
