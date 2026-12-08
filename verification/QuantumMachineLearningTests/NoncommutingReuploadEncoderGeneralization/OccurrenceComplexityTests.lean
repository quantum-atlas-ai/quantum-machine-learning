module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OccurrenceComplexity

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- A single affine row may occur with opposite integer frequencies, or be
reused at both uploads. The phase reduction uses the actual row at each slot. -/
example {ι : Type*} [Fintype ι] {m : ℕ} (p : OccurrenceAtoms m)
    (w : Fin m → EuclideanSpace ℝ ι) (b : Fin m → ℝ) (x : EuclideanSpace ℝ ι) :
    (evalFourier (affineAtoms p w b) x).re =
      occurrenceScore p (fun j => inner ℝ (w j) x + b j) :=
  affineAtoms_eval p w b x

/-- Scores on every ball record use the same parameters at every observation
and may jointly select frequencies, phases and encoder rows. -/
example {ι : Type*} [Fintype ι] {n m : ℕ} (hn : 0 < n)
    {R r A : ℝ} (hR : 1 < R) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1) :
    empiricalSignedComplexity
      {f | ∃ (p : OccurrenceAtoms m) (w : Fin m → EuclideanSpace ℝ ι) (b : Fin m → ℝ),
        occurrenceMass (R*r) p ≤ A ∧ (∀ j, ‖w j‖ ≤ r) ∧
        f = fun y => occurrenceScore p (fun j => inner ℝ (w j) y + b j)} x ≤
      A * Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n :=
  empiricalSignedComplexity_occurrence_le hn hR hr hA x hx

#print axioms affineAtoms_eval
#print axioms affineAtoms_mass
#print axioms empiricalSignedComplexity_occurrence_le

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
