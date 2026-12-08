module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.GateOrder
import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.LocalSupportBound
import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.UploadModes

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open scoped NNReal

/-- A channel on at most two wires adds at most one wire on each nonzero
perturbation path. A single-wire readout pays for every data layer once. -/
example (C : ℝ≥0) (hc : 1 ≤ C) (ops : List LocalStep)
    (hv : ∀ op ∈ ops, op.Valid C 1) :
    (pathMass ops ⟨1,1⟩ : ℝ) ≤ (C:ℝ)^uploadCount ops *
      Real.exp ((C:ℝ)^uploadCount ops * gateBudget ops) := by
  have h := pathMass_le C hc 1 ops hv ⟨1,1⟩
  have hs := localSurcharge_le_exp C hc 1 (uploadCount ops) ops le_rfl
  simp at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  exact_mod_cast (by simpa using h :
    pathMass ops ⟨1,1⟩ ≤ C^uploadCount ops * localSurcharge C 1 ops)

/-- All Fourier modes of a commuting bank have zero order difference. -/
example {A ι : Type*} [NormedRing A] [Fintype ι] (w : ι → ℝ) (u : ι → A)
    (gs : List A) (hc : ∀ g ∈ gs, ∀ j, Commute g (u j)) :
    orderMass w u gs.prod = 0 := orderMass_bank_zero w u gs hc

#print axioms pathMass_le
#print axioms localSurcharge_le_exp
#print axioms upload_three_modes
#print axioms axis_mode_mass_le
#print axioms orderMass_bank_le
#print axioms orderMass_bank_zero

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
