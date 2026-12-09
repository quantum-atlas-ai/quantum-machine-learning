module

import QuantumMachineLearning.Concepts.QuantumCircuit.ConeNoiseBounds
import QuantumMachineLearning.Concepts.QuantumKernelDiagnostics.RationalFeatures
import QuantumMachineLearning.Concepts.TensorRank.TransformBounds

/-!
# Strict consumers of the kernel-diagnosis concepts

These examples use ordinary imports to check theorem applications, definition
reduction, and instance synthesis.
-/

open QuantumMachineLearning.Concepts.QuantumCircuit.ConeNoiseBounds
open QuantumMachineLearning.Concepts.QuantumKernelDiagnostics.RationalFeatures
open QuantumMachineLearning.Concepts.TensorRank.TransformBounds

example (d : ℕ) : (ball2 d).card ≤ (2 * d + 1) ^ 2 :=
  ball2_card_le d

example {α β : Type*} [Fintype α] [Fintype β] (v : α × β → ℂ) :
    schmidtRank v ≤ min (Fintype.card α) (Fintype.card β) :=
  schmidtRank_le_min_card v

example (a b c d : ℚ) : kern a b c d = (a * b + c * d) * (a * b + c * d) :=
  rfl
