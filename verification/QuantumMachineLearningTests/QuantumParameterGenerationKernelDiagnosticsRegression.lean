import QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ParityImpossibility
import QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifact
import QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifactLibrary
import QuantumMachineLearning.Concepts.QuantumKernelDiagnostics.RationalFeatures
import QuantumMachineLearning.Concepts.TensorRank.TransformBounds
import QuantumMachineLearning.Concepts.QuantumCircuit.ConeNoiseBounds
import QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ScoreStructure

/-!
Full-type consumers of the seven qpg-23 finite and algebraic diagnostics.
The finite parity, rational tables, scalar noise and matrix-rank contracts remain
separate from physical-state, causal-cone, general RKHS and quantum-advantage claims.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QuantumMachineLearningTests.QuantumParameterGenerationKernelDiagnostics

section Parity

open QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ParityImpossibility

example (a : Fin 8) :
    (Finset.univ.filter (fun b => label a b = 0)).card = 4 ∧
      (Finset.univ.filter (fun b => label a b = 1)).card = 4 := l1a_indep_a a

example (b : Fin 8) :
    (Finset.univ.filter (fun a => label a b = 0)).card = 4 ∧
      (Finset.univ.filter (fun a => label a b = 1)).card = 4 := l1a_indep_b b

example (f : Fin 8 → Fin 2) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 => f p.1 = label p.1 p.2)).card = 32 :=
  l1b_accuracy_half f

end Parity

section Tables

open QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifact

example : r0 0 + r0 1 = r1 0 + r1 1 ∧ r0 2 + r0 3 = r1 2 + r1 3 :=
  qubit0_marginals_equal

example : r0 0 + r0 2 = r1 0 + r1 2 ∧ r0 1 + r0 3 = r1 1 + r1 3 :=
  qubit1_marginals_equal

example : xzE r0 ≠ xzE r1 := xz_distinguishes

example :
    (r0 0 + r0 1 = r1 0 + r1 1) ∧ (r0 0 + r0 2 = r1 0 + r1 2) ∧
      (xzE r0 ≠ xzE r1) := measurement_artifact

end Tables

section LibraryTable

open QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifactLibrary

example (b : Fin 2) : ptRow 0 b = ptRow 1 b := ptRow_equal b

example : xzE 0 ≠ xzE 1 := xzE_diff

example : (∀ b, ptRow 0 b = ptRow 1 b) ∧ (xzE 0 ≠ xzE 1) :=
  measurement_artifact_lib

end LibraryTable

section RationalFeatures

open QuantumMachineLearning.Concepts.QuantumKernelDiagnostics.RationalFeatures

example (ai aj bi bj : ℚ) : kern ai aj bi bj = phiIP ai aj bi bj :=
  kern_eq_phiIP ai aj bi bj

example (ai bi : ℚ) : fval ai bi = vOdot ai bi := f_in_RKHS ai bi

example : ¬ ∃ c : ℚ, ∀ (ai bi : ℚ), fval ai bi = c := constant_map_cannot_realize

end RationalFeatures

section MatrixRanks

open QuantumMachineLearning.Concepts.TensorRank.TransformBounds

example {α β : Type*} [Fintype α] [Fintype β] (v : α × β → ℂ) :
    schmidtRank v ≤ min (Fintype.card α) (Fintype.card β) := schmidtRank_le_min_card v

example {a b : ℕ} (v : (Fin a → Fin 2) × (Fin b → Fin 2) → ℂ) :
    schmidtRank v ≤ 2 ^ min a b := schmidtRank_le_two_pow_min v

example {m n ι : Type*} [Fintype m] [Fintype n]
    (A : ι → Matrix m m ℂ) (B : ι → Matrix n n ℂ) (M : Matrix m n ℂ) (s : Finset ι) :
    (∑ k ∈ s, A k * M * (B k)ᵀ).rank ≤ s.card * M.rank :=
  rank_sum_transform_finset_le A B M s

example {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (A : ι → Matrix m m ℂ) (B : ι → Matrix n n ℂ) (M : Matrix m n ℂ) :
    (∑ k, A k * M * (B k)ᵀ).rank ≤ Fintype.card ι * M.rank :=
  rank_sum_transform_le A B M

end MatrixRanks

section GeometryAndNoise

open QuantumMachineLearning.Concepts.QuantumCircuit.ConeNoiseBounds

example (d : ℕ) : (ball2 d).card ≤ (2 * d + 1) ^ 2 := ball2_card_le d

example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    (1 - q) ^ (k + 1) ≤ (1 - q) ^ k := pow_one_sub_le hq0 hq1 k

example {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m N : ℕ} (h : m ≤ N) :
    (1 - q) ^ N ≤ (1 - q) ^ m := pow_one_sub_anti_mono hq0 hq1 h

end GeometryAndNoise

section Attention

open QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ScoreStructure

example (a : ℝ) :
    attnOutput a 0 + attnOutput a 1 = valueVec 0 + valueVec 1 := attn_sum_conserved a

example (a : ℝ) : ¬ (attnOutput a 0 = 1 ∧ attnOutput a 1 = 1) := score_unreachable a

end Attention

end QuantumMachineLearningTests.QuantumParameterGenerationKernelDiagnostics
