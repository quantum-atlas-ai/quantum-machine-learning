module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryEdgePauli
public import QuantumMachineLearning.Papers.LearningExperiments21.PauliOverlap
import Qatlib.Concepts.ChoiKraus.ChoiKrausChar.ChoiKrausCorrected
import Qatlib.Foundations.MixedFidelity.TraceNormRankBound
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
# Trace norm moments at a bounded-memory edge

The Pauli quadratic trace identity and Choi positivity give the
trace-norm second-moment bound for a completely positive rectangular map.
The output dimension is the dimension of the retained quantum memory.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Operator Reg)
open Qatlib.Foundations.MixedFidelity.TraceNormRankBound (traceNorm_sq_le_rank_hilbertSchmidt)
open Qatlib.Concepts.AdaptiveCP.BranchTrace (CompletelyPositive)
open Qatlib.Concepts.ChannelTheory.Stinespring (ChoiMatrix matrixUnit matrixUnit_apply)
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar (choiKrausCorrected)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint)
open scoped BigOperators Classical ComplexOrder

noncomputable section
@[expose] public section

/-- The trace of the Choi matrix is the trace of the map applied to the identity. -/
theorem choiMatrix_trace {D E : ℕ} (T : Operator D →ₗ[ℂ] Operator E) :
    (ChoiMatrix T).trace = (T 1).trace := by
  have hsum : (∑ i : Fin D, matrixUnit i i) = (1 : Operator D) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      simp [matrixUnit_apply]
    · have hzero (k : Fin D) : ¬ (k = i ∧ k = j) :=
        fun hk => h (hk.1.symm.trans hk.2)
      simp [matrixUnit_apply, h, hzero]
  calc
    _ = ∑ i : Fin D, (T (matrixUnit i i)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, ChoiMatrix, Fintype.sum_prod_type]
    _ = _ := by rw [← Matrix.trace_sum, ← map_sum, hsum]

/-- Squared trace norm of a Hermitian memory operator is at most its
dimension times the operator's quadratic trace. -/
theorem memory_trace_norm_sq_le_quadratic_trace {E : ℕ}
    (A : Operator E) (hA : A.IsHermitian) :
    A.traceNorm ^ 2 ≤ (E : ℝ) * (trace (A * A)).re := by
  have htrace : 0 ≤ (trace (Aᴴ * A)).re :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  calc
    _ ≤ (A.rank : ℝ) * (trace (Aᴴ * A)).re := traceNorm_sq_le_rank_hilbertSchmidt A
    _ ≤ (E : ℝ) * (trace (Aᴴ * A)).re :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast A.rank_le_width) htrace
    _ = _ := by rw [hA.eq]

/-- A completely positive rectangular map preserves Hermitian inputs. -/
private theorem memory_edge_map_hermitian {D E : ℕ} {T : Operator D →ₗ[ℂ] Operator E}
    (hT : CompletelyPositive T) (X : Operator D) (hX : X.IsHermitian) : (T X).IsHermitian := by
  obtain ⟨n, K, hK, _⟩ := (choiKrausCorrected D E T).2.1.mp hT
  rw [hK X]
  change (∑ j : Fin n, K j * X * (K j)ᴴ)ᴴ = ∑ j : Fin n, K j * X * (K j)ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

/-- The Pauli trace-norm second moment for a rectangular completely positive
edge, with the input normalization and total Pauli weight shown explicitly.
Restricting to the nonidentity words can only decrease this sum. -/
theorem memory_edge_pauli_trace_norm_moment {n E : ℕ} (e : Reg n ≃ Fin (2 ^ n))
    (T : Operator (2 ^ n) →ₗ[ℂ] Operator E) (hT : CompletelyPositive T) :
    let P (a : Fin n → Fin 4) := Matrix.reindex e e (pauliWord a)
    (∑ a : Fin n → Fin 4, (1 / 2 : ℝ) ^ n * (T (P a)).traceNorm ^ 2) ≤
      (E : ℝ) * (trace (T 1)).re ^ 2 := by
  let P (a : Fin n → Fin 4) := Matrix.reindex e e (pauliWord a)
  let J := ChoiMatrix T
  have hJ : J.PosSemidef := (choiKrausCorrected (2 ^ n) E T).1.mp hT
  have hP (a : Fin n → Fin 4) : (P a).IsHermitian := by
    ext i j
    change star (pauliWord a (e.symm j) (e.symm i)) = pauliWord a (e.symm i) (e.symm j)
    exact congrFun (congrFun (word_adjoint a) (e.symm i)) (e.symm j)
  have hsum : (∑ a : Fin n → Fin 4, (1 / 2 : ℝ) ^ n * (trace (T (P a) * T (P a))).re) =
      (trace (J * J)).re := by
    have h := congrArg Complex.re (choi_pauli_quadratic_trace e T)
    change (∑ a : Fin n → Fin 4, (1 / 2 : ℂ) ^ n * trace (T (P a) * T (P a))).re = _ at h
    rw [Complex.re_sum] at h
    have hc : (1 / 2 : ℂ) ^ n = ((↑((1 / 2 : ℝ) ^ n)) : ℂ) := by
      push_cast; norm_num
    simpa only [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  change (∑ a : Fin n → Fin 4, (1 / 2 : ℝ) ^ n * (T (P a)).traceNorm ^ 2) ≤ _
  calc
    _ ≤ ∑ a : Fin n → Fin 4,
        (1 / 2 : ℝ) ^ n * ((E : ℝ) * (trace (T (P a) * T (P a))).re) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left
        (memory_trace_norm_sq_le_quadratic_trace _ (memory_edge_map_hermitian hT _ (hP a)))
        (by positivity)
    _ = (E : ℝ) * (trace (J * J)).re := by
      rw [← hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ _ := by
      rw [← choiMatrix_trace T]
      exact mul_le_mul_of_nonneg_left (trace_mul_self_le_trace_sq J hJ) (Nat.cast_nonneg _)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
