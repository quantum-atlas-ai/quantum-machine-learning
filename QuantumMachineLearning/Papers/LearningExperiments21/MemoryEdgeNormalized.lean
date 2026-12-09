module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryEdgeMismatch
public import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalPauliLearning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized nonidentity Pauli moments at a bounded-memory edge

Normalization of the input Pauli word and averaging over the nonidentity words
turn the total trace-norm second moment into the edge estimate used in Lemma
6.3, Equation (133).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Operator Reg)
open Qatlib.Concepts.AdaptiveCP.BranchTrace (CompletelyPositive Instrument)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open MemoryLearningTree (freshEdgeMap freshEdgeMap_apply freshEdgeMap_cp freshInput)
open scoped BigOperators Classical ComplexOrder

noncomputable section
@[expose] public section

/-- The normalized trace-norm second moment over nonidentity Pauli words is
bounded by the squared trace of the output of the identity, with the memory
dimension and the nonidentity-word count made explicit. -/
theorem memory_edge_normalized_pauli_trace_norm_moment {n m : ℕ} (hn : 0 < n)
    (e : Reg n ≃ Fin (2 ^ n)) (T : Operator (2 ^ n) →ₗ[ℂ] Operator m)
    (hT : CompletelyPositive T) :
    (∑ a : NonidentityPauli n,
      (T (((2 : ℂ) ^ n)⁻¹ • Matrix.reindex e e (pauliWord a.val))).traceNorm ^ 2) /
        ((4 : ℝ) ^ n - 1) ≤
      (m : ℝ) / ((2 : ℝ) ^ n * ((4 : ℝ) ^ n - 1)) *
        (Matrix.trace (T 1)).re ^ 2 := by
  classical
  let D : ℝ := (2 : ℝ) ^ n
  let q : ℝ := D⁻¹
  let P (a : Fin n → Fin 4) := Matrix.reindex e e (pauliWord a)
  let F (a : Fin n → Fin 4) := q * (T (P a)).traceNorm ^ 2
  have hq : ‖((2 : ℂ) ^ n)⁻¹‖ = q := by
    rw [norm_inv, norm_pow]
    norm_num [q, D]
  have hq_nonneg : 0 ≤ q := by
    dsimp [q, D]
    positivity
  have hfour : 0 < (4 : ℝ) ^ n - 1 := by
    have hpow : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hn
    norm_num at hpow
    linarith
  have hnormalized :
      (∑ a : NonidentityPauli n,
        (T (((2 : ℂ) ^ n)⁻¹ • P a.val)).traceNorm ^ 2) =
        q * ∑ a : NonidentityPauli n, F a.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, Matrix.traceNorm_smul, hq]
    dsimp [F]
    ring
  have hsubset : (∑ a : NonidentityPauli n, F a.val) ≤
      ∑ a : Fin n → Fin 4, F a := by
    let rest := Finset.univ.erase (identityPauliLabel n)
    have hrest := Finset.sum_subtype rest (p := fun a => a ≠ identityPauliLabel n)
      (F := inferInstance) (fun a => by simp [rest]) F
    rw [← hrest]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ rest)
    intro a _ _
    dsimp [F]
    positivity
  have hMoment : (∑ a : Fin n → Fin 4, F a) ≤
      (m : ℝ) * (Matrix.trace (T 1)).re ^ 2 := by
    simpa only [F, P, q, D, one_div, inv_pow] using
      memory_edge_pauli_trace_norm_moment e T hT
  calc
    _ = (q * ∑ a : NonidentityPauli n, F a.val) / ((4 : ℝ) ^ n - 1) := by
      rw [hnormalized]
    _ ≤ (q * ((m : ℝ) * (Matrix.trace (T 1)).re ^ 2)) / ((4 : ℝ) ^ n - 1) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsubset.trans hMoment) hq_nonneg) hfour.le
    _ = _ := by
      simp only [q, D, div_eq_mul_inv, _root_.mul_inv_rev]
      ring

/-- The plus Pauli alternative differs from the maximally mixed input by its
normalized Pauli word. This equality uses the same numbering on both inputs. -/
theorem pauli_alternative_sub_null_reindex {n : ℕ} (e : Reg n ≃ Fin (2 ^ n))
    (a : NonidentityPauli n) :
    Matrix.reindex e e (pauliAlternativeState a 1) - Matrix.reindex e e (pauliNullState n) =
      ((2 : ℂ) ^ n)⁻¹ • Matrix.reindex e e (pauliWord a.val) := by
  let U := Matrix.reindexLinearEquiv ℂ ℂ e e
  change U (pauliAlternativeState a 1) - U (pauliNullState n) = ((2 : ℂ) ^ n)⁻¹ • U (pauliWord a.val)
  rw [← map_sub, pauliAlternativeState, pauliNullState, Complex.ofReal_one, one_smul, smul_add,
    add_sub_cancel_left, map_smul]

/-- Equation (133) of Chen et al., for the actual fresh-copy instrument edge
and every positive semidefinite retained memory at the parent. -/
theorem memory_edge_normalized_pauli_mismatch {O : Type*} [Fintype O] {n m : ℕ}
    (hn : 0 < n) (e : Reg n ≃ Fin (2 ^ n)) (I : Instrument O ((2 ^ n) * m) m)
    (o : O) (sigma : Operator m) (hSigma : sigma.PosSemidef) :
    let null := Matrix.reindex e e (pauliNullState n)
    let alternative (a : NonidentityPauli n) := Matrix.reindex e e (pauliAlternativeState a 1)
    (∑ a : NonidentityPauli n,
      (I.branch o (freshInput (alternative a) sigma) -
        I.branch o (freshInput null sigma)).traceNorm ^ 2) / ((4 : ℝ) ^ n - 1) ≤
      (m : ℝ) / ((2 : ℝ) ^ n * ((4 : ℝ) ^ n - 1)) *
        (Matrix.trace (I.branch o (freshInput 1 sigma))).re ^ 2 := by
  dsimp only
  simp_rw [← freshEdgeMap_apply, ← map_sub, pauli_alternative_sub_null_reindex]
  exact memory_edge_normalized_pauli_trace_norm_moment hn e (freshEdgeMap I o sigma)
    (freshEdgeMap_cp I o hSigma)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
