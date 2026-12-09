module

public import QuantumMachineLearning.Papers.LearningExperiments21.SymmetricTensorLower
public import Qatlib.Foundations.PPTMatrix.OperatorCones.ForMathlib.RankFactorization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring

/-!

# Symmetric tensor weights of the PCA measurement effects

The Chen–Cotler–Huang–Li bound on pure product states extends by
multilinearity to arbitrary positive matrices. In particular it
applies to the normalized effects of an adaptive single-copy POVM.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open scoped BigOperators ComplexOrder
open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones (exists_sum_vecMulVec_of_posSemidef)

noncomputable section
@[expose] public section

/-- The tensor product of the same-space factors in the tuple basis. -/
def pcaTensorProduct {I : Type*} {n : ℕ} (A : Fin n → Matrix I I ℂ) :
    Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- Permute the tensor factors, with the output row at `x` reading the
input coefficient at `x ∘ σ`. -/
def pcaPermutationOperator {I : Type*} [DecidableEq I] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.of fun x y => if y = x ∘ σ then 1 else 0

/-- The unnormalized sum of tensor permutation expectations. -/
def pcaSymmetricTraceSum {I : Type*} [Fintype I] {n : ℕ}
    (A : Fin n → Matrix I I ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → I, ∏ i, A i (x (σ i)) (x i)

/-- The coordinate sum is the trace against the operator in (E15). -/
theorem pca_symmetric_trace_sum_eq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (A : Fin n → Matrix I I ℂ) :
    pcaSymmetricTraceSum A =
      ∑ σ : Equiv.Perm (Fin n), (pcaPermutationOperator σ * pcaTensorProduct A).trace := by
  unfold pcaSymmetricTraceSum
  apply Finset.sum_congr rfl
  intro σ _
  simp [Matrix.trace, Matrix.mul_apply, pcaPermutationOperator, pcaTensorProduct, ite_mul,
    Function.comp_def]

/-- The coordinate expectation on pure tensor factors is precisely the pure-state weight. -/
theorem pca_symmetric_trace_sum_pure {I : Type*} [Fintype I] {n : ℕ}
    (ψ : Fin n → I → ℂ) :
    pcaSymmetricTraceSum (fun i => Matrix.vecMulVec (ψ i) (star (ψ i))) =
      pcaTensorPermutationWeight ψ := by
  simp only [pcaSymmetricTraceSum, pcaTensorPermutationWeight, pcaProductVector, Matrix.vecMulVec_apply,
    Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ =>
    Finset.prod_congr rfl fun i _ => mul_comm _ _

/-- The symmetric permutation sum on a product of positive matrices
is at least the product of the traces. The unnormalized statement
includes zero effects and can be applied without choosing eigenvectors. -/
theorem pca_symmetric_trace_sum_lower {I : Type*} [Fintype I] {n : ℕ}
    (A : Fin n → Matrix I I ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (∏ i, (A i).trace.re) ≤ (pcaSymmetricTraceSum A).re := by
  choose N v hv using fun i => exists_sum_vecMulVec_of_posSemidef (hA i)
  have htrace (i : Fin n) : (A i).trace.re = ∑ j, ∑ x, Complex.normSq (v i j x) := by
    rw [hv i, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      rfl
  have hexpand : pcaSymmetricTraceSum A =
      ∑ q : ∀ i, Fin (N i), pcaSymmetricTraceSum
        (fun i => Matrix.vecMulVec (v i (q i)) (star (v i (q i)))) := by
    unfold pcaSymmetricTraceSum
    have h (σ : Equiv.Perm (Fin n)) (x : Fin n → I) :
        (∏ i, A i (x (σ i)) (x i)) =
          ∑ q : ∀ i, Fin (N i), ∏ i,
            Matrix.vecMulVec (v i (q i)) (star (v i (q i))) (x (σ i)) (x i) := by
      simp_rw [hv, Matrix.sum_apply]
      exact Fintype.prod_sum _
    simp_rw [h]
    conv_lhs =>
      arg 2
      ext σ
      rw [Finset.sum_comm]
    exact Finset.sum_comm
  simp_rw [htrace]
  rw [Fintype.prod_sum, hexpand, Complex.re_sum]
  exact Finset.sum_le_sum fun q _ => by
    rw [pca_symmetric_trace_sum_pure]
    exact pca_tensor_permutation_weight_lower _

/-- Matrix form of the bound, for trace-one positive factors. -/
theorem pca_symmetric_trace_sum_density_lower {I : Type*} [Fintype I] {n : ℕ}
    (A : Fin n → Matrix I I ℂ) (hA : ∀ i, (A i).PosSemidef) (htr : ∀ i, (A i).trace = 1) :
    1 ≤ (pcaSymmetricTraceSum A).re := by
  simpa only [htr, Complex.one_re, Finset.prod_const_one] using pca_symmetric_trace_sum_lower A hA

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
