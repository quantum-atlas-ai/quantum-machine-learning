module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaGaussianMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!

# Trace normalization of the PCA permutation sum

The trace of the unnormalized permutation sum is the dimension's
ascending factorial. This determines the scalar from any proportional
trace-one tensor moment, independently of a radial integral formula.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix

noncomputable section
@[expose] public section

private theorem count_cons {I : Type*} [DecidableEq I] {j : ℕ}
    (a : I) (x : Fin j → I) (i : I) :
    pcaCoordinateCount (Fin.cons a x) i = (if a = i then 1 else 0) + pcaCoordinateCount x i := by
  have h {X : Type} [Fintype X] (z : X → I) :
      pcaCoordinateCount z i = ∑ k, if z k = i then 1 else 0 := by
    simp [pcaCoordinateCount]
  rw [h, h, Fin.sum_univ_succ]
  rfl

private theorem sum_count {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ} (x : Fin j → I) :
    (∑ i, pcaCoordinateCount x i) = j := by
  simpa only [pcaCoordinateCount, Fintype.card_fin, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

private theorem factorial_weight_cons {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ}
    (a : I) (x : Fin j → I) :
    (∏ i, (pcaCoordinateCount (Fin.cons a x) i).factorial) =
      (pcaCoordinateCount x a + 1) * ∏ i, (pcaCoordinateCount x i).factorial := by
  have h (i : I) : (pcaCoordinateCount (Fin.cons a x) i).factorial =
      (if i = a then pcaCoordinateCount x a + 1 else 1) * (pcaCoordinateCount x i).factorial := by
    rw [count_cons]
    by_cases hi : i = a
    · subst i
      simp [Nat.add_comm 1, Nat.factorial_succ]
    · simp [hi, Ne.symm hi]
  simp_rw [h, Finset.prod_mul_distrib]
  simp

private theorem sum_factorial_weights {I : Type*} [Fintype I] [DecidableEq I] (j : ℕ) :
    (∑ x : Fin j → I, ∏ i, (pcaCoordinateCount x i).factorial) =
      (Fintype.card I).ascFactorial j := by
  induction j with
  | zero => simp [pcaCoordinateCount]
  | succ j ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j + 1) => I)), Fintype.sum_prod_type,
      Finset.sum_comm]
    simp_rw [Fin.consEquiv, Equiv.coe_fn_mk, factorial_weight_cons, ← Finset.sum_mul,
      Finset.sum_add_distrib, sum_count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Finset.mul_sum, ih, Nat.ascFactorial_succ, Nat.add_comm j]
    rfl

private theorem permutation_sum_diag {I : Type*} [Fintype I] [DecidableEq I]
    {j : ℕ} (x : Fin j → I) :
    (∑ σ : Equiv.Perm (Fin j), pcaPermutationOperator σ) x x =
      ((∏ i, (pcaCoordinateCount x i).factorial : ℕ) : ℂ) := by
  rw [Matrix.sum_apply]
  have hc (σ : Equiv.Perm (Fin j)) : (x = x ∘ σ) = (x ∘ σ = x) := propext eq_comm
  simp only [pcaPermutationOperator, Matrix.of_apply, hc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype (fun σ : Equiv.Perm (Fin j) => x ∘ σ = x),
    pca_compatible_permutation_count x x, ite_eq_left rfl]

/-- The total diagonal of the symmetric permutation sum is the product
of the dimension and its next `j-1` successors. -/
theorem pca_permutation_sum_trace {I : Type*} [Fintype I] [DecidableEq I] (j : ℕ) :
    (∑ σ : Equiv.Perm (Fin j), (pcaPermutationOperator σ : Matrix (Fin j → I) (Fin j → I) ℂ)).trace =
      ((Fintype.card I).ascFactorial j : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, permutation_sum_diag, ← Nat.cast_sum,
    sum_factorial_weights]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
