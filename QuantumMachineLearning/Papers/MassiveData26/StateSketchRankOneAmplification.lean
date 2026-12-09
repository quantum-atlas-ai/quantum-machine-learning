module

public import Qatlib.Concepts.CoherentSim.CoherentOAA.OddApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rank-one singular-value amplification

This module records the rank-one compression used in the state-sketch analysis based on
Theorem 27 of Gilyén–Su–Low–Wiebe, arXiv:1806.01838. A one-column matrix with column
`r • v`, positive `r`, and unit vector `v` has the sole singular value `r`; consequently its odd
singular-value transform applies any response `f` to that sole singular value and has column
`f r • v`.

The one-column representation keeps the entire success output and restricts only the input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.RandCompile.ChannelBudget
open scoped BigOperators

noncomputable section
@[expose] public section

/-- A matrix indexed by `Unit` on the right has exactly one column. -/
@[nolint unusedArguments]
theorem rankOne_column_gram {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I Unit ℂ) {r : ℝ} (v : I → ℂ)
    (hA : ∀ i, A i () = (r : ℂ) * v i) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    Aᴴ * A = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  have hvC : ∑ i, star (v i) * v i = 1 := by
    calc
      ∑ i, star (v i) * v i = ∑ i, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        rfl
      _ = 1 := by rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hterm (i : I) : star (A i ()) * A i () = (r : ℂ) ^ 2 * (star (v i) * v i) := by
    have hstar : star (r : ℂ) = (r : ℂ) := by simp
    rw [hA, star_mul, hstar]
    ring
  ext i j
  cases i
  cases j
  change (∑ i, star (A i ()) * A i ()) = _
  simp_rw [hterm]
  rw [← Finset.mul_sum, hvC, mul_one]
  simp

/-- Every singular-value index of a rank-one one-column matrix is `r`. -/
theorem rankOne_singularValue {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I Unit ℂ) {r : ℝ} (v : I → ℂ)
    (hA : ∀ i, A i () = (r : ℂ) * v i) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hr : 0 < r)
    (j : Fin (Fintype.card Unit)) : matrixSingularValues A j = r := by
  have hgram := rankOne_column_gram A v hA hv
  let x := rightSingularBasis A j
  have hx : x ≠ 0 := by
    intro hx
    have hnorm := norm_rightSingularBasis A j
    change ‖x‖ = 1 at hnorm
    simp [hx] at hnorm
  have he := gram_apply_rightSingularBasis A j
  rw [hgram, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply] at he
  have hz : ((((r ^ 2 : ℝ) : ℂ) - (matrixSingularValues A j : ℂ) ^ 2) • x) = 0 :=
    (sub_smul _ _ _).trans (sub_eq_zero.mpr he)
  have hsqC : ((r ^ 2 : ℝ) : ℂ) = (matrixSingularValues A j : ℂ) ^ 2 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)
  have hsq : r ^ 2 = matrixSingularValues A j ^ 2 := by exact_mod_cast hsqC
  nlinarith [matrixSingularValues_nonneg A j]

/-- The odd singular-value transform of a rank-one one-column matrix is the scalar response
`f r` times its unit column. -/
theorem rankOne_oddSingularTransform_eq {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I Unit ℂ) {r : ℝ} (v : I → ℂ) (f : ℝ → ℂ)
    (hA : ∀ i, A i () = (r : ℂ) * v i) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hr : 0 < r) :
    oddSingularTransform A f = (f r) • Matrix.of (fun i (_ : Unit) => v i) := by
  have hs : ∀ j : Fin (Fintype.card Unit), matrixSingularValues A j = r :=
    rankOne_singularValue A v hA hv hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hconst (c : ℂ) :
      diagonal (fun _ : Fin (Fintype.card Unit) => c) = c • 1 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    apply congrArg Matrix.diagonal
    funext i
    change c = c * 1
    rw [mul_one]
  have hodd : oddSingularTransform A f = (f r / (r : ℂ)) • A := by
    calc
      oddSingularTransform A f = (f r / (r : ℂ)) • (oddSingularTransform A (fun x => (x : ℂ))) := by
        unfold oddSingularTransform
        simp_rw [hs]
        simp only [hconst, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        rw [div_mul_cancel₀ _ hrC]
      _ = (f r / (r : ℂ)) • A := by rw [oddSingularTransform_id]
  rw [hodd]
  ext i j
  cases j
  simp only [Matrix.smul_apply, Matrix.of_apply, hA, smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ hrC]

/-- Entrywise form of `rankOne_oddSingularTransform_eq`: the unique transformed column is
`f r • v`. -/
theorem rankOne_oddSingularTransform_apply {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I Unit ℂ) {r : ℝ} (v : I → ℂ) (f : ℝ → ℂ)
    (hA : ∀ i, A i () = (r : ℂ) * v i) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hr : 0 < r)
    (i : I) : oddSingularTransform A f i () = (f r) • v i := by
  rw [rankOne_oddSingularTransform_eq A v f hA hv hr]
  simp

end
end

end QuantumMachineLearning.Papers.MassiveData26
