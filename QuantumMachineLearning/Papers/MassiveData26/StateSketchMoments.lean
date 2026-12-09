module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSeed
import Qatlib.Concepts.SketchSpectral.SketchAnalysis.SketchOperatorConcentration
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Ring

/-!
# Even moments of the signed sum in state sketching

The scalar specialization of the finite trace recurrence gives the
odd-factor product in (323) of arXiv:2604.07639v2. The degree of the signed sum
then transfers the bound from the full cube to a bounded-independence seed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open Qatlib.Concepts.SketchSpectral.SketchAnalysis
open scoped Classical BigOperators Matrix

noncomputable section
@[expose] public section

/-- A fixed linear combination of the real signs at the supplied Boolean coordinates. -/
def stateSketchSignedSum {r : ℕ} (a : Fin r → ℝ) (x : SignCube (Fin r)) : ℝ :=
  ∑ i, a i * boolSign (x i)

/-- Only singleton characters occur in the linear signed sum. -/
theorem state_sketch_signed_sum_degree {r : ℕ} (a : Fin r → ℝ) :
    DegreeAtMost (stateSketchSignedSum a) 1 := by
  intro S hS
  have hne (i : Fin r) : ({i} : Finset (Fin r)) ≠ S := by
    intro h
    rw [← h, Finset.card_singleton] at hS
    omega
  have he (x : SignCube (Fin r)) : stateSketchSignedSum a x * character S x =
      ∑ i, a i * (character {i} x * character S x) := by
    simp [stateSketchSignedSum, character, Finset.sum_mul, mul_assoc]
  simp only [coefficient, he, uniformMean_sum_mul, character_orthogonality, hne,
    ite_false, mul_zero, Finset.sum_const_zero]

/-- The finite trace recurrence on one-dimensional real Hermitian matrices
becomes the scalar recurrence with variance `Σ_i a_i²`. -/
private theorem state_sketch_moment_recurrence {r : ℕ} (a : Fin r → ℝ) (m : ℕ) (hm : Even m) :
    uniformMean (fun x => stateSketchSignedSum a x ^ (m + 2)) ≤
      ((m + 1 : ℕ) : ℝ) * (∑ i, a i ^ 2) * uniformMean (fun x => stateSketchSignedSum a x ^ m) := by
  let diag (c : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ => (c : ℂ))
  let B (i : Fin r) := diag (a i)
  have hB (i : Fin r) : (B i).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    change star (fun _ : Fin 1 => (a i : ℂ)) = _
    funext j
    simp
  have hx (x : SignCube (Fin r)) : sketchSignMatrix B x = diag (stateSketchSignedSum a x) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst j
    simp only [sketchSignMatrix, Matrix.sum_apply, Matrix.smul_apply, B, diag, Matrix.diagonal_apply_eq,
      smul_eq_mul, stateSketchSignedSum, Complex.ofReal_sum, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro l _
    have hsign : sketchSign (x l) = (boolSign (x l) : ℂ) := by
      cases x l <;> simp [boolSign, sketchSign]
    rw [hsign, mul_comm]
  have hv : (∑ i, B i * B i) = diag (∑ i, a i ^ 2) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst j
    simp [B, diag, Matrix.diagonal_mul_diagonal, Matrix.sum_apply, pow_two, Complex.ofReal_sum, Complex.ofReal_mul]
  have htrace (u : ℝ) (j : ℕ) : (Matrix.trace (diag u ^ j)).re = u ^ j := by
    simp [diag, Matrix.diagonal_pow, ← Complex.ofReal_pow]
  have htrace_mul (u v : ℝ) (j : ℕ) : (Matrix.trace (diag u ^ j * diag v)).re = u ^ j * v := by
    simp [diag, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
  have hh := sketchSign_trace_moment_recurrence B hB m hm
  simp only [hx, hv, htrace, htrace_mul, ← Finset.sum_mul] at hh
  unfold uniformMean
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hh.trans_eq (by ring)) (by positivity)

/-- The product of the first `k` positive odd numbers is at most `k^k`. -/
private theorem state_sketch_odd_product_le (k : ℕ) (hk : 0 < k) :
    (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) ≤ (k : ℝ) ^ k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) = (n : ℝ) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have hP : 0 ≤ ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h := Real.geom_mean_le_arith_mean (Finset.range k) (fun _ => 1) (fun i => 2 * (i : ℝ) + 1)
    (fun _ _ => by norm_num) (by simpa using hkr) (fun _ _ => by positivity)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul, Real.rpow_one, hsum] at h
  rw [pow_two, mul_div_cancel_right₀ _ hkr.ne'] at h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hP _) h k
  conv_lhs at hp => rw [← Real.rpow_natCast, ← Real.rpow_mul hP, inv_mul_cancel₀ hkr.ne', Real.rpow_one]
  exact hp

/-- Under fully independent signs, the even moment is bounded by the
`k`th power of `k` times the variance, as in (323). -/
theorem state_sketch_uniform_even_moment {r : ℕ} (a : Fin r → ℝ) (k : ℕ) (hk : 0 < k) :
    uniformMean (fun x => stateSketchSignedSum a x ^ (2 * k)) ≤
      ((k : ℝ) * (∑ i, a i ^ 2)) ^ k := by
  let v := ∑ i, a i ^ 2
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h (j : ℕ) : uniformMean (fun x => stateSketchSignedSum a x ^ (2 * j)) ≤
      (∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) * v ^ j := by
    induction j with
    | zero => simp [uniformMean]
    | succ j ih =>
      have hrec := state_sketch_moment_recurrence a (2 * j) ⟨j, by omega⟩
      rw [show 2 * j + 2 = 2 * (j + 1) by omega] at hrec
      change uniformMean (fun x => stateSketchSignedSum a x ^ (2 * (j + 1))) ≤
        ((2 * j + 1 : ℕ) : ℝ) * v * uniformMean (fun x => stateSketchSignedSum a x ^ (2 * j)) at hrec
      calc
        _ ≤ _ := hrec
        _ ≤ ((2 * j + 1 : ℕ) : ℝ) * v * ((∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) * v ^ j) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [Finset.prod_range_succ, pow_succ]; push_cast; ring
  rw [mul_pow]
  exact (h k).trans (mul_le_mul_of_nonneg_right (state_sketch_odd_product_le k hk) (pow_nonneg hv k))

/-- A `2k`-wise independent seed has the same even-moment bound for a linear signed sum. -/
theorem state_sketch_seeded_even_moment {r k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (a : Fin r → ℝ) (X : Ω → SignCube (Fin r)) (hX : KWiseIndependent X (2 * k)) (hk : 0 < k) :
    uniformMean (fun ω => stateSketchSignedSum a (X ω) ^ (2 * k)) ≤
      ((k : ℝ) * (∑ i, a i ^ 2)) ^ k := by
  rw [hX.uniformMean_pow_eq (state_sketch_signed_sum_degree a) (by simp)]
  exact state_sketch_uniform_even_moment a k hk

end
end
end QuantumMachineLearning.Papers.MassiveData26
