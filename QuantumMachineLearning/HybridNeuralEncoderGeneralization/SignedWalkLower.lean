module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedScoreComplexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# An absolute-moment lower bound for the signed walk

The second and fourth moments of the finite uniform sign sum imply the
lower bound used when the affine bias is chosen to match the sign sum.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

open scoped BigOperators

/-- The signed count on a uniform sign word. -/
@[expose] public noncomputable def signedCount {n : ℕ} (σ : Fin n → Bool) : ℝ :=
  ∑ i, fairSign (σ i)

/-- The uniform mean of the signed count is zero, by complementing all bits. -/
public theorem mean_signedCount (n : ℕ) : (𝔼 σ : Fin n → Bool, signedCount σ) = 0 := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have h := Fintype.expect_equiv e (fun σ => signedCount σ) (fun σ => -signedCount σ) (by
    intro σ
    have hi (i : Fin n) : e σ i = !σ i := rfl
    simp only [signedCount, hi, fairSign_not, Finset.sum_neg_distrib, neg_neg])
  rw [Finset.expect_neg_distrib] at h
  linarith

/-- The signed count on n samples has second moment n. -/
public theorem mean_signedCount_sq (n : ℕ) : (𝔼 σ : Fin n → Bool, signedCount σ ^ 2) = n := by
  simpa [signedCount, smul_eq_mul, Real.norm_eq_abs] using
    signed_sum_norm_second_moment (fun _ : Fin n => (1 : ℝ))

/-- A uniform sign word splits into a fair bit and an independent tail. -/
theorem expect_signWord_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 σ, f σ) = 𝔼 b : Bool, 𝔼 τ : Fin n → Bool, f (Fin.cons b τ) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    _ = 𝔼 p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]

/-- The two values of one independent sign give a two-point arithmetic mean. -/
theorem expect_bool_eq (f : Bool → ℝ) : (𝔼 b, f b) = (f true + f false) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.univ_bool]
  simp

/-- The fourth moment of the signed count is `3 * n^2 - 2 * n`. -/
public theorem mean_signedCount_fourth (n : ℕ) :
    (𝔼 σ : Fin n → Bool, signedCount σ ^ 4) = 3 * (n : ℝ) ^ 2 - 2 * n := by
  induction n with
  | zero => simp [signedCount]
  | succ n ih =>
    rw [expect_signWord_succ]
    simp only [signedCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change (𝔼 b : Bool, 𝔼 τ : Fin n → Bool, (fairSign b + signedCount τ) ^ 4) = _
    rw [expect_bool_eq]
    simp [fairSign]
    rw [← Finset.expect_add_distrib, Finset.expect_div]
    have h (s : ℝ) : ((1 + s) ^ 4 + (-1 + s) ^ 4) / 2 = s ^ 4 + 6 * s ^ 2 + 1 := by ring
    simp_rw [h, Finset.expect_add_distrib, ← Finset.mul_expect,
      mean_signedCount_sq, ih, Fintype.expect_one]
    ring

/-- The expected absolute signed count is at least `sqrt (n / 3)`. -/
public theorem mean_abs_signedCount_ge {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((n : ℝ) / 3) ≤ 𝔼 σ : Fin n → Bool, |signedCount σ| := by
  let m₁ : ℝ := 𝔼 σ : Fin n → Bool, |signedCount σ|
  let m₃ : ℝ := 𝔼 σ : Fin n → Bool, |signedCount σ| ^ 3
  have hm₁ : 0 ≤ m₁ := Finset.expect_nonneg fun _ _ => abs_nonneg _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) ^ 2 ≤ m₁ * m₃ := by
    let f : (Fin n → Bool) → ℝ := fun σ => Real.sqrt |signedCount σ|
    let g : (Fin n → Bool) → ℝ := fun σ => Real.sqrt |signedCount σ| * |signedCount σ|
    have hf σ : f σ ^ 2 = |signedCount σ| := Real.sq_sqrt (abs_nonneg _)
    have hg σ : g σ ^ 2 = |signedCount σ| ^ 3 := by
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    have hfg σ : f σ * g σ = signedCount σ ^ 2 := by
      dsimp [f, g]
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (abs_nonneg _), ← pow_two, sq_abs]
    have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f g
    simpa only [hfg, hf, hg, mean_signedCount_sq] using h
  have h₃ : m₃ ^ 2 ≤ (n : ℝ) * (3 * (n : ℝ) ^ 2) := by
    have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : Fin n → Bool => |signedCount σ|) (fun σ => signedCount σ ^ 2)
    have hmul (σ : Fin n → Bool) :
        |signedCount σ| * signedCount σ ^ 2 = |signedCount σ| ^ 3 := by
      rw [← sq_abs (signedCount σ)]
      ring
    have hsquare (σ : Fin n → Bool) : (signedCount σ ^ 2) ^ 2 = signedCount σ ^ 4 := by ring
    simp only [hmul, sq_abs, hsquare, mean_signedCount_sq, mean_signedCount_fourth] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hn'.le)
  have hpower : (n : ℝ) ^ 4 ≤ m₁ ^ 2 * ((n : ℝ) * (3 * (n : ℝ) ^ 2)) := calc
    _ = ((n : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (m₁ * m₃) ^ 2 := by gcongr
    _ = m₁ ^ 2 * m₃ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
  have hcancel : (n : ℝ) ≤ 3 * m₁ ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hn' 3)).mp
    convert hpower using 1 <;> ring
  apply le_of_sq_le_sq _ hm₁
  rw [Real.sq_sqrt (by positivity)]
  linarith only [hcancel]

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
