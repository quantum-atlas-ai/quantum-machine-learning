module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Empirical signed complexity on a deterministic sample

The expectation is the uniform finite expectation over all Boolean sign
words. The supremum is taken separately for every sign word, so the bound
allows every parameter of the score class to vary jointly.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

open scoped BigOperators RealInnerProductSpace

/-- Boolean representation of a fair sign. -/
@[expose] public noncomputable def fairSign (b : Bool) : ℝ := if b then 1 else -1

/-- Empirical signed Rademacher complexity of a real score set on a fixed sample. -/
@[expose] public noncomputable def empiricalSignedComplexity {X : Type*} {n : ℕ}
    (scores : Set (X → ℝ)) (x : Fin n → X) : ℝ :=
  (𝔼 σ : Fin n → Bool, sSup ((fun f => ∑ i, fairSign (σ i) * f (x i)) '' scores)) / n

/-- The expectation in the empirical complexity is the average over exactly
\(2^n\) equally likely sign vectors. -/
public theorem empiricalSignedComplexity_eq_uniform_sum {X : Type*} {n : ℕ}
    (scores : Set (X → ℝ)) (x : Fin n → X) :
    empiricalSignedComplexity scores x =
      ((∑ σ : Fin n → Bool, sSup ((fun f => ∑ i, fairSign (σ i) * f (x i)) '' scores)) /
        (2 : ℝ) ^ n) / n := by
  rw [empiricalSignedComplexity, Fintype.expect_eq_sum_div_card]
  simp

/-- Complementing a bit negates its sign. -/
public theorem fairSign_not (b : Bool) : fairSign (!b) = -fairSign b := by
  cases b <;> norm_num [fairSign]

/-- A sign has squared magnitude one. -/
theorem fairSign_sq (b : Bool) : fairSign b ^ 2 = 1 := by
  cases b <;> norm_num [fairSign]

/-- Distinct coordinates of a uniform sign word have zero correlation. -/
public theorem fairSign_correlation {n : ℕ} (i j : Fin n) :
    (𝔼 σ : Fin n → Bool, fairSign (σ i) * fairSign (σ j)) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp [← pow_two, fairSign_sq]
  · simp only [ite_eq_right hij]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrRight
      (fun k => if k = i then Equiv.boolNot else Equiv.refl Bool)
    have hei (σ : Fin n → Bool) : e σ i = !(σ i) := by
      simp [e, Equiv.piCongrRight, Equiv.boolNot]
    have hej (σ : Fin n → Bool) : e σ j = σ j := by
      simp [e, Equiv.piCongrRight, show j ≠ i from fun h => hij h.symm]
    have h := Fintype.expect_equiv e
      (fun σ => fairSign (σ i) * fairSign (σ j))
      (fun σ => -(fairSign (σ i) * fairSign (σ j))) (by
        intro σ
        simp [hei, hej, fairSign_not])
    simp only [Finset.expect, Finset.sum_neg_distrib, smul_neg] at h ⊢
    linarith

/-- A finite expectation commutes with an additional finite sum. -/
theorem expect_sum_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (𝔼 i, ∑ j, f i j) = ∑ j, 𝔼 i, f i j := by
  simp only [Finset.expect, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- The second moment of the signed Hilbert-space sum is the sum of the
squared lengths of the vectors, with no assumption about their geometry. -/
public theorem signed_sum_norm_second_moment {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (v : Fin n → H) :
    (𝔼 σ : Fin n → Bool, ‖∑ i, fairSign (σ i) • v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [expect_sum_swap]
  apply Finset.sum_congr rfl
  intro i _
  rw [expect_sum_swap]
  simp_rw [← mul_assoc, ← Finset.expect_mul, fairSign_correlation]
  simp

/-- The mean length of a signed Hilbert-space sum is bounded by the root
of its second moment. -/
theorem mean_signed_sum_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (v : Fin n → H) :
    (𝔼 σ : Fin n → Bool, ‖∑ i, fairSign (σ i) • v i‖) ≤
      Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun σ : Fin n → Bool => ‖∑ i, fairSign (σ i) • v i‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_one, signed_sum_norm_second_moment] at h
  have hnonneg : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt hnonneg).symm) (Real.sqrt_nonneg _)

/-- Bounded Hilbert coefficients and bounded sample features give a
width-independent empirical signed complexity bound for the same score set. -/
public theorem empiricalSignedComplexity_le_of_feature {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) (scores : Set (X → ℝ))
    (hne : scores.Nonempty) (x : Fin n → X) (v : Fin n → H) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hv : ∀ i, ‖v i‖ ≤ C)
    (hrep : ∀ f ∈ scores, ∃ w : H, ‖w‖ ≤ A ∧ ∀ i, f (x i) = ⟪v i, w⟫) :
    empiricalSignedComplexity scores x ≤ A * C / Real.sqrt n := by
  classical
  have hσ (σ : Fin n → Bool) :
      sSup ((fun f => ∑ i, fairSign (σ i) * f (x i)) '' scores) ≤
        A * ‖∑ i, fairSign (σ i) • v i‖ := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨w, hw, h⟩ := hrep f hf
    simp_rw [h]
    rw [← show ⟪∑ i, fairSign (σ i) • v i, w⟫ =
        ∑ i, fairSign (σ i) * ⟪v i, w⟫ by simp [sum_inner, real_inner_smul_left]]
    exact (real_inner_le_norm _ _).trans
      (by
        rw [mul_comm A]
        exact mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hsum : (∑ i, ‖v i‖ ^ 2) ≤ (n : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, C ^ 2 := Finset.sum_le_sum (fun i _ => by gcongr; exact hv i)
      _ = _ := by simp [nsmul_eq_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hroot : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 hn'
  calc
    empiricalSignedComplexity scores x ≤
        (𝔼 σ : Fin n → Bool, A * ‖∑ i, fairSign (σ i) • v i‖) / n := by
      exact div_le_div_of_nonneg_right (Finset.expect_le_expect (fun σ _ => hσ σ)) hn'.le
    _ ≤ A * (Real.sqrt n * C) / n := by
      rw [← Finset.mul_expect]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((mean_signed_sum_norm_le v).trans ?_) hA) hn'.le
      rw [← Real.sqrt_sq hC, ← Real.sqrt_mul hn'.le]
      exact Real.sqrt_le_sqrt hsum
    _ = A * C / Real.sqrt n := by
      apply (div_eq_div_iff hn'.ne' hroot.ne').2
      calc
        _ = A * C * Real.sqrt n ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hn'.le]

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
