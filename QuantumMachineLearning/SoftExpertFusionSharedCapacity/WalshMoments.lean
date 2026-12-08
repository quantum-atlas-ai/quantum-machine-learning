module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedScoreComplexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments for every finite real Walsh coefficient array

A frequency is a Boolean inclusion mask. The score is the sum of the actual
products over that mask on one common sign word. Parseval and a fourth-moment
bound follow by splitting the coefficients at the first bit.

-/

set_option warningAsError true

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- An argument word or a Walsh frequency mask. -/
public abbrev Word (n : ℕ) := Fin n → Bool

/-- Degree of one square-free parameter character. -/
@[expose] public def maskSize {n : ℕ} (a : Word n) : ℕ := ∑ i, if a i then 1 else 0

/-- Walsh character evaluated on the actual common parameter signs. -/
@[expose] public noncomputable def maskChar {n : ℕ} (a s : Word n) : ℝ :=
  ∏ i, if a i then fairSign (s i) else 1

/-- Arbitrary mixed-degree Walsh polynomial, with its true signs coupled across all terms. -/
@[expose] public noncomputable def walshScore {n : ℕ} (c : Word n → ℝ) (s : Word n) : ℝ :=
  ∑ a, c a * maskChar a s

/-- Sum of coefficient squares, weighted exponentially by the character degree. -/
@[expose] public noncomputable def coeffEnergy {n : ℕ} (q : ℝ) (c : Word n → ℝ) : ℝ :=
  ∑ a, q ^ maskSize a * (c a)^2

/-- Slicing a sum over words enumerates both values of the first bit. -/
private theorem sum_first {n : ℕ} (f : Word (n+1) → ℝ) :
    ∑ s, f s = (∑ τ : Word n, f (Fin.cons false τ)) + ∑ τ : Word n, f (Fin.cons true τ) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f, Fintype.sum_prod_type]
  simp [add_comm]
  rfl

/-- Split data signs and move their two-point average inside the remaining expectation. -/
private theorem mean_first {n : ℕ} (f : Word (n+1) → ℝ) :
    (𝔼 s, f s) = 𝔼 τ : Word n, (f (Fin.cons true τ) + f (Fin.cons false τ))/2 := by
  rw [Fintype.expect_eq_sum_div_card, sum_first, Fintype.expect_eq_sum_div_card,
    ← Finset.sum_div, Finset.sum_add_distrib]
  simp [pow_succ]
  ring

/-- The head bit either contributes the corresponding parameter sign or the unit. -/
private theorem score_first {n : ℕ} (c : Word (n+1) → ℝ) (b : Bool) (s : Word n) :
    walshScore c (Fin.cons b s) =
      walshScore (fun a => c (Fin.cons false a)) s +
        fairSign b * walshScore (fun a => c (Fin.cons true a)) s := by
  unfold walshScore
  rw [sum_first, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    simp [maskChar, Fin.prod_univ_succ]
  · apply Finset.sum_congr rfl
    intro a _
    simp [maskChar, Fin.prod_univ_succ]
    ring

/-- Coefficient energy satisfies the same two-block recursion with a factor q on the active bit. -/
private theorem energy_first {n : ℕ} (q : ℝ) (c : Word (n+1) → ℝ) :
    coeffEnergy q c = coeffEnergy q (fun a => c (Fin.cons false a)) +
      q * coeffEnergy q (fun a => c (Fin.cons true a)) := by
  have head (b : Bool) (a : Word n) :
      maskSize (Fin.cons b a) = (if b then 1 else 0) + maskSize a := by
    unfold maskSize
    rw [Fin.sum_univ_succ]
    rfl
  unfold coeffEnergy
  rw [sum_first, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    simp [head]
  · apply Finset.sum_congr rfl
    intro a _
    simp [head, pow_add]
    ring

/-- Exact second moment and degree-weighted fourth moment of every mixed-order Walsh polynomial. -/
public theorem walsh_moments (n : ℕ) (c : Word n → ℝ) :
    (𝔼 s, (walshScore c s)^2) = coeffEnergy 1 c ∧
    (𝔼 s, (walshScore c s)^4) ≤ (coeffEnergy 3 c)^2 := by
  induction n with
  | zero =>
    simp [walshScore, maskChar, coeffEnergy, maskSize]
    ring_nf
    exact le_rfl
  | succ n ih =>
    let lo : Word n → ℝ := fun a => c (Fin.cons false a)
    let hi : Word n → ℝ := fun a => c (Fin.cons true a)
    let A := walshScore lo
    let B := walshScore hi
    obtain ⟨hA2, hA4⟩ := ih lo
    obtain ⟨hB2, hB4⟩ := ih hi
    have hsq (s : Word n) : ((A s + B s)^2 + (A s - B s)^2)/2 = (A s)^2 + (B s)^2 := by ring
    have hfour (s : Word n) : ((A s + B s)^4 + (A s - B s)^4)/2 =
        (A s)^4 + 6*((A s)^2*(B s)^2) + (B s)^4 := by ring
    have hgate (s : Word n) :
        walshScore c (Fin.cons true s) = A s + B s ∧
        walshScore c (Fin.cons false s) = A s - B s := by
      simp [score_first, fairSign, A, B, lo, hi, sub_eq_add_neg]
    constructor
    · rw [mean_first, energy_first]
      simp only [(hgate _).1, (hgate _).2, hsq, Finset.expect_add_distrib]
      simp only [A, B, hA2, hB2, one_mul]
      rfl
    · have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
          (fun s : Word n => (A s)^2) (fun s => (B s)^2)
      have hcross : (𝔼 s, (A s)^2*(B s)^2) ≤ coeffEnergy 3 lo * coeffEnergy 3 hi := by
        apply (sq_le_sq₀ (Finset.expect_nonneg fun _ _ => by positivity)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ coeffEnergy 3 lo)
            (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ coeffEnergy 3 hi))).mp
        apply hcs.trans
        simp only [← pow_mul, Nat.reduceMul, mul_pow]
        exact mul_le_mul hA4 hB4 (Finset.expect_nonneg fun _ _ => by positivity) (sq_nonneg _)
      rw [mean_first, energy_first]
      simp only [(hgate _).1, (hgate _).2, hfour, Finset.expect_add_distrib, ← Finset.mul_expect]
      change _ ≤ (coeffEnergy 3 lo + 3*coeffEnergy 3 hi)^2
      dsimp only [A, B] at *
      nlinarith only [hA4, hB4, hcross, sq_nonneg (coeffEnergy 3 hi)]

/-- For a class of order at most k, the fourth moment is at most 3^(2k) times squared energy. -/
public theorem walsh_fourth_le (n k : ℕ) (c : Word n → ℝ)
    (hk : ∀ a, c a ≠ 0 → maskSize a ≤ k) :
    (𝔼 s, (walshScore c s)^4) ≤ ((3:ℝ)^k * ∑ a, (c a)^2)^2 := by
  apply (walsh_moments n c).2.trans
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ coeffEnergy 3 c)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : c a = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hk a hz)) (sq_nonneg _)

/-- Any finite real variable with a fourth-moment upper bound has a corresponding
first-absolute-moment lower bound. This statement keeps the zero-energy case. -/
public theorem absolute_moment_lower {ι : Type*} [Fintype ι] (g : ι → ℝ)
    {V C : ℝ} (hV : 0 ≤ V) (hC : 0 < C)
    (h2 : (𝔼 i, (g i)^2) = V) (h4 : (𝔼 i, (g i)^4) ≤ (C*V)^2) :
    Real.sqrt V / C ≤ 𝔼 i, |g i| := by
  let m₁ : ℝ := 𝔼 i, |g i|
  let m₃ : ℝ := 𝔼 i, |g i|^3
  have hm₁ : 0 ≤ m₁ := Finset.expect_nonneg fun _ _ => abs_nonneg _
  rcases hV.eq_or_lt with hv | hv
  · simpa [← hv] using hm₁
  have h₁ : V^2 ≤ m₁*m₃ := by
    let f (i : ι) := Real.sqrt |g i|
    let h (i : ι) := Real.sqrt |g i| * |g i|
    have hf i : f i ^ 2 = |g i| := Real.sq_sqrt (abs_nonneg _)
    have hh i : h i ^ 2 = |g i|^3 := by
      simp only [h, mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    have hfh i : f i * h i = g i ^ 2 := by
      dsimp [f,h]
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (abs_nonneg _), ← pow_two, sq_abs]
    simpa only [hfh, hf, hh, h2] using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f h
  have h₃ : m₃^2 ≤ V*(C*V)^2 := by
    have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun i => |g i|)
      (fun i => g i ^ 2)
    have hmul i : |g i| * (g i)^2 = |g i|^3 := by rw [← sq_abs (g i)]; ring
    simp only [hmul, sq_abs, ← pow_mul, Nat.reduceMul, h2] at h
    exact h.trans (mul_le_mul_of_nonneg_left h4 hv.le)
  have hpow : V^4 ≤ m₁^2 * (V * (C*V)^2) := calc
    V^4 = (V^2)^2 := by ring
    _ ≤ (m₁*m₃)^2 := (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans h₁)).mpr h₁
    _ = m₁^2*m₃^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
  have hcancel : V ≤ (m₁*C)^2 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hv 3)).mp
    convert hpow using 1 <;> ring
  apply (div_le_iff₀ hC).mpr
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hm₁ hC.le)).mp
  rwa [Real.sq_sqrt hv.le]

/-- Every actual common-sign polynomial of order at most k retains a fixed fraction
of its coefficient Euclidean norm after averaging the absolute score. -/
public theorem walsh_absolute_lower (n k : ℕ) (c : Word n → ℝ)
    (hk : ∀ a, c a ≠ 0 → maskSize a ≤ k) :
    Real.sqrt (∑ a, (c a)^2) / (3:ℝ)^k ≤ 𝔼 s, |walshScore c s| := by
  apply absolute_moment_lower (walshScore c) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_pos (by norm_num) k)
  · simpa [coeffEnergy] using (walsh_moments n c).1
  · exact walsh_fourth_le n k c hk

/-- A bit mask encodes the set of factors appearing in its monomial. -/
private def maskSet (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun a := Finset.univ.filter fun i => a i = true
  invFun e i := decide (i ∈ e)
  left_inv a := by funext i; simp
  right_inv e := by ext i; simp

/-- The moment estimate also applies verbatim to the list of actual distinct hyperedges. -/
public theorem sparse_absolute_lower (n k : ℕ) (E : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (hk : ∀ e ∈ E, e.card ≤ k) :
    Real.sqrt (∑ e ∈ E, (z e)^2) / (3:ℝ)^k ≤
    𝔼 s : Word n, |∑ e ∈ E, z e * ∏ i ∈ e, fairSign (s i)| := by
  classical
  let c (a : Word n) := if maskSet n a ∈ E then z (maskSet n a) else 0
  have mh (a : Word n) : maskSize a = (maskSet n a).card := by
    simp [maskSize, maskSet]
  have ha (a : Word n) (h : c a ≠ 0) : maskSize a ≤ k := by
    rw [mh]
    apply hk
    by_contra hn
    simp [c, hn] at h
  have hsq : (∑ a, (c a)^2) = ∑ e ∈ E, (z e)^2 := by
    rw [← Equiv.sum_comp (maskSet n).symm (fun a => (c a)^2)]
    simp [c, Finset.sum_ite_mem]
  have he (s : Word n) : walshScore c s = ∑ e ∈ E, z e * ∏ i ∈ e, fairSign (s i) := by
    unfold walshScore
    rw [← Equiv.sum_comp (maskSet n).symm]
    simp [c, maskSet, maskChar, ite_mul, Finset.prod_ite_mem, Finset.sum_ite_mem]
  simpa only [hsq, he] using walsh_absolute_lower n k c ha

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
