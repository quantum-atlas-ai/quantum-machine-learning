module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedScoreComplexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A constant one-sided tail for arbitrary weighted fair signs

The event probability is the exact indicator average over the finite sign
space. Both moment comparisons and the symmetry split use the same random
variable. In particular a fixed fused predictor with positive label
amplitudes can use this bound on each deterministic input record.

-/

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Paley--Zygmund on the square followed by an actual sign-reversing bijection gives
one twenty-fourth of the mass above the positive root-mean-square threshold. -/
public theorem symmetric_fourth_positive_tail {I : Type*} [Fintype I] [Nonempty I]
    (g : I → ℝ) (e : I ≃ I) (odd : ∀ i, g (e i) = -g i) {V : ℝ} (hV : 0 < V)
    (h2 : (𝔼 i, (g i)^2) = V) (h4 : (𝔼 i, (g i)^4) ≤ 3*V^2) :
    (1:ℝ)/24 ≤ 𝔼 i, if Real.sqrt (V/2) ≤ g i then (1:ℝ) else 0 := by
  classical
  let a := Real.sqrt (V/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have has : a^2 = V/2 := Real.sq_sqrt (by positivity)
  let B (i : I) : ℝ := if V/2 ≤ g i ^ 2 then 1 else 0
  let J (i : I) : ℝ := if a ≤ g i then 1 else 0
  let K (i : I) : ℝ := if a ≤ -g i then 1 else 0
  have below (i : I) : g i ^ 2 ≤ B i*(g i)^2 + V/2 := by
    by_cases h : V/2 ≤ (g i)^2
    · simp [B,h]
      positivity
    · simpa [B,h] using (lt_of_not_ge h).le
  have hmean := Finset.expect_le_expect (s := Finset.univ) fun i _ => below i
  rw [h2, Finset.expect_add_distrib, Fintype.expect_const] at hmean
  have hhalf : V/2 ≤ 𝔼 i, B i*(g i)^2 := by linarith
  have hbsq (i : I) : (B i)^2 = B i := by by_cases h : V/2 ≤ (g i)^2 <;> simp [B,h]
  have hB : 0 ≤ 𝔼 i, B i := Finset.expect_nonneg fun i _ => by dsimp [B]; split <;> norm_num
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ B (fun i => g i ^ 2)
  simp only [hbsq, ← pow_mul, Nat.reduceMul] at hcs
  have ht : (V/2)^2 ≤ (𝔼 i, B i) * (3*V^2) :=
    ((sq_le_sq₀ (by positivity) (by linarith)).mpr hhalf).trans
      (hcs.trans (mul_le_mul_of_nonneg_left h4 hB))
  have h12 : (1:ℝ)/12 ≤ 𝔼 i, B i := by
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hV)).mp
    nlinarith only [ht]
  have splitJ (i : I) : B i = J i + K i := by
    by_cases h : a ≤ g i
    · have h' : ¬ a ≤ -g i := by linarith
      have above := (sq_le_sq₀ ha.le (ha.le.trans h)).mpr h
      rw [has] at above
      simp [B,J,K,h,h',above]
    · by_cases h' : a ≤ -g i
      · have above := (sq_le_sq₀ ha.le (ha.le.trans h')).mpr h'
        rw [has,neg_sq] at above
        simp [B,J,K,h,h',above]
      · have ha' : |g i| < a := abs_lt.mpr ⟨by linarith,lt_of_not_ge h⟩
        have ht' := (sq_lt_sq₀ (abs_nonneg (g i)) ha.le).mpr ha'
        rw [sq_abs,has] at ht'
        simp [B,J,K,h,h',not_le_of_gt ht']
  have even : (𝔼 i, J i) = 𝔼 i, K i :=
    Fintype.expect_equiv e _ _ (fun i => by simp [J,K,odd])
  simp_rw [splitJ] at h12
  rw [Finset.expect_add_distrib, ← even] at h12
  change 1/24 ≤ 𝔼 i, J i
  linarith

/-- The fourth moment of a signed linear form is at most three times its squared energy. -/
public theorem weighted_sign_fourth {n : ℕ} (w : Fin n → ℝ) :
    (𝔼 σ : Fin n → Bool, (∑ i, fairSign (σ i) * w i)^4) ≤ 3*(∑ i, (w i)^2)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let X (τ : Fin n → Bool) := ∑ i : Fin n, fairSign (τ i)*w i.succ
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    have mean (f : (Fin (n+1) → Bool) → ℝ) :
        (𝔼 σ, f σ) = 𝔼 τ : Fin n → Bool, (f (Fin.cons true τ) + f (Fin.cons false τ))/2 := by
      rw [(Fintype.expect_equiv e (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm,
        ← Finset.univ_product_univ, Finset.expect_product]
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      simp only [Fintype.card_bool, Nat.cast_ofNat, ← Finset.expect_add_distrib, ← Finset.expect_div]
    have pos (τ : Fin n → Bool) : (∑ i, fairSign ((Fin.cons true τ : Fin (n+1) → Bool) i)*w i) =
        w 0 + X τ := by rw [Fin.sum_univ_succ]; simp [X,fairSign]
    have neg (τ : Fin n → Bool) : (∑ i, fairSign ((Fin.cons false τ : Fin (n+1) → Bool) i)*w i) =
        -w 0 + X τ := by rw [Fin.sum_univ_succ]; simp [X,fairSign]
    have moment (τ : Fin n → Bool) : ((w 0 + X τ)^4 + (-w 0 + X τ)^4)/2 =
        (w 0)^4 + (6*(w 0)^2) * (X τ)^2 + (X τ)^4 := by ring
    have h2 := signed_sum_norm_second_moment (fun i : Fin n => w i.succ)
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h2
    change (𝔼 τ, (X τ)^2) = _ at h2
    have h4 := ih fun i => w i.succ
    change (𝔼 τ, (X τ)^4) ≤ _ at h4
    rw [mean]
    simp only [pos,neg,moment, Finset.expect_add_distrib, ← Finset.mul_expect,
      Fintype.expect_const, h2]
    rw [Fin.sum_univ_succ]
    nlinarith only [h4, sq_nonneg ((w 0)^2)]

/-- All real weights, including the constant-one weights, give a positive one-sided event
with probability at least 1/24 as soon as their total squared length is positive. -/
public theorem weighted_sign_positive_tail {n : ℕ} (w : Fin n → ℝ) (h : 0 < ∑ i, (w i)^2) :
    (1:ℝ)/24 ≤ 𝔼 σ : Fin n → Bool, if Real.sqrt ((∑ i, (w i)^2)/2) ≤
      ∑ i, fairSign (σ i)*w i then (1:ℝ) else 0 := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrRight fun _ => Equiv.boolNot
  apply symmetric_fourth_positive_tail _ e _ h _ (weighted_sign_fourth w)
  · intro σ
    simp [e,Equiv.piCongrRight,Equiv.boolNot,fairSign_not, Finset.sum_neg_distrib]
  · simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs] using signed_sum_norm_second_moment w

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
