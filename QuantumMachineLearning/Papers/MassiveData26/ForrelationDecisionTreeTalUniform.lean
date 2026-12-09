module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreeTalPartition
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Uniform higher-level Fourier growth for randomized decision trees

The deterministic inequality bounds every seed. Its mass-dependent
profile is bounded uniformly before taking the seed average.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped Classical

noncomputable section
@[expose] public section

private theorem tal_profile_le_shifted_at_one {m l : ℕ} (hm : 0 < m) (hl : l ≤ m)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * forrelationTalLogProduct m l 0 q ≤ forrelationTalLogProduct m l 1 1 := by
  have hP := forrelation_tal_log_product_nonneg m l 1 1
  by_cases ht : q ≤ 1 / (m : ℝ)
  · exact (forrelation_tal_log_small_mass_le hm hl zero_lt_one le_rfl hq ht).trans
      (mul_le_of_le_one_left hP (by
        apply (div_le_one (by positivity)).mpr
        exact_mod_cast (show 1 ≤ m from hm)))
  · exact (mul_le_mul_of_nonneg_left (forrelation_tal_log_large_mass_le hm zero_lt_one
      (le_of_not_ge ht)) hq).trans (mul_le_of_le_one_left hP hq')

private theorem tal_log_at_one_le {m l : ℕ} (hm : 0 < m) :
    forrelationTalLogProduct m l 1 1 ≤
      Real.sqrt (l.factorial : ℝ) * Real.sqrt (1 + Real.log m) ^ l := by
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))
  unfold forrelationTalLogProduct
  calc
    _ ≤ ∏ i ∈ Finset.range l, Real.sqrt ((i + 1 : ℕ) : ℝ) * Real.sqrt (1 + Real.log m) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => ?_)
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      simp only [forrelationTalLog, Real.log_one, sub_zero, Nat.cast_add, Nat.cast_one]
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith only [hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.sqrt_prod]
      · rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
      · exact fun _ _ => Nat.cast_nonneg _

private theorem tal_uniform_weight_of_profile {m r d l : ℕ}
    (A : RandDecisionTree (Fin m) r d) (hl : 0 < l) (hlm : l ≤ m) (B : ℝ) (hB : 0 ≤ B)
    (hprofile : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      q * forrelationTalLogProduct m l 0 q ≤ Real.sqrt (l.factorial : ℝ) * B) :
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) A.acceptProb l ≤
      (45 * Real.sqrt (d : ℝ)) ^ l * B := by
  by_cases hd : l ≤ d
  · let U := uniformLaw (Fin m → Bool)
    let M := (45 : ℝ) ^ l * Real.sqrt (d.choose l)
    let P := Real.sqrt (l.factorial : ℝ) * B
    have hcoeff (S : Finset (Fin m)) :
        forrelationFourierCoefficient (fun _ => 0) (fun _ => by simp) A.acceptProb S =
          ∑ s, A.weight s * forrelationUniformCoefficient (forrelationSeedAccept A s) S := by
      simp only [forrelationUniformCoefficient, forrelation_uniform_coeff_expect, RandDecisionTree.acceptProb,
        FinDist.expect, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by
        unfold forrelationSeedAccept
        ring
    have hseed (s : Fin r) :
        forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedAccept A s) l ≤ M * P := by
      let q := U.expect (forrelationSeedAccept A s)
      have hq : 0 ≤ q := by
        unfold q FinDist.expect
        apply Finset.sum_nonneg
        intro x _
        apply mul_nonneg (U.nonneg x)
        unfold forrelationSeedAccept
        split_ifs <;> norm_num
      have hq' : q ≤ 1 := by
        calc
          q ≤ U.expect (fun _ => 1) := by
            unfold q FinDist.expect
            apply Finset.sum_le_sum
            intro x _
            apply mul_le_mul_of_nonneg_left _ (U.nonneg x)
            unfold forrelationSeedAccept
            split_ifs <;> norm_num
          _ = 1 := FinDist.expect_const U _
      calc
        _ ≤ M * q * forrelationTalLogProduct m l 0 q := forrelation_seed_tal_fourier_weight_le A s hl hlm hd
        _ = M * (q * forrelationTalLogProduct m l 0 q) := mul_assoc ..
        _ ≤ M * P := mul_le_mul_of_nonneg_left
          (hprofile q hq hq') (by positivity)
    have hbinom : ((d.choose l : ℕ) : ℝ) * (l.factorial : ℝ) ≤ (d : ℝ) ^ l := by
      have h : d.choose l * l.factorial ≤ d ^ l := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow _ _
      exact_mod_cast h
    calc
      _ ≤ ∑ s, A.weight s * forrelationFourierWeight (fun _ => 0) (fun _ => by simp)
          (forrelationSeedAccept A s) l := by
        unfold forrelationFourierWeight
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro S _
        rw [hcoeff]
        refine (Finset.abs_sum_le_sum_abs ..).trans ?_
        simp only [forrelationUniformCoefficient, abs_mul, abs_of_nonneg (A.weight_nonneg _), le_refl]
      _ ≤ ∑ s, A.weight s * (M * P) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hseed s) (A.weight_nonneg s)
      _ = M * P := by rw [← Finset.sum_mul, A.weight_sum, one_mul]
      _ ≤ _ := by
        unfold M P
        have hs := Real.sqrt_le_sqrt hbinom
        have hp : Real.sqrt ((d : ℝ) ^ l) = Real.sqrt (d : ℝ) ^ l := by
          simpa only [Finset.prod_const, Finset.card_range] using
            Real.sqrt_prod (Finset.range l) (x := fun _ => (d : ℝ)) (fun _ _ => by positivity)
        rw [Real.sqrt_mul (by positivity), hp] at hs
        calc
          _ = ((45 : ℝ) ^ l * B) * (Real.sqrt (d.choose l) * Real.sqrt (l.factorial : ℝ)) := by ring
          _ ≤ ((45 : ℝ) ^ l * B) * Real.sqrt (d : ℝ) ^ l :=
            mul_le_mul_of_nonneg_left hs (by positivity)
          _ = _ := by rw [mul_pow]; ring
  · rw [forrelation_uniform_fourier_weight_eq_zero_of_depth_lt A (Nat.lt_of_not_ge hd)]
    positivity

private theorem tal_reference_log_product_le {m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    forrelationTalLogProduct m l 0 (Real.exp (-3)) ≤
      Real.sqrt (l.factorial : ℝ) * (2 * Real.sqrt (4 + Real.log m) ^ (l - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [forrelation_tal_log_product_succ]
  have hfirst : Real.sqrt (1 - Real.log (Real.exp (-3))) = 2 := by norm_num
  rw [hfirst, Nat.succ_sub_one]
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))
  have htail :
      forrelationTalLogProduct m n 1 (Real.exp (-3)) ≤
        Real.sqrt ((n + 1).factorial : ℝ) * Real.sqrt (4 + Real.log m) ^ n := by
    unfold forrelationTalLogProduct
    calc
      _ ≤ ∏ i ∈ Finset.range n, Real.sqrt ((i + 2 : ℕ) : ℝ) * Real.sqrt (4 + Real.log m) := by
        refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => ?_)
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        simp only [forrelationTalLog, Real.log_exp, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        nlinarith only [Nat.cast_nonneg (α := ℝ) i, hlog]
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.sqrt_prod]
        · have he : (∏ i ∈ Finset.range n, (i + 2 : ℕ)) = (n + 1).factorial := by
            rw [Nat.factorial_eq_prod_range_add_one, Finset.prod_range_succ']
            simp
          rw [← Nat.cast_prod, he]
        · exact fun _ _ => Nat.cast_nonneg _
  calc
    _ ≤ 2 * (Real.sqrt ((n + 1).factorial : ℝ) * Real.sqrt (4 + Real.log m) ^ n) :=
      mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = _ := by ring

/-- A dimension-independent first logarithmic factor gives one fewer
logarithm in the uniform weight, as in Bansal–Sinha Theorem 3.3. -/
theorem forrelation_tal_randomized_fourier_weight_log_le {m r d l : ℕ} (hm : 0 < m)
    (A : RandDecisionTree (Fin m) r d) (hl : 0 < l) (hlm : l ≤ m) :
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) A.acceptProb l ≤
      (45 * Real.sqrt (d : ℝ)) ^ l * (2 * Real.sqrt (4 + Real.log m) ^ (l - 1)) :=
  tal_uniform_weight_of_profile A hl hlm _ (by positivity) fun _ hq hq' =>
    (forrelation_tal_mass_profile_le_reference hm hlm hq hq').trans (tal_reference_log_product_le hm hl)

/-- A compact uniform level bound for randomized trees and restrictions. -/
theorem forrelation_tal_randomized_fourier_weight_le {m r d l : ℕ} (hm : 0 < m)
    (A : RandDecisionTree (Fin m) r d) (hl : 0 < l) (hlm : l ≤ m) :
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) A.acceptProb l ≤
      (45 * Real.sqrt ((d : ℝ) * (1 + Real.log m))) ^ l := by
  have h := tal_uniform_weight_of_profile A hl hlm (Real.sqrt (1 + Real.log m) ^ l) (by positivity)
    (fun _ hq hq' => (tal_profile_le_shifted_at_one hm hlm hq hq').trans (tal_log_at_one_le hm))
  rw [Real.sqrt_mul (by positivity), ← mul_assoc, mul_pow]
  exact h

private theorem tal_weight_bound_of_dimension {m r d l : ℕ} (A : RandDecisionTree (Fin m) r d)
    {W : ℝ} (hW : 0 ≤ W)
    (h : l ≤ m → forrelationFourierWeight (fun _ => 0) (fun _ => by simp) A.acceptProb l ≤ W) :
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) A.acceptProb l ≤ W := by
  by_cases hlm : l ≤ m
  · exact h hlm
  · have he : Finset.univ.filter (fun S : Finset (Fin m) => S.card = l) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hs
      have hc := Finset.card_le_univ S
      rw [Fintype.card_fin] at hc
      exact hlm ((Finset.mem_filter.mp hs).2 ▸ hc)
    unfold forrelationFourierWeight
    rw [he, Finset.sum_empty]
    exact hW

/-- An actual numbered Walsh Forrelation solver obeys the interpolation
bound with explicit depth-dependent Fourier weights. -/
theorem forrelation_walsh_tree_promise_tal_depth_bound {n k r d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (ε : ℝ) (hε : 0 ≤ ε)
    (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r d)
    (hsolve : ∀ x ∈ forrelationOraclePromise n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹,
      1 - ε ≤ A.correctProb (forrelationOracleLabel n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹) x) :
    let δ := ((32 : ℝ) ^ (k + 1))⁻¹
    6 * δ - 4 / (δ ^ 2 * ((2 ^ n : ℕ) : ℝ)) - 2 * ε ≤
      ∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor (2 ^ n) k l *
        (180 * Real.sqrt ((d : ℝ) * (1 + Real.log (((k + 1) * 2 ^ n : ℕ) : ℝ)))) ^ l := by
  let m := (k + 1) * 2 ^ n
  let B := Real.sqrt ((d : ℝ) * (1 + Real.log (m : ℝ)))
  have hm : 0 < m := by unfold m; positivity
  let W (l : ℕ) : ℝ := (45 * B) ^ l
  have hW (l : ℕ) (hl : l ∈ Finset.Icc (k + 1) ((k + 1) * k))
      (T : RandDecisionTree (Fin m) r d) :
      forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤ W l := by
    apply tal_weight_bound_of_dimension T (by unfold W; positivity)
    intro hlm
    have hl' : 0 < l := (by omega : 0 < k + 1).trans_le (Finset.mem_Icc.mp hl).1
    exact forrelation_tal_randomized_fourier_weight_le hm T hl' hlm
  have h := forrelation_walsh_tree_promise_requires_fourier_weight hn hk ε hε A W hsolve hW
  dsimp only at h ⊢
  have he (l : ℕ) : 4 ^ l * W l = (180 * B) ^ l := by unfold W; rw [← mul_pow]; ring
  simp only [he] at h
  exact h

/-- The numbered Walsh interpolation bound with the degree-minus-one
logarithmic power of Bansal–Sinha Theorem 3.3. -/
theorem forrelation_walsh_tree_promise_tal_log_bound {n k r d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (ε : ℝ) (hε : 0 ≤ ε)
    (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r d)
    (hsolve : ∀ x ∈ forrelationOraclePromise n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹,
      1 - ε ≤ A.correctProb (forrelationOracleLabel n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹) x) :
    let δ := ((32 : ℝ) ^ (k + 1))⁻¹
    let H := Real.sqrt (4 + Real.log (((k + 1) * 2 ^ n : ℕ) : ℝ))
    6 * δ - 4 / (δ ^ 2 * ((2 ^ n : ℕ) : ℝ)) - 2 * ε ≤
      ∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor (2 ^ n) k l *
        ((180 * Real.sqrt (d : ℝ)) ^ l * (2 * H ^ (l - 1))) := by
  let m := (k + 1) * 2 ^ n
  let H := Real.sqrt (4 + Real.log (m : ℝ))
  have hm : 0 < m := by unfold m; positivity
  let W (l : ℕ) : ℝ := (45 * Real.sqrt (d : ℝ)) ^ l * (2 * H ^ (l - 1))
  have hW (l : ℕ) (hl : l ∈ Finset.Icc (k + 1) ((k + 1) * k))
      (T : RandDecisionTree (Fin m) r d) :
      forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤ W l := by
    apply tal_weight_bound_of_dimension T (by unfold W; positivity)
    intro hlm
    have hl' : 0 < l := (by omega : 0 < k + 1).trans_le (Finset.mem_Icc.mp hl).1
    exact forrelation_tal_randomized_fourier_weight_log_le hm T hl' hlm
  have h := forrelation_walsh_tree_promise_requires_fourier_weight hn hk ε hε A W hsolve hW
  dsimp only at h ⊢
  have he (l : ℕ) : 4 ^ l * W l = (180 * Real.sqrt (d : ℝ)) ^ l * (2 * H ^ (l - 1)) := by
    unfold W
    rw [← mul_assoc, ← mul_pow]
    ring
  simp only [he] at h
  exact h

end
end
end QuantumMachineLearning.Papers.MassiveData26
