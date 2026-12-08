module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalFrontier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential lower bounds from finite routing worlds

The finite transcript lower bound uses the expected charge in one common
reference world. The same policies are evaluated at the opposite signs.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The rare world's two regrets are the two testing errors with their common weighted mass. -/
private theorem rareWorldRegret_pair {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Bool → BernoulliPolicy) (q t γ : ℝ) :
    rareWorldRegret law policy q t γ true + rareWorldRegret law policy q t γ false =
      q * t ^ γ * law.expect (fun s => hardErrorSum (policy s true) t) := by
  unfold rareWorldRegret
  simp only [Bool.false_eq_true, ite_false, ite_true, ← sub_eq_add_neg]
  rw [← mul_add]
  congr 1
  simp only [FinDist.expect, ← Finset.sum_add_distrib, ← mul_add, policyWrongMass_pair]

/-- At a fixed positive margin, an expected budget gives an exponential lower bound
on the actual weighted regret of the common seeded stopped policy in some world. -/
public theorem rareWorld_exponential_lower {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Bool → BernoulliPolicy)
    (α γ q t B : ℝ) (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t) (htq : t ≤ 1 / 4)
    (hbudget : rareWorldCost law policy α t true ≤ B) :
    ∃ world : Bool, (q * t ^ γ / 4) * Real.exp (-(16 * t ^ 2 / t ^ α) * B) ≤
      rareWorldRegret law policy q t γ world := by
  have hmass : 0 < t ^ α := Real.rpow_pos_of_pos ht _
  have hc := (rareCost_le_total law policy α t hα.le ht.le (htq.trans (by norm_num))).trans hbudget
  have hmean : law.expect (fun s => expectedCost (1 / 2 + t) (policy s true)) ≤ B / t ^ α :=
    (le_div_iff₀ hmass).2 (by simpa only [mul_comm] using hc)
  have hexp : Real.exp (-(16 * t ^ 2 / t ^ α) * B) ≤
      Real.exp (-(16 * t ^ 2 *
        law.expect (fun s => expectedCost (1 / 2 + t) (policy s true)))) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 16 * t ^ 2 by positivity)
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith only [hh]
  have htest := (div_le_div_of_nonneg_right hexp (by norm_num : (0 : ℝ) ≤ 2)).trans
    (randomizedHardErrorSum_exp_lower law (fun s => policy s true) ht.le htq)
  have hsum := mul_le_mul_of_nonneg_left htest (mul_nonneg hq (Real.rpow_nonneg ht.le γ))
  rw [← rareWorldRegret_pair law policy q t γ] at hsum
  by_cases h : (q * t ^ γ / 4) * Real.exp (-(16 * t ^ 2 / t ^ α) * B) ≤
      rareWorldRegret law policy q t γ true
  · exact ⟨true, h⟩
  · exact ⟨false, by linarith only [hsum, lt_of_not_ge h]⟩

/-- A supercritical finite rare population satisfies both power tails and attains
an exponential-in-budget lower bound on its true weighted regret. -/
public theorem exists_supercritical_population_lower {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Bool → BernoulliPolicy)
    (α γ q C₀ C₁ B : ℝ) (hα : 2 < α) (hαγ : α ≤ γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC₀ : (2 : ℝ) ^ α ≤ C₀) (hC₁ : q ≤ C₁)
    (hbudget : ∀ hα' : 0 < α, (rarePopulation α γ q (1 / 4) hα' hq.le
      (by norm_num) le_rfl true).policyCost law policy ≤ B) :
    ∃ (hα' : 0 < α) (world : Bool),
      let P := rarePopulation α γ q (1 / 4) hα' hq.le (by norm_num) le_rfl world
      (∀ x, P.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α) ∧
      (∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) ∧
      (q * (1 / 4 : ℝ) ^ γ / 4) * Real.exp (-((1 / 4 : ℝ) ^ α)⁻¹ * B) ≤
        P.policyRegret law policy := by
  have hα' : 0 < α := by linarith
  have ht : (0 : ℝ) < 1 / 4 := by norm_num
  have hc := hbudget hα'
  rw [rarePopulation_policyCost] at hc
  obtain ⟨world, hw⟩ := rareWorld_exponential_lower law policy α γ q (1 / 4) B
    hα' hq.le ht le_rfl hc
  have he : 16 * (1 / 4 : ℝ) ^ 2 / (1 / 4 : ℝ) ^ α = ((1 / 4 : ℝ) ^ α)⁻¹ := by
    rw [show 16 * (1 / 4 : ℝ) ^ 2 = 1 by norm_num, one_div]
  rw [he] at hw
  refine ⟨hα', world,
    rarePopulation_penalty_le_one α γ q (1 / 4) hα' hαγ hq.le hq₁ ht le_rfl world,
    rarePopulation_unweighted_tail α γ q (1 / 4) C₀ hα' hq.le ht le_rfl hC₀ world,
    rarePopulation_weighted_tail α γ q (1 / 4) C₁ hα' (hα'.trans_le hαγ) hq.le ht le_rfl hC₁ world, ?_⟩
  rw [rarePopulation_policyRegret]
  exact hw


/-- The same two-point cap obstruction applies at every positive tail exponent,
including the critical and supercritical regimes. -/
public theorem exists_cap_population_lower {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Bool → BernoulliPolicy)
    (α γ q C₀ C₁ M : ℝ) (hα : 0 < α) (hαγ : α ≤ γ) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hC₀ : (2 : ℝ) ^ α ≤ C₀) (hC₁ : q ≤ C₁) (hM : 0 < M)
    (hquarter : (1 / (64 * M)) ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hcap : ∀ s (i : (policy s true).Leaf), (((policy s true).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ world : Bool,
      let t := (1 / (64 * M)) ^ (1 / 2 : ℝ)
      let P := rarePopulation α γ q t hα hq (Real.rpow_pos_of_pos (by positivity) _) hquarter world
      (∀ x, P.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α) ∧
      (∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) ∧
      q * (1 / (64 * M)) ^ (γ / 2) / 4 ≤ P.policyRegret law policy := by
  let t := (1 / (64 * M)) ^ (1 / 2 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨world, hr⟩ := cap_rare_rate law policy α γ q M hq hM hquarter hcap
  refine ⟨world, rarePopulation_penalty_le_one α γ q t hα hαγ hq hq₁ ht hquarter world,
    rarePopulation_unweighted_tail α γ q t C₀ hα hq ht hquarter hC₀ world,
    rarePopulation_weighted_tail α γ q t C₁ hα (hα.trans_le hαγ) hq ht hquarter hC₁ world, ?_⟩
  rw [rarePopulation_policyRegret]
  exact hr

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
