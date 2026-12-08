module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.BudgetCalibration
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.LinearPopulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing critical and supercritical stopping depths

The same horizon meets the average and worst-input shot budgets. Its regret is
bounded by the larger expected-budget and cap scales.

-/

open QuantumMachineLearning.FiniteShotQuantumExpertRouting.ScheduledShots

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The dyadic threshold as a real power, including its initial factor of one quarter. -/
public theorem marginThreshold_eq_rpow (K : ℕ) :
    marginThreshold K = (2 : ℝ) ^ (-((K : ℝ) + 2)) := by
  unfold marginThreshold
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, ← Real.rpow_natCast (2 : ℝ)]
  push_cast
  rfl

/-- For each weighted exponent a positive integer multiplier makes the error ratio summable. -/
public theorem exists_linearErrorRatio_lt_one (γ : ℝ) :
    ∃ A : ℕ, 0 < A ∧ linearErrorRatio A γ < 1 := by
  obtain ⟨A, hA⟩ := exists_nat_gt (max 0 (Real.log 2 * γ / 2))
  have hp : (0 : ℝ) < A := lt_of_le_of_lt (le_max_left _ _) hA
  refine ⟨A, Nat.cast_pos.mp hp, ?_⟩
  unfold linearErrorRatio
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [lt_of_le_of_lt (le_max_right 0 (Real.log 2 * γ / 2)) hA]

/-- Select an integer stopping depth from a real depth budget and a worst-input cap. -/
public theorem exists_linear_terminal (A : ℕ) (hA : 0 < A) (T M : ℝ)
    (hT : 1 ≤ T) (hM : 16 * (A : ℝ) ≤ M) :
    ∃ K : ℕ, (K : ℝ) + 1 ≤ T ∧
      (∀ bits, ((linearSchedule A K hA).usedShots K bits : ℝ) ≤ M) ∧
      marginThreshold K < 2 * max ((2 : ℝ) ^ (-(T + 1))) (Real.sqrt ((A : ℝ) / M)) := by
  let U := (2 : ℝ) ^ (-(T + 1))
  let V := Real.sqrt ((A : ℝ) / M)
  have hA' : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hMp : 0 < M := (mul_pos (by norm_num : (0 : ℝ) < 16) hA').trans_le hM
  have hU : 0 < U := Real.rpow_pos_of_pos (by norm_num) _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hVsq : V ^ 2 = (A : ℝ) / M := Real.sq_sqrt (div_nonneg hA'.le hMp.le)
  have hUbase : U ≤ marginThreshold 0 := by
    rw [marginThreshold_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hVbase : V ≤ marginThreshold 0 := by
    apply (sq_le_sq₀ hV (marginThreshold_pos 0).le).mp
    rw [hVsq]
    apply (div_le_iff₀ hMp).mpr
    norm_num [marginThreshold]
    linarith
  obtain ⟨K, hr, hclose⟩ := exists_terminal_near (max U V)
    (hU.trans_le (le_max_left _ _)) (max_le hUbase hVbase)
  refine ⟨K, ?_, ?_, hclose⟩
  · have he := (le_max_left U V).trans hr
    rw [marginThreshold_eq_rpow] at he
    have hk : -(T + 1) ≤ -((K : ℝ) + 2) :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp he
    linarith
  · intro bits
    have hs : (linearShots A K K : ℝ) * marginThreshold K ^ 2 = (A : ℝ) := by
      simpa using linearShots_mul_threshold_sq A K K
    have hb : (A : ℝ) / M ≤ marginThreshold K ^ 2 := by
      rw [← hVsq]
      exact (sq_le_sq₀ hV (marginThreshold_pos K).le).mpr ((le_max_right U V).trans hr)
    have hc : (linearShots A K K : ℝ) ≤ M := by
      have hmul : (linearShots A K K : ℝ) * marginThreshold K ^ 2 ≤ M * marginThreshold K ^ 2 := by
        rw [hs, mul_comm M]
        exact (div_le_iff₀ hMp).mp hb
      exact le_of_mul_le_mul_right hmul (pow_pos (marginThreshold_pos K) 2)
    exact (Nat.cast_le.mpr ((linearSchedule A K hA).usedShots_le_terminal K bits)).trans hc

namespace RoutingPopulation

variable {X : Type} [Fintype X]

/-- Coefficient of the linear schedule's terminal power bound. -/
@[expose] public noncomputable def linearRiskCoefficient (C γ : ℝ) (A : ℕ) : ℝ :=
  C * (2 : ℝ) ^ (-(γ / 2)) * Real.Gamma (1 + γ / 2) / (1 - linearErrorRatio A γ)

/-- The terminal power at a chosen horizon transfers to its common expected-budget and cap scale. -/
private theorem linearRegret_le_calibrated (P : RoutingPopulation X) (A K : ℕ) (hA : 0 < A)
    (C γ U : ℝ) (hU : 0 ≤ U) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hRatio : linearErrorRatio A γ < 1) (hclose : marginThreshold K ≤ 2 * U)
    (hweighted : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C * a ^ γ) :
    P.linearRegret A K hA ≤ linearRiskCoefficient C γ A * (2 : ℝ) ^ γ * U ^ γ := by
  have hcoef : 0 ≤ linearRiskCoefficient C γ A := by
    unfold linearRiskCoefficient
    exact div_nonneg (by positivity) (sub_nonneg.mpr hRatio.le)
  refine (P.linearRegret_le_power A K hA C γ hC hγ hRatio hweighted).trans ?_
  have h := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (marginThreshold_pos K).le hclose hγ.le) hcoef
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hU, ← mul_assoc] at h
  exact h

/-- A critical linear rule fits both budgets at the square-root depth scale and realizes the stated error. -/
public theorem exists_critical_linear_rule (P : RoutingPopulation X) (A : ℕ) (hA : 0 < A)
    (C₀ C₁ γ B M : ℝ) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ)
    (hRatio : linearErrorRatio A γ < 1)
    (hB : reachCoefficient C₀ 2 * (A : ℝ) ≤ B) (hM : 16 * (A : ℝ) ≤ M)
    (hmargin : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ (2 : ℝ))
    (hweighted : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) :
    ∃ K : ℕ, let T := Real.sqrt (B / (reachCoefficient C₀ 2 * (A : ℝ)))
      P.linearBudget A K hA ≤ B ∧
      (∀ bits, ((linearSchedule A K hA).usedShots K bits : ℝ) ≤ M) ∧
      P.linearRegret A K hA ≤ linearRiskCoefficient C₁ γ A * (2 : ℝ) ^ γ *
        (max ((2 : ℝ) ^ (-(T + 1))) (Real.sqrt ((A : ℝ) / M))) ^ γ := by
  let C := reachCoefficient C₀ 2 * (A : ℝ)
  let T := Real.sqrt (B / C)
  have hC : 0 < C := mul_pos
    ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (2 : ℝ)).trans_le (le_max_left _ _))
    (Nat.cast_pos.mpr hA)
  have hTsq : T ^ 2 = B / C := Real.sq_sqrt (div_nonneg (hC.le.trans hB) hC.le)
  have hT : 1 ≤ T := by
    apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    rw [hTsq, one_pow]
    exact (one_le_div hC).mpr hB
  obtain ⟨K, hk, hc, hclose⟩ := exists_linear_terminal A hA T M hT hM
  refine ⟨K, ?_, hc, ?_⟩
  · apply (P.linearBudget_critical A K hA C₀ hmargin).trans
    have hsq : ((K : ℝ) + 1) ^ 2 ≤ B / C :=
      ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hk).trans_eq hTsq
    simpa only [C, mul_comm C] using (le_div_iff₀ hC).mp hsq
  · exact linearRegret_le_calibrated P A K hA C₁ γ _
      ((Real.sqrt_nonneg _).trans (le_max_right _ _)) hC₁ hγ hRatio hclose.le hweighted

/-- Coefficient of the linear expected-cost bound when the input tail exponent exceeds two. -/
@[expose] public noncomputable def supercriticalCostCoefficient (C α : ℝ) (A : ℕ) : ℝ :=
  reachCoefficient C α * ((A : ℝ) * (marginThreshold 0 ^ (α - 2) / (1 - (2 : ℝ) ^ (2 - α))))

/-- A supercritical linear rule fits both budgets at depth proportional to the expected budget. -/
public theorem exists_supercritical_linear_rule (P : RoutingPopulation X) (A : ℕ) (hA : 0 < A)
    (C₀ C₁ α γ B M : ℝ) (hα : 2 < α) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ)
    (hRatio : linearErrorRatio A γ < 1)
    (hB : supercriticalCostCoefficient C₀ α A ≤ B) (hM : 16 * (A : ℝ) ≤ M)
    (hmargin : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α)
    (hweighted : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) :
    ∃ K : ℕ, let T := B / supercriticalCostCoefficient C₀ α A
      P.linearBudget A K hA ≤ B ∧
      (∀ bits, ((linearSchedule A K hA).usedShots K bits : ℝ) ≤ M) ∧
      P.linearRegret A K hA ≤ linearRiskCoefficient C₁ γ A * (2 : ℝ) ^ γ *
        (max ((2 : ℝ) ^ (-(T + 1))) (Real.sqrt ((A : ℝ) / M))) ^ γ := by
  let C := supercriticalCostCoefficient C₀ α A
  have hratio : (2 : ℝ) ^ (2 - α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hC : 0 < C := mul_pos
    ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) α).trans_le (le_max_left _ _))
    (mul_pos (Nat.cast_pos.mpr hA)
      (div_pos (Real.rpow_pos_of_pos (marginThreshold_pos 0) _) (sub_pos.mpr hratio)))
  let T := B / C
  have hT : 1 ≤ T := (one_le_div hC).mpr hB
  obtain ⟨K, hk, hc, hclose⟩ := exists_linear_terminal A hA T M hT hM
  refine ⟨K, (P.linearBudget_supercritical A K hA C₀ α hα hmargin).trans ?_, hc, ?_⟩
  · rw [show reachCoefficient C₀ α * ((A : ℝ) *
        (marginThreshold 0 ^ (α - 2) / (1 - (2 : ℝ) ^ (2 - α)))) = C from rfl, mul_comm]
    exact (le_div_iff₀ hC).mp hk
  · exact linearRegret_le_calibrated P A K hA C₁ γ _
      ((Real.sqrt_nonneg _).trans (le_max_right _ _)) hC₁ hγ hRatio hclose.le hweighted

end RoutingPopulation
end QuantumMachineLearning.FiniteShotQuantumExpertRouting
