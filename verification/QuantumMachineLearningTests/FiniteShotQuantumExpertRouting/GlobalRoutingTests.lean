module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.LinearCalibration
import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalPopulation
import QuantumMachineLearning.FiniteShotQuantumExpertRouting.GlobalRoutingLower
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The cap and the expert agree when records agree throughout the measured prefix. -/
example (A K : ℕ) (hA : 0 < A) (b b' : ℕ → Bool)
    (h : ∀ i < (linearSchedule A K hA).usedShots K b, b i = b' i) :
    (linearSchedule A K hA).selectExpert K b = (linearSchedule A K hA).selectExpert K b' ∧
      (linearSchedule A K hA).usedShots K b = (linearSchedule A K hA).usedShots K b' :=
  (linearSchedule A K hA).decision_and_cost_eq_of_agree K b b' h

/-- Verify that calibrated critical error and both shot costs use one common stopping rule. -/
example {X : Type} [Fintype X] (P : RoutingPopulation X) (A : ℕ) (hA : 0 < A)
    (C₀ C₁ γ B M : ℝ) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ)
    (hr : Real.exp (-2 * (A : ℝ)) * (2 : ℝ) ^ γ < 1)
    (hB : RoutingPopulation.reachCoefficient C₀ 2 * (A : ℝ) ≤ B) (hM : 16 * (A : ℝ) ≤ M)
    (hm : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ (2 : ℝ))
    (hw : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) :
    ∃ K : ℕ, let T := Real.sqrt (B / (RoutingPopulation.reachCoefficient C₀ 2 * (A : ℝ)))
      P.linearBudget A K hA ≤ B ∧
      (∀ bits, ((linearSchedule A K hA).usedShots K bits : ℝ) ≤ M) ∧
      P.linearRegret A K hA ≤
        (C₁ * (2 : ℝ) ^ (-(γ / 2)) * Real.Gamma (1 + γ / 2) /
          (1 - Real.exp (-2 * (A : ℝ)) * (2 : ℝ) ^ γ)) * (2 : ℝ) ^ γ *
          (max ((2 : ℝ) ^ (-(T + 1))) (Real.sqrt ((A : ℝ) / M))) ^ γ :=
  P.exists_critical_linear_rule A hA C₀ C₁ γ B M hC₁ hγ hr hB hM hm hw

/-- For a light input tail the selected horizon uses the linear depth, while the cap is unchanged. -/
example {X : Type} [Fintype X] (P : RoutingPopulation X) (A : ℕ) (hA : 0 < A)
    (C₀ C₁ α γ B M : ℝ) (hα : 2 < α) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ)
    (hr : linearErrorRatio A γ < 1)
    (hB : RoutingPopulation.supercriticalCostCoefficient C₀ α A ≤ B) (hM : 16 * (A : ℝ) ≤ M)
    (hm : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α)
    (hw : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) :
    ∃ K : ℕ, let T := B / RoutingPopulation.supercriticalCostCoefficient C₀ α A
      P.linearBudget A K hA ≤ B ∧
      (∀ bits, ((linearSchedule A K hA).usedShots K bits : ℝ) ≤ M) ∧
      P.linearRegret A K hA ≤ RoutingPopulation.linearRiskCoefficient C₁ γ A * (2 : ℝ) ^ γ *
        (max ((2 : ℝ) ^ (-(T + 1))) (Real.sqrt ((A : ℝ) / M))) ^ γ :=
  P.exists_supercritical_linear_rule A hA C₀ C₁ α γ B M hα hC₁ hγ hr hB hM hm hw

/-- For every finite seeded policy whose positive-world cost is bounded,
the critical family contains an admissible population with the square-root exponent. -/
example {S : Type} [Fintype S] (law : FinDist S)
    (policy : (n : ℕ) → S → Option (Fin n) → BernoulliPolicy)
    (γ q B : ℝ) (hγ : 2 ≤ γ) (hq : 0 < q) (hq1 : q ≤ 1) (hB : 0 ≤ B)
    (hc : ∀ n, (criticalPopulation γ q hq.le (fun _ : Fin n => true)).policyCost law (policy n) ≤ B) :
    ∃ (n : ℕ) (sign : Fin n → Bool), let P := criticalPopulation γ q hq.le sign
      (∀ x, P.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass P.inputs.prob P.margin a ≤ 4 * a ^ (2 : ℝ)) ∧
      (∀ a > 0, marginMass P.weightedMass P.margin a ≤ q * a ^ γ) ∧
      (3 * q / 16) * Real.exp (-((3 * Real.log 2 * γ + 64 / 3) * (Real.sqrt B + 1))) ≤
        P.policyRegret law (policy n) :=
  exists_critical_sqrt_budget_lower law policy γ q B hγ hq hq1 hB hc

/-- The fixed-radius supercritical experiment has an exponential-in-budget lower bound. -/
example {S : Type} [Fintype S] (law : FinDist S) (policy : S → Bool → BernoulliPolicy)
    (α γ q C₀ C₁ B : ℝ) (hα : 2 < α) (hαγ : α ≤ γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC₀ : (2 : ℝ) ^ α ≤ C₀) (hC₁ : q ≤ C₁)
    (hc : ∀ hα' : 0 < α, (rarePopulation α γ q (1 / 4) hα' hq.le
      (by norm_num) le_rfl true).policyCost law policy ≤ B) :
    ∃ (hα' : 0 < α) (world : Bool),
      let P := rarePopulation α γ q (1 / 4) hα' hq.le (by norm_num) le_rfl world
      (∀ x, P.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α) ∧
      (∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) ∧
      (q * (1 / 4 : ℝ) ^ γ / 4) * Real.exp (-((1 / 4 : ℝ) ^ α)⁻¹ * B) ≤
        P.policyRegret law policy :=
  exists_supercritical_population_lower law policy α γ q C₀ C₁ B hα hαγ hq hq₁ hC₀ hC₁ hc

#print axioms ScheduledShots.decision_and_cost_eq_of_agree
#print axioms exists_linearErrorRatio_lt_one
#print axioms RoutingPopulation.exists_critical_linear_rule
#print axioms RoutingPopulation.exists_supercritical_linear_rule
#print axioms exists_critical_sqrt_budget_lower
#print axioms exists_supercritical_population_lower
#print axioms exists_cap_population_lower
