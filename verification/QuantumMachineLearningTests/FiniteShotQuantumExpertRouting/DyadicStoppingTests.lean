module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.FullRecordRouting
import QuantumMachineLearning.FiniteShotQuantumExpertRouting.BudgetCalibration
import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RandomizedTesting

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 4096

open scoped BigOperators
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The checked charge is the number of shots used by the returned decision. -/
example (K : ℕ) (xs ys : ℕ → Bool) (h : ∀ i < usedShots K xs, xs i = ys i) :
    selectExpert K xs = selectExpert K ys ∧ usedShots K xs = usedShots K ys :=
  decision_and_cost_eq_of_agree K xs ys h

/-- Integer comparison implements the exact dyadic threshold on the empirical mean. -/
example (K j : ℕ) (xs : ℕ → Bool) :
    crosses K j xs = true ↔
      (1 : ℝ) / 2 ^ (j + 2) ≤
        |(prefixSuccesses xs (stageShots K j) : ℝ) / (stageShots K j : ℝ) - 1 / 2| :=
  crosses_eq_true_iff K j xs

example : usedShots 2 (fun _ => false) = 96 := by decide
example : selectExpert 2 (fun _ => false) = false := by decide
example : usedShots 1 (fun i => decide (i % 2 = 0)) = 64 := by decide
example : selectExpert 1 (fun i => decide (i % 2 = 0)) = true := by decide
example : crosses 1 0 (fun i => decide (i < 33)) = false := by decide
example : crosses 1 0 (fun i => decide (i < 36)) = true := by decide

#print axioms usedShots_le
#print axioms decision_and_cost_eq_of_agree
#print axioms crosses_eq_true_iff

/-- A one-query policy has exactly the information of its one returned bit. -/
example (p q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    let policy : BernoulliPolicy := .shot (.answer false) (.answer true)
    BernoulliPolicy.transcriptKL p q policy =
      BernoulliPolicy.bitKL p q * BernoulliPolicy.expectedCost p policy :=
  BernoulliPolicy.transcriptKL_eq_expectedCost p q
    (.shot (.answer false) (.answer true)) hp hp1 hq hq1

/-- The charging cost bound uses the reach probabilities of the actual decisions. -/
example {W : Type} [Fintype W] (K : ℕ) (p : W → ℝ) (w : W → ℕ → Bool)
    (hn : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (usedShots K (w i) : ℝ)) ≤
      ∑ j ∈ Finset.range (K + 1), (stageShots K j : ℝ) * reachMass K j p w :=
  expected_shots_le_stage_charges K p w hn

#print axioms expected_shots_le_stage_charges
#print axioms sum_remainingWeight_mul_pow_le
#print axioms oppositeBernoulliKL_le
#print axioms BernoulliPolicy.transcriptKL_eq_expectedCost

/-- A finite stopped policy with small expected cost incurs errors on the two hard instances. -/
example (policy : BernoulliPolicy) {t : ℝ} (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4)
    (hcost : 32 * t ^ 2 * policy.expectedCost (1 / 2 + t) ≤ 1) :
    (1 : ℝ) / 2 ≤ policy.hardErrorSum t :=
  policy.hardErrorSum_ge_half_of_cost ht hquarter hcost

#print axioms BernoulliPolicy.hardErrorSum_lower
#print axioms BernoulliPolicy.hardErrorSum_ge_half_of_cost

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The concentration claim concerns the actual crossing branch at the actual stage size. -/
example (K j : ℕ) (p : FinDist Bool) (hp : (1 : ℝ) / 2 ≤ p.prob true) :
    p.probEvent (fun s : Fin (stageShots K j) → Bool =>
      crosses K j (streamFromRecord s) = true ∧ empiricalMean K j (streamFromRecord s) ≤ 1 / 2) ≤
      Real.exp (-2 * (stageShots K j : ℝ) * (p.prob true - 1 / 2 + marginThreshold j) ^ 2) :=
  wrong_negative_crossing_tail K j p hp

#print axioms empiricalMean_record
#print axioms wrong_negative_crossing_tail

/-- All of the stages are evaluated from a single terminal-length record of the executable rule. -/
example (K : ℕ) (p : FinDist Bool) (hp : (1 : ℝ) / 2 < p.prob true) :
    p.probEvent (fun s : Fin (stageShots K K) → Bool =>
      selectExpert K (streamFromRecord s) = false) ≤
      ∑ j : Fin (K + 1), Real.exp (-2 * (stageShots K j : ℝ) *
        (p.prob true - 1 / 2 + if (j : ℕ) < K then marginThreshold j else 0) ^ 2) :=
  rejectPositive_le_stageSum K p hp

#print axioms probEvent_recordPrefix
#print axioms rejectPositive_le_stageSum

/-- The actual stopped decision is evaluated against either expert in its correct world. -/
example (K : ℕ) (p : FinDist Bool) (b : Bool) (hp : 0 < orientedMargin b (p.prob true)) :
    p.probEvent (fun s : Fin (stageShots K K) → Bool =>
      selectExpert K (streamFromRecord s) ≠ b) ≤
      ∑ j : Fin (K + 1), Real.exp (-2 * (stageShots K j : ℝ) *
        (orientedMargin b (p.prob true) + if (j : ℕ) < K then marginThreshold j else 0) ^ 2) :=
  rejectCorrect_le_stageSum K p b hp

/-- The risk and cost use the same terminal-length record and stopped path. -/
example (K : ℕ) (p : FinDist Bool) (b : Bool) :
    (∑ s : Fin (stageShots K K) → Bool, p.probOf s * (usedShots K (streamFromRecord s) : ℝ)) ≤
      ∑ j ∈ Finset.range (K + 1),
        (stageShots K j : ℝ) * reachProbabilityBound K (orientedMargin b (p.prob true)) j :=
  expectedRecordShots_le_conditionalSum K p b

#print axioms rejectCorrect_le_stageSum
#print axioms advanceStage_le_tail
#print axioms expectedRecordShots_le_conditionalSum

/-- Independently randomized finite policies spend the global expected budget at the rare input. -/
example {Seed : Type} [Fintype Seed] (law : FinDist Seed) (policy : Seed → BernoulliPolicy)
    {t q penalty budget : ℝ} (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4)
    (hq : 0 < q) (hpenalty : 0 ≤ penalty)
    (hcost : q * law.expect (fun s => BernoulliPolicy.expectedCost (1 / 2 + t) (policy s)) ≤ budget)
    (hcal : 32 * t ^ 2 * budget ≤ q) :
    q * penalty / 2 ≤ q * penalty * law.expect (fun s => BernoulliPolicy.hardErrorSum (policy s) t) :=
  BernoulliPolicy.randomizedRareInput_error_lower law policy ht hquarter hq hpenalty hcost hcal

#print axioms BernoulliPolicy.randomizedHardErrorSum_lower
#print axioms BernoulliPolicy.randomizedRareInput_error_lower

open RoutingPopulation

/-- The two tail assumptions are applied to the same population, with and without the loss price. -/
example {X : Type} [Fintype X] (P : RoutingPopulation X)
    (α γ C₀ C₁ B M : ℝ) (hα : 0 < α) (hα₂ : α < 2) (hγ : 0 < γ)
    (hC₁ : 0 ≤ C₁) (hB : 0 < B) (hM : 0 < M)
    (hbaseB : shotCoefficient C₀ α / B ≤ marginThreshold 0 ^ (2 - α))
    (hbaseM : 1 / M ≤ marginThreshold 0 ^ 2)
    (hmargin : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α)
    (hweighted : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) :
    ∃ K : ℕ, P.shots K ≤ B ∧ (∀ bits, (usedShots K bits : ℝ) ≤ M) ∧
      P.regret K ≤ regretCoefficient C₁ γ * (2 : ℝ) ^ γ *
        (max ((shotCoefficient C₀ α / B) ^ (1 / (2 - α))) ((1 / M) ^ (1 / 2 : ℝ))) ^ γ :=
  exists_joint_budget_rule P α γ C₀ C₁ B M hα hα₂ hγ hC₁ hB hM hbaseB hbaseM hmargin hweighted

#print axioms gaussian_margin_sum_le
#print axioms summable_earlyDiscount_rpow
#print axioms RoutingPopulation.regret_le_power
#print axioms RoutingPopulation.shots_le_power
#print axioms RoutingPopulation.exists_joint_budget_rule

/-- Bounded loss differences transfer the population margin rate to the actual weighted regret. -/
example {X : Type} [Fintype X] (P : RoutingPopulation X)
    (α C B M : ℝ) (hα : 0 < α) (hα₂ : α < 2) (hC : 0 ≤ C) (hB : 0 < B) (hM : 0 < M)
    (hprice : ∀ x, P.penalty x ≤ 1)
    (hbaseB : shotCoefficient C α / B ≤ marginThreshold 0 ^ (2 - α))
    (hbaseM : 1 / M ≤ marginThreshold 0 ^ 2)
    (hmargin : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C * a ^ α) :
    ∃ K : ℕ, P.shots K ≤ B ∧ (∀ bits, (usedShots K bits : ℝ) ≤ M) ∧
      P.regret K ≤ regretCoefficient C α * (2 : ℝ) ^ α *
        (max ((shotCoefficient C α / B) ^ (1 / (2 - α))) ((1 / M) ^ (1 / 2 : ℝ))) ^ α :=
  exists_joint_budget_rule_of_bounded_price P α C B M hα hα₂ hC hB hM
    hprice hbaseB hbaseM hmargin

#print axioms RoutingPopulation.weightedMarginMass_le
#print axioms RoutingPopulation.exists_joint_budget_rule_of_bounded_price
