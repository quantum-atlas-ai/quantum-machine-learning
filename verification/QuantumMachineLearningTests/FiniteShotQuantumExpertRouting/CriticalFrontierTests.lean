module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalFrontier

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

/-- The costs in the finite critical bound are the charges of the actual seeded stopping trees. -/
example {S J : Type} [Fintype S] [Fintype J] (law : FinDist S)
    (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4) (hw : ∀ j, 0 < w j)
    {eps B : ℝ} (heps : 0 < eps)
    (hbudget : (∑ j, (3 * g j ^ 2 / 4) *
      law.expect (fun s => expectedCost (1 / 2 + g j) (policy j s))) ≤ B)
    (herror : ∀ j, w j * law.expect (fun s => hardErrorSum (policy j s) (g j)) ≤ 2 * eps) :
    (3 / 64) * (∑ j, max 0 (Real.log (w j / (4 * eps)))) ≤ B :=
  critical_log_budget_lower law policy g w hg hgq hw heps hbudget herror

#print axioms criticalAverageRegret_exp_lower
#print axioms criticalExposure_feasible
#print axioms critical_log_budget_lower

/-- A common finite observation policy determines a feasible exposure vector
and its weighted sign-pair error certificate under both budgets. -/
example {S J : Type} [Fintype S] [Fintype J] (law : FinDist S)
    (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4) (hw : ∀ j, 0 ≤ w j) (B M : ℝ)
    (hbudget : (∑ j, (3 * g j ^ 2 / 4) *
      law.expect (fun s => expectedCost (1 / 2 + g j) (policy j s))) ≤ B)
    (hcap : ∀ j s (i : (policy j s).Leaf), (((policy j s).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ z : J → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 16 * g j ^ 2 * M) ∧
      (∑ j, z j) ≤ (64 / 3) * B ∧
      (∑ j, w j * Real.exp (-z j)) / 4 ≤
        (∑ j, w j * law.expect (fun s => hardErrorSum (policy j s) (g j))) / 2 :=
  criticalFrontier_lower_certificate law policy g w hg hgq hw B M hbudget hcap

#print axioms criticalFrontier_lower_certificate
