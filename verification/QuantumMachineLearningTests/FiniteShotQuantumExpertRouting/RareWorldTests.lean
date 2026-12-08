module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RareWorldRates

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 4096

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The rare input has opposite correct decisions and the anchor has identical shot means. -/
example (α γ q t : ℝ) (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t)
    (htq : t ≤ 1 / 4) :
    let p := rarePopulation α γ q t hα hq ht htq true
    let n := rarePopulation α γ q t hα hq ht htq false
    p.inputs = n.inputs ∧ (p.shot false).prob true = (n.shot false).prob true ∧
      trueExpert (p.shot true) = true ∧ trueExpert (n.shot true) = false := by
  exact ⟨rfl, rfl, rarePopulation_trueExpert α γ q t hα hq ht htq true,
    rarePopulation_trueExpert α γ q t hα hq ht htq false⟩

/-- A single admissible witness attains the larger of the two budget lower rates. -/
example {S : Type} [Fintype S] (law : FinDist S) (policy : ℝ → S → Bool → BernoulliPolicy)
    (α γ q C₀ C₁ B M : ℝ) (hα : 0 < α) (hα₂ : α < 2) (hαγ : α ≤ γ)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hC₀ : (2 : ℝ) ^ α ≤ C₀) (hC₁ : q ≤ C₁)
    (hB : 0 < B) (hM : 0 < M)
    (htB : (1 / (64 * B)) ^ (1 / (2 - α)) ≤ 1 / 4)
    (htM : (1 / (64 * M)) ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hcost : ∀ (t : ℝ) (ht : 0 < t) (htq : t ≤ 1 / 4) (w : Bool),
      (rarePopulation α γ q t hα hq ht htq w).policyCost law (policy t) ≤ B)
    (hcap : ∀ (t : ℝ) (s : S) (x : Bool) (i : (policy t s x).Leaf),
      (((policy t s x).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ (t : ℝ) (ht : 0 < t) (htq : t ≤ 1 / 4) (w : Bool),
      let p := rarePopulation α γ q t hα hq ht htq w
      (∀ x, p.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass p.inputs.prob p.margin a ≤ C₀ * a ^ α) ∧
      (∀ a > 0, marginMass p.weightedMass p.margin a ≤ C₁ * a ^ γ) ∧
      p.policyCost law (policy t) ≤ B ∧
      q * max ((1 / (64 * B)) ^ (γ / (2 - α))) ((1 / (64 * M)) ^ (γ / 2)) / 4 ≤
        p.policyRegret law (policy t) :=
  exists_joint_rare_rate law policy α γ q C₀ C₁ B M hα hα₂ hαγ hq hq₁ hC₀ hC₁
    hB hM htB htM hcost hcap

#print axioms rarePopulation_unweighted_tail
#print axioms rarePopulation_weighted_tail
#print axioms rarePopulation_policyRegret
#print axioms rarePopulation_policyCost
#print axioms expected_budget_rare_rate
#print axioms cap_rare_rate
#print axioms exists_joint_rare_rate
