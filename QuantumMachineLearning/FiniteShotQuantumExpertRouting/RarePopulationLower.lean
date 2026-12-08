module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.PopulationRouting
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RandomizedTesting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two rare-input worlds in the routing lower bound

The worlds share the observed population, loss price and finite adaptive
policy. Their shot means differ only at the rare input. Both tail hypotheses
hold for the explicit worlds.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- A Boolean law whose positive outcome has the supplied mean. -/
@[expose] public def binaryShotLaw (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : FinDist Bool where
  prob := BernoulliPolicy.bitMass p
  nonneg b := by cases b <;> simp [BernoulliPolicy.bitMass, hp, sub_nonneg.mpr hp']
  sum_one := by simp [BernoulliPolicy.bitMass]

/-- The lower-instance family has one rare input and one anchor input. -/
@[expose] public noncomputable def rarePopulation (α γ q t : ℝ)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4)
    (world : Bool) : RoutingPopulation Bool where
  inputs := binaryShotLaw (t ^ α) (Real.rpow_nonneg ht.le _) (Real.rpow_le_one ht.le (by linarith) hα.le)
  shot x := if x then
    binaryShotLaw (1 / 2 + if world then t else -t)
      (by cases world <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith)
      (by cases world <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith)
    else binaryShotLaw 1 (by norm_num) le_rfl
  penalty x := if x then q * t ^ (γ - α) else 0
  penalty_nonneg x := by
    cases x
    · exact le_rfl
    · exact mul_nonneg hq (Real.rpow_nonneg ht.le _)

/-- The two worlds' means agree at the anchor input and differ by the opposite rare shift. -/
public theorem rarePopulation_prob_true (α γ q t : ℝ)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4) (world x : Bool) :
    ((rarePopulation α γ q t hα hq ht hquarter world).shot x).prob true =
      if x then 1 / 2 + (if world then t else -t) else 1 := by
  cases x <;> rfl

/-- The rare input's correct expert is the hidden bit of the world. -/
public theorem rarePopulation_trueExpert (α γ q t : ℝ)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4) (world : Bool) :
    trueExpert ((rarePopulation α γ q t hα hq ht hquarter world).shot true) = world := by
  unfold trueExpert
  rw [rarePopulation_prob_true]
  cases world
  · apply decide_eq_false_iff_not.mpr
    simp only [Bool.false_eq_true, ite_false, ite_true]
    linarith
  · apply decide_eq_true
    simp only [ite_true]
    linarith

/-- The explicit price comes from bounded expert losses when the weighted exponent is larger. -/
public theorem rarePopulation_penalty_le_one (α γ q t : ℝ) (hα : 0 < α)
    (hαγ : α ≤ γ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : 0 < t)
    (hquarter : t ≤ 1 / 4) (world x : Bool) :
    (rarePopulation α γ q t hα hq ht hquarter world).penalty x ≤ 1 := by
  cases x
  · change (0 : ℝ) ≤ 1
    exact zero_le_one
  · change q * t ^ (γ - α) ≤ 1
    calc
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one ht.le (hquarter.trans (by norm_num)) (sub_nonneg.mpr hαγ)) hq
      _ ≤ _ := by simpa only [mul_one] using hq₁

/-- The hard and anchor population margins are exactly the two claimed radii. -/
public theorem rarePopulation_margin (α γ q t : ℝ)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4) (world x : Bool) :
    (rarePopulation α γ q t hα hq ht hquarter world).margin x =
      if x then t else 1 / 2 := by
  cases x <;> cases world <;>
    simp [rarePopulation, binaryShotLaw, BernoulliPolicy.bitMass, RoutingPopulation.margin,
      bernoulliMargin, abs_of_pos ht] <;> norm_num

/-- Both constructed worlds obey the unweighted margin tail. -/
public theorem rarePopulation_unweighted_tail (α γ q t C : ℝ) (hα : 0 < α)
    (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4) (hC : (2 : ℝ) ^ α ≤ C)
    (world : Bool) (a : ℝ) (ha : 0 < a) :
    let P := rarePopulation α γ q t hα hq ht hquarter world
    marginMass P.inputs.prob P.margin a ≤ C * a ^ α := by
  let P := rarePopulation α γ q t hα hq ht hquarter world
  change marginMass P.inputs.prob P.margin a ≤ _
  have hpow : 1 ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα.le
  have hCpos : 0 ≤ C := by linarith
  have hform : marginMass P.inputs.prob P.margin a =
      (if t ≤ a then t ^ α else 0) + (if (1 : ℝ) / 2 ≤ a then 1 - t ^ α else 0) := by
    simp only [marginMass, Fintype.sum_bool, P, rarePopulation_margin, Bool.false_eq_true,
      ite_true, ite_false]
    rfl
  rw [hform]
  by_cases hlarge : (1 : ℝ) / 2 ≤ a
  · have hta : t ≤ a := by linarith
    rw [ite_eq_left hta, ite_eq_left hlarge, add_sub_cancel]
    calc
      1 = (2 : ℝ) ^ α * (1 / 2 : ℝ) ^ α := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      _ ≤ C * a ^ α := mul_le_mul hC
        (Real.rpow_le_rpow (by norm_num) hlarge hα.le) (by positivity) hCpos
  · rw [ite_eq_right hlarge, add_zero]
    by_cases hta : t ≤ a
    · rw [ite_eq_left hta]
      calc
        _ ≤ a ^ α := Real.rpow_le_rpow ht.le hta hα.le
        _ ≤ C * a ^ α := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hpow.trans hC) (Real.rpow_nonneg ha.le _)
    · rw [ite_eq_right hta]
      positivity

/-- Both constructed worlds obey the loss-weighted margin tail. -/
public theorem rarePopulation_weighted_tail (α γ q t C : ℝ) (hα : 0 < α)
    (hγ : 0 < γ) (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4) (hC : q ≤ C)
    (world : Bool) (a : ℝ) (ha : 0 < a) :
    let P := rarePopulation α γ q t hα hq ht hquarter world
    marginMass P.weightedMass P.margin a ≤ C * a ^ γ := by
  let P := rarePopulation α γ q t hα hq ht hquarter world
  change marginMass P.weightedMass P.margin a ≤ _
  have hwt : P.weightedMass true = q * t ^ γ := by
    change t ^ α * (q * t ^ (γ - α)) = _
    rw [mul_left_comm, ← Real.rpow_add ht, show α + (γ - α) = γ by ring]
  have hfalse : P.weightedMass false = 0 := by
    unfold RoutingPopulation.weightedMass
    change P.inputs.prob false * 0 = 0
    rw [mul_zero]
  simp only [marginMass, Fintype.sum_bool, P, rarePopulation_margin, Bool.false_eq_true,
    ite_true, ite_false]
  change (if t ≤ a then P.weightedMass true else 0) +
    (if (1 : ℝ) / 2 ≤ a then P.weightedMass false else 0) ≤ _
  rw [hwt, hfalse, ite_self, add_zero]
  by_cases hta : t ≤ a
  · rw [ite_eq_left hta]
    exact mul_le_mul hC (Real.rpow_le_rpow ht.le hta hγ.le) (by positivity) (hq.trans hC)
  · rw [ite_eq_right hta]
    exact mul_nonneg (hq.trans hC) (Real.rpow_nonneg ha.le _)

/-- The actual stopped wrong-choice mass in a finite tree at the nominated true Bernoulli mean. -/
@[expose] public noncomputable def policyWrongMass (policy : BernoulliPolicy) (p : ℝ)
    (correct : Bool) : ℝ :=
  ∑ i : policy.Leaf, if (policy.leafRecord i).2 = correct then 0 else
    BernoulliPolicy.wordMass p (policy.leafRecord i).1

/-- The two actual wrong-choice probabilities sum to the stopped testing error. -/
public theorem policyWrongMass_pair (policy : BernoulliPolicy) (t : ℝ) :
    policyWrongMass policy (1 / 2 + t) true + policyWrongMass policy (1 / 2 - t) false =
      BernoulliPolicy.hardErrorSum policy t := by
  unfold policyWrongMass BernoulliPolicy.hardErrorSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases (policy.leafRecord i).2 <;> simp

/-- The actual population regret of a common finite randomized policy in one constructed world. -/
@[expose] public noncomputable def rareWorldRegret {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Bool → BernoulliPolicy) (q t γ : ℝ) (world : Bool) : ℝ :=
  q * t ^ γ * law.expect (fun s =>
    policyWrongMass (policy s true) (1 / 2 + if world then t else -t) world)

/-- The actual weighted error of a randomized finite policy in a finite population. -/
@[expose] public noncomputable def RoutingPopulation.policyRegret {S X : Type}
    [Fintype S] [Fintype X] (P : RoutingPopulation X)
    (law : FinDist S) (policy : S → X → BernoulliPolicy) : ℝ :=
  ∑ x, P.weightedMass x * law.expect (fun s =>
    policyWrongMass (policy s x) ((P.shot x).prob true) (trueExpert (P.shot x)))

/-- The rare-world error expression is the true population weighted regret. -/
public theorem rarePopulation_policyRegret {S : Type} [Fintype S] (law : FinDist S)
    (policy : S → Bool → BernoulliPolicy) (α γ q t : ℝ)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4) (world : Bool) :
    (rarePopulation α γ q t hα hq ht hquarter world).policyRegret law policy =
      rareWorldRegret law policy q t γ world := by
  unfold RoutingPopulation.policyRegret rareWorldRegret
  rw [Fintype.sum_bool, rarePopulation_trueExpert, rarePopulation_prob_true]
  simp only [ite_true]
  have htrue : (rarePopulation α γ q t hα hq ht hquarter world).weightedMass true =
      q * t ^ γ := by
    change t ^ α * (q * t ^ (γ - α)) = _
    rw [mul_left_comm, ← Real.rpow_add ht, show α + (γ - α) = γ by ring]
  have hfalse : (rarePopulation α γ q t hα hq ht hquarter world).weightedMass false = 0 := by
    unfold RoutingPopulation.weightedMass
    change _ * 0 = 0
    rw [mul_zero]
  rw [htrue, hfalse, zero_mul, add_zero]

/-- For the actual rare-world costs, the two-point lower bound forces one world to
have population regret at least a quarter of the loss-weighted hard-input mass. -/
public theorem exists_rareWorld_regret_lower {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Bool → BernoulliPolicy) (α γ q t B : ℝ)
    (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4)
    (hcost : t ^ α * law.expect (fun s => BernoulliPolicy.expectedCost (1 / 2 + t) (policy s true)) ≤ B)
    (hbudget : 32 * t ^ 2 * B ≤ t ^ α) :
    ∃ world : Bool, q * t ^ γ / 4 ≤ rareWorldRegret law policy q t γ world := by
  have hm := BernoulliPolicy.randomizedRareInput_error_lower law (fun s => policy s true)
    ht.le hquarter (Real.rpow_pos_of_pos ht _) (mul_nonneg hq (Real.rpow_nonneg ht.le (γ - α))) hcost hbudget
  have hmul : t ^ α * (q * t ^ (γ - α)) = q * t ^ γ := by
    rw [mul_left_comm, ← Real.rpow_add ht, show α + (γ - α) = γ by ring]
  rw [hmul] at hm
  have hsum : rareWorldRegret law policy q t γ true + rareWorldRegret law policy q t γ false =
      q * t ^ γ * law.expect (fun s => BernoulliPolicy.hardErrorSum (policy s true) t) := by
    unfold rareWorldRegret
    simp only [Bool.false_eq_true, ite_false, ite_true, ← sub_eq_add_neg]
    rw [← mul_add]
    congr 1
    simp only [FinDist.expect, ← Finset.sum_add_distrib, ← mul_add, policyWrongMass_pair]
  rw [← hsum] at hm
  by_cases h : q * t ^ γ / 4 ≤ rareWorldRegret law policy q t γ true
  · exact ⟨true, h⟩
  · exact ⟨false, by linarith [lt_of_not_ge h]⟩

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
