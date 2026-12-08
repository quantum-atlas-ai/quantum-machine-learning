module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.FullRecordRouting
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.MarginIntegration
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.DyadicRateAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population cost and weighted error for the concrete dyadic router

An input selects a Bernoulli measurement law and a price for a wrong choice.
Both population quantities use the actual decision or cost of the same
stopping rule on the terminal-length independent record.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The correct binary expert from a fresh-shot law, with ties going to the positive expert. -/
@[expose] public noncomputable def trueExpert (p : FinDist Bool) : Bool :=
  decide ((1 : ℝ) / 2 ≤ p.prob true)

/-- The nonnegative measurement margin is the difference between the success mean and one half. -/
@[expose] public noncomputable def bernoulliMargin (p : FinDist Bool) : ℝ :=
  |p.prob true - 1 / 2|

/-- The true expert orients its mean difference to the nonnegative margin. -/
public theorem oriented_trueExpert (p : FinDist Bool) :
    orientedMargin (trueExpert p) (p.prob true) = bernoulliMargin p := by
  by_cases h : (1 : ℝ) / 2 ≤ p.prob true
  · have hb : trueExpert p = true := decide_eq_true h
    rw [hb]
    simp only [orientedMargin, ite_true, bernoulliMargin, abs_of_nonneg (sub_nonneg.mpr h)]
  · have hb : trueExpert p = false := decide_eq_false_iff_not.mpr h
    have hh : p.prob true - 1 / 2 ≤ 0 := sub_nonpos.mpr (le_of_not_ge h)
    rw [hb]
    simp only [orientedMargin, Bool.false_eq_true, ite_false, bernoulliMargin, abs_of_nonpos hh, neg_sub]

/-- The conditional error of the implemented rule, against the correct expert for its shot law. -/
@[expose] public noncomputable def measuredRoutingError (K : ℕ) (p : FinDist Bool) : ℝ :=
  p.probEvent (fun s : Fin (stageShots K K) → Bool => selectExpert K (streamFromRecord s) ≠ trueExpert p)

/-- The conditional expected charge of the same implemented rule. -/
@[expose] public noncomputable def measuredRoutingCost (K : ℕ) (p : FinDist Bool) : ℝ :=
  ∑ s : Fin (stageShots K K) → Bool, p.probOf s * (usedShots K (streamFromRecord s) : ℝ)

/-- The rule's conditional probability of error is bounded by its discounted margin kernels. -/
public theorem measuredRoutingError_le (K : ℕ) (p : FinDist Bool) :
    measuredRoutingError K p ≤ ∑ j ∈ Finset.range (K + 1),
      earlyDiscount (K - j) * Real.exp (-2 * (bernoulliMargin p / marginThreshold j) ^ 2) := by
  by_cases hg : 0 < bernoulliMargin p
  · have h := rejectCorrect_le_stageSum K p (trueExpert p) (by rwa [oriented_trueExpert])
    rw [oriented_trueExpert, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Real.exp (-2 * (stageShots K j : ℝ) *
        (bernoulliMargin p + if j < K then marginThreshold j else 0) ^ 2))] at h
    exact h.trans (Finset.sum_le_sum fun j _ => stage_error_kernel_le K j _ (abs_nonneg _))
  · have hz : bernoulliMargin p = 0 := le_antisymm (le_of_not_gt hg) (abs_nonneg _)
    have hp : measuredRoutingError K p ≤ 1 := by
      unfold measuredRoutingError FinDist.probEvent
      calc
        _ ≤ ∑ s : Fin (stageShots K K) → Bool, p.probOf s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ =>
            Finset.prod_nonneg fun i _ => p.nonneg (s i))
        _ = 1 := p.sum_probOf _
    have hterm := Finset.single_le_sum
      (s := Finset.range (K + 1))
      (f := fun j => earlyDiscount (K - j) *
        Real.exp (-2 * (bernoulliMargin p / marginThreshold j) ^ 2))
      (fun j _ => mul_nonneg (by unfold earlyDiscount; split <;> positivity) (Real.exp_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self K))
    exact hp.trans (by simpa [earlyDiscount, hz] using hterm)

/-- A probability law of inputs with a shot law and regret price at each input. -/
public structure RoutingPopulation (X : Type) [Fintype X] where
  inputs : FinDist X
  shot : X → FinDist Bool
  penalty : X → ℝ
  penalty_nonneg : ∀ x, 0 ≤ penalty x

namespace RoutingPopulation

variable {X : Type} [Fintype X]

/-- The conditional margin of an input. -/
@[expose] public noncomputable def margin (P : RoutingPopulation X) (x : X) : ℝ :=
  bernoulliMargin (P.shot x)

/-- The population mass weighted by the cost of choosing the wrong expert. -/
@[expose] public def weightedMass (P : RoutingPopulation X) (x : X) : ℝ :=
  P.inputs.prob x * P.penalty x

/-- The actual expected routing regret under the population and shot laws. -/
@[expose] public noncomputable def regret (P : RoutingPopulation X) (K : ℕ) : ℝ :=
  ∑ x, P.weightedMass x * measuredRoutingError K (P.shot x)

/-- The actual expected number of shots per population input. -/
@[expose] public noncomputable def shots (P : RoutingPopulation X) (K : ℕ) : ℝ :=
  ∑ x, P.inputs.prob x * measuredRoutingCost K (P.shot x)

/-- The Gamma constant after integrating the error kernels and summing the stage weights. -/
@[expose] public noncomputable def regretCoefficient (C s : ℝ) : ℝ :=
  C * (2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2) *
    ∑' r : ℕ, earlyDiscount r * ((2 : ℝ) ^ s) ^ r

/-- The population regret is bounded by the terminal threshold to the weighted tail exponent. -/
public theorem regret_le_power (P : RoutingPopulation X) (K : ℕ) (C s : ℝ)
    (hC : 0 ≤ C) (hs : 0 < s)
    (htail : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C * a ^ s) :
    P.regret K ≤ regretCoefficient C s * marginThreshold K ^ s := by
  have hw (x : X) : 0 ≤ P.weightedMass x := mul_nonneg (P.inputs.nonneg x) (P.penalty_nonneg x)
  have hg (x : X) : 0 ≤ P.margin x := abs_nonneg _
  let F := C * (2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2)
  have hF : 0 ≤ F := by
    dsimp [F]
    positivity
  have hD (r : ℕ) : 0 ≤ earlyDiscount r := by
    unfold earlyDiscount
    split <;> positivity
  let kernel (j : ℕ) (x : X) := Real.exp (-2 * (P.margin x / marginThreshold j) ^ 2)
  calc
    _ ≤ ∑ x, P.weightedMass x *
      (∑ j ∈ Finset.range (K + 1), earlyDiscount (K - j) * kernel j x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (measuredRoutingError_le K (P.shot x)) (hw x)
    _ = ∑ j ∈ Finset.range (K + 1), earlyDiscount (K - j) * ∑ x, P.weightedMass x * kernel j x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ j ∈ Finset.range (K + 1), earlyDiscount (K - j) * (F * marginThreshold j ^ s) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hD _)
      have h := gaussian_margin_sum_le P.weightedMass P.margin C s (marginThreshold j) 2 hw hg hs
        (marginThreshold_pos j) (by norm_num) htail
      convert h using 1
      dsimp [F]
      ring
    _ = F * ∑ j ∈ Finset.range (K + 1), earlyDiscount (K - j) * marginThreshold j ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ F * (marginThreshold K ^ s * ∑' r : ℕ, earlyDiscount r * ((2 : ℝ) ^ s) ^ r) :=
      mul_le_mul_of_nonneg_left (finite_error_power_le K s) hF
    _ = _ := by unfold regretCoefficient; dsimp [F]; ring

/-- The factor after integrating the next-stage reach bound, at the current threshold. -/
@[expose] public noncomputable def reachIntegralCoefficient (C s : ℝ) : ℝ :=
  C * ((2 : ℝ) ^ s + (1 / 2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2))

/-- The scale constant for all reached stages, including the initial stage. -/
@[expose] public noncomputable def reachCoefficient (C s : ℝ) : ℝ :=
  max ((4 : ℝ) ^ s) (reachIntegralCoefficient C s * (2 : ℝ) ^ s)

/-- Each average reach bound at stage `j` is at most the claimed power of its threshold. -/
public theorem mean_reach_le_power (P : RoutingPopulation X) (K j : ℕ) (C s : ℝ)
    (hs : 0 < s) (htail : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C * a ^ s) :
    (∑ x, P.inputs.prob x * reachProbabilityBound K (P.margin x) j) ≤
      reachCoefficient C s * marginThreshold j ^ s := by
  cases j with
  | zero =>
    have h : (4 : ℝ) ^ s * marginThreshold 0 ^ s = 1 := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (marginThreshold_pos 0).le]
      norm_num [marginThreshold]
    simp only [reachProbabilityBound, mul_one, P.inputs.sum_one]
    rw [← h]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (marginThreshold_pos 0).le s)
  | succ j =>
    let b := marginThreshold j
    let ker (x : X) := Real.exp (-(1 / 2 : ℝ) * (P.margin x / b) ^ 2)
    let ind (x : X) := if P.margin x ≤ 2 * b then P.inputs.prob x else 0
    have hpt (x : X) :
        P.inputs.prob x * reachProbabilityBound K (P.margin x) (j + 1) ≤
          ind x + P.inputs.prob x * ker x := by
      by_cases hx : 2 * b < P.margin x
      · simp only [reachProbabilityBound, b] at *
        rw [ite_eq_left hx]
        dsimp [ind, ker, b]
        rw [ite_eq_right (not_le.mpr hx), zero_add]
        apply mul_le_mul_of_nonneg_left _ (P.inputs.nonneg x)
        exact Real.exp_le_exp.mpr (by nlinarith [normalizedMargin_sq_le K j (P.margin x)])
      · have hp : P.margin x ≤ 2 * b := le_of_not_gt hx
        have hprod := mul_nonneg (P.inputs.nonneg x) (Real.exp_nonneg (-(1 / 2 : ℝ) * (P.margin x / b) ^ 2))
        simpa [reachProbabilityBound, b, ind, hp, hx, ker] using hprod
    calc
      _ ≤ (∑ x, ind x) + ∑ x, P.inputs.prob x * ker x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ => hpt x
      _ ≤ C * (2 * b) ^ s + C * b ^ s * (1 / 2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2) :=
        add_le_add (htail (2 * b) (mul_pos (by norm_num) (marginThreshold_pos j)))
          (gaussian_margin_sum_le P.inputs.prob P.margin C s b (1 / 2) P.inputs.nonneg
            (fun _ => abs_nonneg _) hs (marginThreshold_pos j) (by norm_num) htail)
      _ = reachIntegralCoefficient C s * b ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (marginThreshold_pos j).le]
        unfold reachIntegralCoefficient
        ring
      _ = (reachIntegralCoefficient C s * (2 : ℝ) ^ s) * marginThreshold (j + 1) ^ s := by
        dsimp [b]
        rw [marginThreshold_succ j,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (marginThreshold_pos (j + 1)).le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (marginThreshold_pos (j + 1)).le s)

/-- The coefficient of the population expected budget rate. -/
@[expose] public noncomputable def shotCoefficient (C s : ℝ) : ℝ :=
  reachCoefficient C s * (1 / (1 - (2 : ℝ) ^ (s - 2)) ^ 3)

/-- For margin exponents below two, the actual expected budget has the claimed
power rate in the terminal scale. -/
public theorem shots_le_power (P : RoutingPopulation X) (K : ℕ) (C s : ℝ)
    (hs : 0 < s) (hs2 : s < 2)
    (htail : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C * a ^ s) :
    P.shots K ≤ shotCoefficient C s * marginThreshold K ^ (s - 2) := by
  let R := reachCoefficient C s
  have hR : 0 ≤ R := (Real.rpow_nonneg (by norm_num) s).trans (le_max_left _ _)
  calc
    _ ≤ ∑ x, P.inputs.prob x * (∑ j ∈ Finset.range (K + 1),
      (stageShots K j : ℝ) * reachProbabilityBound K (P.margin x) j) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (by simpa only [oriented_trueExpert, measuredRoutingCost, margin] using
          expectedRecordShots_le_conditionalSum K (P.shot x) (trueExpert (P.shot x))) (P.inputs.nonneg x)
    _ = ∑ j ∈ Finset.range (K + 1),
        (stageShots K j : ℝ) * ∑ x, P.inputs.prob x * reachProbabilityBound K (P.margin x) j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ j ∈ Finset.range (K + 1), (stageShots K j : ℝ) * (R * marginThreshold j ^ s) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (mean_reach_le_power P K j C s hs htail) (Nat.cast_nonneg _)
    _ = R * ∑ j ∈ Finset.range (K + 1), (stageShots K j : ℝ) * marginThreshold j ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ R * (marginThreshold K ^ (s - 2) * (1 / (1 - (2 : ℝ) ^ (s - 2)) ^ 3)) :=
      mul_le_mul_of_nonneg_left (finite_shot_power_le K s hs2) hR
    _ = _ := by unfold shotCoefficient; dsimp [R]; ring

end RoutingPopulation
end QuantumMachineLearning.FiniteShotQuantumExpertRouting
