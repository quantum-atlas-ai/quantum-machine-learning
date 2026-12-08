module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.PopulationRouting
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.ScheduledRecord
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical and supercritical upper bounds on a finite population

The linear schedule charges actual stopped lengths. Both the conditional error and
the conditional expected cost refer to one terminal-length independent shot record.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The linear stage count in units of the inverse squared threshold. -/
public theorem linearShots_mul_threshold_sq (A K j : ℕ) :
    (linearShots A K j : ℝ) * marginThreshold j ^ 2 = (A : ℝ) * ((K - j : ℕ) + 1) := by
  unfold linearShots marginThreshold
  push_cast
  rw [show (4 : ℝ) ^ (j + 2) = ((2 : ℝ) ^ (j + 2)) ^ 2 by
    rw [← pow_mul, Nat.mul_comm (j + 2), pow_mul]
    norm_num]
  field_simp

/-- Every linear stage takes at least the inverse square threshold number of shots. -/
public theorem baseline_le_linearShots (A K j : ℕ) (hA : 0 < A) :
    stageShots 0 j ≤ linearShots A K j := by
  have h : 1 ≤ A := hA
  unfold linearShots
  simp only [stageShots, Nat.zero_sub, remainingWeight, mul_one]
  calc
    _ ≤ A * 4 ^ (j + 2) := by simpa using Nat.mul_le_mul_right (4 ^ (j + 2)) h
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Ratio of successive levels after integrating the early crossing discount. -/
@[expose] public noncomputable def linearErrorRatio (A : ℕ) (γ : ℝ) : ℝ :=
  Real.exp (-2 * (A : ℝ)) * (2 : ℝ) ^ γ

/-- The linear rule's conditional wrong-expert probability on its independent record. -/
@[expose] public noncomputable def linearError (A K : ℕ) (hA : 0 < A) (p : FinDist Bool) : ℝ :=
  let sch := linearSchedule A K hA
  p.probEvent (fun s : Fin (sch.shots K) → Bool =>
    sch.selectExpert K (streamFromRecord s) ≠ trueExpert p)

/-- The same linear rule's conditional charge of its actual stopped record. -/
@[expose] public noncomputable def linearCost (A K : ℕ) (hA : 0 < A) (p : FinDist Bool) : ℝ :=
  let sch := linearSchedule A K hA
  ∑ s : Fin (sch.shots K) → Bool, p.probOf s * (sch.usedShots K (streamFromRecord s) : ℝ)

/-- The Hoeffding tail at one stage splits into its discount and its scale-dependent margin kernel. -/
private theorem linear_stage_kernel (A K j : ℕ) (hA : 0 < A) (g : ℝ) (hg : 0 ≤ g) :
    Real.exp (-2 * (linearShots A K j : ℝ) * (g + if j < K then marginThreshold j else 0) ^ 2) ≤
      (Real.exp (-2 * (A : ℝ))) ^ (K - j) * Real.exp (-2 * (g / marginThreshold j) ^ 2) := by
  have hb := marginThreshold_pos j
  have hbase := normalizedMargin_sq_le 0 j g
  have hmon : (stageShots 0 j : ℝ) * g ^ 2 ≤ (linearShots A K j : ℝ) * g ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (baseline_le_linearShots A K j hA)) (sq_nonneg _)
  have hsq := hbase.trans hmon
  by_cases hj : j < K
  · simp only [hj, ite_true]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcross : g ^ 2 + marginThreshold j ^ 2 ≤ (g + marginThreshold j) ^ 2 := by
      nlinarith [mul_nonneg hg hb.le]
    have hprod := mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg (α := ℝ) (linearShots A K j))
    have hscale := linearShots_mul_threshold_sq A K j
    nlinarith [Nat.cast_nonneg (α := ℝ) A]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hj), pow_zero, one_mul]
    simp only [hj, ite_false, add_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- The conditional error of the actual linear stopping decision obeys the discounted kernels. -/
public theorem linearError_le (A K : ℕ) (hA : 0 < A) (p : FinDist Bool) :
    linearError A K hA p ≤ ∑ j ∈ Finset.range (K + 1),
      (Real.exp (-2 * (A : ℝ))) ^ (K - j) *
        Real.exp (-2 * (bernoulliMargin p / marginThreshold j) ^ 2) := by
  by_cases hg : 0 < bernoulliMargin p
  · have h := (linearSchedule A K hA).rejectCorrect_le_stageSum K p (trueExpert p)
      (by rwa [oriented_trueExpert])
    rw [oriented_trueExpert] at h
    change linearError A K hA p ≤ ∑ j : Fin (K + 1),
      Real.exp (-2 * (linearShots A K j : ℝ) *
        (bernoulliMargin p + if (j : ℕ) < K then marginThreshold j else 0) ^ 2) at h
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Real.exp (-2 * (linearShots A K j : ℝ) *
        (bernoulliMargin p + if j < K then marginThreshold j else 0) ^ 2))] at h
    exact h.trans (Finset.sum_le_sum fun j _ => linear_stage_kernel A K j hA _ (abs_nonneg _))
  · have hz : bernoulliMargin p = 0 := le_antisymm (le_of_not_gt hg) (abs_nonneg _)
    have hp : linearError A K hA p ≤ 1 := by
      unfold linearError FinDist.probEvent
      calc
        _ ≤ ∑ s : Fin ((linearSchedule A K hA).shots K) → Bool, p.probOf s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ =>
            Finset.prod_nonneg fun i _ => p.nonneg (s i))
        _ = 1 := p.sum_probOf _
    have hterm := Finset.single_le_sum
      (s := Finset.range (K + 1)) (f := fun j => (Real.exp (-2 * (A : ℝ))) ^ (K - j) *
        Real.exp (-2 * (bernoulliMargin p / marginThreshold j) ^ 2))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))
    exact hp.trans (by simpa [hz] using hterm)

/-- The discounted dyadic powers sum to a fixed multiple of the terminal margin power. -/
public theorem linear_error_power_le (A K : ℕ) (γ : ℝ) (hr : linearErrorRatio A γ < 1) :
    (∑ j ∈ Finset.range (K + 1), (Real.exp (-2 * (A : ℝ))) ^ (K - j) * marginThreshold j ^ γ) ≤
      marginThreshold K ^ γ * (1 / (1 - linearErrorRatio A γ)) := by
  have he :
      (∑ j ∈ Finset.range (K + 1), (Real.exp (-2 * (A : ℝ))) ^ (K - j) * marginThreshold j ^ γ) =
        marginThreshold K ^ γ * ∑ r ∈ Finset.range (K + 1), linearErrorRatio A γ ^ r := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun r : ℕ =>
      marginThreshold K ^ γ * linearErrorRatio A γ ^ r)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [marginThreshold_rpow_eq_terminal_mul K j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [show K + 1 - 1 - j = K - j by omega, linearErrorRatio, mul_pow]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (marginThreshold_pos K).le _)
  have hn : 0 ≤ linearErrorRatio A γ := by unfold linearErrorRatio; positivity
  have h := hasSum_geometric_of_lt_one hn hr
  rw [one_div, ← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)

/-- Linear reach is bounded by the baseline independent-record reach kernel. -/
public theorem linear_reach_le (A K : ℕ) (hA : 0 < A) (g : ℝ) (j : ℕ) :
    (linearSchedule A K hA).reachProbabilityBound g j ≤ reachProbabilityBound 0 g j := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    simp only [ScheduledShots.reachProbabilityBound, reachProbabilityBound]
    split
    · apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ).mpr (baseline_le_linearShots A K j hA)) (sq_nonneg (g / 2))
      change -2 * (linearShots A K j : ℝ) * (g / 2) ^ 2 ≤
        -2 * (stageShots 0 j : ℝ) * (g / 2) ^ 2
      linarith only [h]
    · rfl

namespace RoutingPopulation

variable {X : Type} [Fintype X]

/-- Weighted population error of the implemented linear schedule. -/
@[expose] public noncomputable def linearRegret (P : RoutingPopulation X)
    (A K : ℕ) (hA : 0 < A) : ℝ :=
  ∑ x, P.weightedMass x * linearError A K hA (P.shot x)

/-- Expected stopped shot cost of the implemented linear schedule. -/
@[expose] public noncomputable def linearBudget (P : RoutingPopulation X)
    (A K : ℕ) (hA : 0 < A) : ℝ :=
  ∑ x, P.inputs.prob x * linearCost A K hA (P.shot x)

/-- A gamma tail yields the terminal margin power for the actual linear stopping decision. -/
public theorem linearRegret_le_power (P : RoutingPopulation X) (A K : ℕ) (hA : 0 < A)
    (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hRatio : linearErrorRatio A γ < 1)
    (htail : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C * a ^ γ) :
    P.linearRegret A K hA ≤
      (C * (2 : ℝ) ^ (-(γ / 2)) * Real.Gamma (1 + γ / 2) / (1 - linearErrorRatio A γ)) *
        marginThreshold K ^ γ := by
  have hw (x : X) : 0 ≤ P.weightedMass x := mul_nonneg (P.inputs.nonneg x) (P.penalty_nonneg x)
  let F := C * (2 : ℝ) ^ (-(γ / 2)) * Real.Gamma (1 + γ / 2)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let D := Real.exp (-2 * (A : ℝ))
  let kernel (j : ℕ) (x : X) := Real.exp (-2 * (P.margin x / marginThreshold j) ^ 2)
  calc
    _ ≤ ∑ x, P.weightedMass x * (∑ j ∈ Finset.range (K + 1), D ^ (K - j) * kernel j x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (linearError_le A K hA (P.shot x)) (hw x)
    _ = ∑ j ∈ Finset.range (K + 1), D ^ (K - j) * ∑ x, P.weightedMass x * kernel j x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ j ∈ Finset.range (K + 1), D ^ (K - j) * (F * marginThreshold j ^ γ) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      have h := gaussian_margin_sum_le P.weightedMass P.margin C γ (marginThreshold j) 2 hw
        (fun _ => abs_nonneg _) hγ (marginThreshold_pos j) (by norm_num) htail
      convert h using 1
      dsimp [F]
      ring
    _ = F * ∑ j ∈ Finset.range (K + 1), D ^ (K - j) * marginThreshold j ^ γ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ F * (marginThreshold K ^ γ * (1 / (1 - linearErrorRatio A γ))) :=
      mul_le_mul_of_nonneg_left (linear_error_power_le A K γ hRatio) hF
    _ = _ := by dsimp [F]; ring

/-- The actual expected charge can be controlled using the same margin integration as the baseline. -/
public theorem linearBudget_le_stageSum (P : RoutingPopulation X) (A K : ℕ) (hA : 0 < A)
    (C α : ℝ) (hα : 0 < α)
    (htail : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C * a ^ α) :
    P.linearBudget A K hA ≤ reachCoefficient C α *
      ∑ j ∈ Finset.range (K + 1), (linearShots A K j : ℝ) * marginThreshold j ^ α := by
  let sch := linearSchedule A K hA
  let r (j : ℕ) (x : X) := sch.reachProbabilityBound (P.margin x) j
  calc
    _ ≤ ∑ x, P.inputs.prob x * (∑ j ∈ Finset.range (K + 1), (linearShots A K j : ℝ) * r j x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (by
          have h := sch.expectedRecordShots_le_conditionalSum K (P.shot x) (trueExpert (P.shot x))
          rw [oriented_trueExpert] at h
          exact h) (P.inputs.nonneg x)
    _ = ∑ j ∈ Finset.range (K + 1), (linearShots A K j : ℝ) * ∑ x, P.inputs.prob x * r j x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ j ∈ Finset.range (K + 1),
        (linearShots A K j : ℝ) * (reachCoefficient C α * marginThreshold j ^ α) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans (Finset.sum_le_sum ?_) (mean_reach_le_power P 0 j C α hα htail)
      exact fun x _ => mul_le_mul_of_nonneg_left (linear_reach_le A K hA (P.margin x) j) (P.inputs.nonneg x)
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- At the critical exponent, expected stopped shots grow at most quadratically in the horizon. -/
public theorem linearBudget_critical (P : RoutingPopulation X) (A K : ℕ) (hA : 0 < A) (C : ℝ)
    (htail : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C * a ^ (2 : ℝ)) :
    P.linearBudget A K hA ≤ reachCoefficient C 2 * (A : ℝ) * ((K : ℝ) + 1) ^ 2 := by
  have hC : 0 ≤ reachCoefficient C 2 := (Real.rpow_nonneg (by norm_num) (2 : ℝ)).trans (le_max_left _ _)
  refine (P.linearBudget_le_stageSum A K hA C 2 (by norm_num) htail).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  simp_rw [Real.rpow_two, linearShots_mul_threshold_sq]
  calc
    _ ≤ ∑ _j ∈ Finset.range (K + 1), (A : ℝ) * ((K : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (Nat.sub_le K j)) le_rfl)
        (Nat.cast_nonneg _)
    _ = _ := by simp; ring

/-- Above the critical exponent the decreasing powers of the thresholds form a geometric sequence. -/
private theorem marginThreshold_power_from_zero (j : ℕ) (s : ℝ) :
    marginThreshold j ^ s = marginThreshold 0 ^ s * ((2 : ℝ) ^ (-s)) ^ j := by
  have h := marginThreshold_rpow_eq_terminal_mul j 0 (Nat.zero_le j) s
  simp only [Nat.sub_zero] at h
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_pow, h]
  exact (mul_inv_cancel_right₀ (by positivity : ((2 : ℝ) ^ s) ^ j ≠ 0) _).symm

/-- Above the critical exponent the true expected charge grows at most linearly in the horizon. -/
public theorem linearBudget_supercritical (P : RoutingPopulation X) (A K : ℕ) (hA : 0 < A)
    (C α : ℝ) (hα : 2 < α)
    (htail : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C * a ^ α) :
    P.linearBudget A K hA ≤ reachCoefficient C α * ((A : ℝ) *
      (marginThreshold 0 ^ (α - 2) / (1 - (2 : ℝ) ^ (2 - α)))) * ((K : ℝ) + 1) := by
  have hC : 0 ≤ reachCoefficient C α := (Real.rpow_nonneg (by norm_num) α).trans (le_max_left _ _)
  let r := (2 : ℝ) ^ (2 - α)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let F := (A : ℝ) * ((K : ℝ) + 1) * marginThreshold 0 ^ (α - 2)
  have hF : 0 ≤ F := mul_nonneg (by positivity) (Real.rpow_nonneg (marginThreshold_pos 0).le _)
  refine (P.linearBudget_le_stageSum A K hA C α (by linarith) htail).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ = ∑ j ∈ Finset.range (K + 1), (A : ℝ) * ((K - j : ℕ) + 1) * marginThreshold j ^ (α - 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← linearShots_mul_threshold_sq A K j, Real.rpow_sub (marginThreshold_pos j), Real.rpow_two]
      field_simp [ne_of_gt (marginThreshold_pos j)]
    _ ≤ ∑ j ∈ Finset.range (K + 1), F * r ^ j := by
      apply Finset.sum_le_sum
      intro j _
      rw [marginThreshold_power_from_zero, show -(α - 2) = 2 - α by ring]
      rw [show F * r ^ j = (A : ℝ) * ((K : ℝ) + 1) * (marginThreshold 0 ^ (α - 2) * r ^ j) by
        dsimp [F]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (Nat.sub_le K j)) le_rfl)
          (Nat.cast_nonneg A))
        (mul_nonneg (Real.rpow_nonneg (marginThreshold_pos 0).le _) (pow_nonneg hr j))
    _ = F * ∑ j ∈ Finset.range (K + 1), r ^ j := (Finset.mul_sum ..).symm
    _ ≤ F * (1 / (1 - r)) := by
      apply mul_le_mul_of_nonneg_left _ hF
      have h := hasSum_geometric_of_lt_one hr hr1
      rw [one_div, ← h.tsum_eq]
      exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by dsimp [F, r]; ring

end RoutingPopulation
end QuantumMachineLearning.FiniteShotQuantumExpertRouting
