module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.LinearPopulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Critical sampling with a hidden margin and a known positive floor

The precision index P can exceed the terminal scale K. In that case
the known floor means an erroneous terminal decision still has the
extra exponential discount from the unused dyadic levels.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Failure probability of the prefix rule with separate precision and scale. -/
@[expose] public noncomputable def precisionError (A P K : ℕ) (hA : 0 < A)
    (p : FinDist Bool) : ℝ :=
  let sch := linearSchedule A P hA
  p.probEvent (fun s : Fin (sch.shots K) → Bool =>
    sch.selectExpert K (streamFromRecord s) ≠ trueExpert p)

/-- The actual charge of that same stopped prefix. -/
@[expose] public noncomputable def precisionCost (A P K : ℕ) (hA : 0 < A)
    (p : FinDist Bool) : ℝ :=
  let sch := linearSchedule A P hA
  ∑ s : Fin (sch.shots K) → Bool, p.probOf s * (sch.usedShots K (streamFromRecord s) : ℝ)

/-- A known margin floor preserves the extra confidence multiplier even at the terminal stage. -/
private theorem precisionStage_kernel (A P K j : ℕ) (hA : 0 < A)
    (hj : j ≤ K) (hKP : K ≤ P) (g : ℝ) (hg : 0 ≤ g)
    (hfloor : K < P → marginThreshold K ≤ g) :
    Real.exp (-2 * (linearShots A P j : ℝ) * (g + if j < K then marginThreshold j else 0) ^ 2) ≤
      (Real.exp (-2 * (A : ℝ))) ^ (P - j) *
        Real.exp (-2 * (g / marginThreshold j) ^ 2) := by
  have hb := marginThreshold_pos j
  have hbase := normalizedMargin_sq_le 0 j g
  have hmon : (stageShots 0 j : ℝ) * g ^ 2 ≤ (linearShots A P j : ℝ) * g ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (baseline_le_linearShots A P j hA)) (sq_nonneg _)
  have hsq := hbase.trans hmon
  have hscale := linearShots_mul_threshold_sq A P j
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hj' : j < K
  · simp only [hj', ite_true]
    have hcross : g ^ 2 + marginThreshold j ^ 2 ≤ (g + marginThreshold j) ^ 2 := by
      nlinarith [mul_nonneg hg hb.le]
    have hprod := mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg (α := ℝ) (linearShots A P j))
    nlinarith [Nat.cast_nonneg (α := ℝ) A]
  · have heq : j = K := le_antisymm hj (le_of_not_gt hj')
    subst j
    simp only [lt_self_iff_false, ite_false, add_zero]
    rcases eq_or_lt_of_le hKP with heq | hlt
    · subst P
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
      linarith only [hsq]
    · have hu : 1 ≤ (g / marginThreshold K) ^ 2 := by
        have h : 1 ≤ g / marginThreshold K := (le_div_iff₀ hb).2 (by simpa only [one_mul] using hfloor hlt)
        nlinarith [sq_nonneg (g / marginThreshold K - 1)]
      have hA₁ : 1 ≤ (A : ℝ) := by exact_mod_cast hA
      have hrearrange :
          (linearShots A P K : ℝ) * g ^ 2 =
          ((A : ℝ) * ((P - K : ℕ) + 1)) * (g / marginThreshold K) ^ 2 := by
        rw [← hscale]
        field_simp
      rw [show -2 * (linearShots A P K : ℝ) * g ^ 2 =
        -2 * ((linearShots A P K : ℝ) * g ^ 2) by ring, hrearrange]
      have hprod := mul_le_mul_of_nonneg_left hu (show 0 ≤ (A : ℝ) * (P - K : ℕ) by positivity)
      have hprod₁ := mul_le_mul_of_nonneg_right hA₁ (sq_nonneg (g / marginThreshold K))
      nlinarith only [hprod, hprod₁]

/-- On the actual iid Bernoulli record the error obeys the separately discounted stages. -/
public theorem precisionError_le (A P K : ℕ) (hA : 0 < A) (hKP : K ≤ P)
    (p : FinDist Bool) (hg : 0 < bernoulliMargin p)
    (hfloor : K < P → marginThreshold K ≤ bernoulliMargin p) :
    precisionError A P K hA p ≤ ∑ j ∈ Finset.range (P + 1),
      (Real.exp (-2 * (A : ℝ))) ^ (P - j) *
        Real.exp (-2 * (bernoulliMargin p / marginThreshold j) ^ 2) := by
  have h := (linearSchedule A P hA).rejectCorrect_le_stageSum K p (trueExpert p) (by rwa [oriented_trueExpert])
  rw [oriented_trueExpert] at h
  change precisionError A P K hA p ≤ ∑ j : Fin (K + 1),
    Real.exp (-2 * (linearShots A P j : ℝ) *
      (bernoulliMargin p + if (j : ℕ) < K then marginThreshold j else 0) ^ 2) at h
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    Real.exp (-2 * (linearShots A P j : ℝ) *
      (bernoulliMargin p + if j < K then marginThreshold j else 0) ^ 2))] at h
  refine h.trans ((Finset.sum_le_sum fun j hj =>
    precisionStage_kernel A P K j hA (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      hKP (bernoulliMargin p) hg.le hfloor).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.succ_le_succ hKP)) (fun j _ _ => by positivity)

namespace RoutingPopulation

variable {X : Type} [Fintype X]

/-- Population regret of the actual stopping decision with a separate precision index. -/
@[expose] public noncomputable def precisionRegret (Q : RoutingPopulation X)
    (A P K : ℕ) (hA : 0 < A) : ℝ :=
  ∑ x, Q.weightedMass x * precisionError A P K hA (Q.shot x)

/-- Population cost of that same stopping decision and charge. -/
@[expose] public noncomputable def precisionBudget (Q : RoutingPopulation X)
    (A P K : ℕ) (hA : 0 < A) : ℝ :=
  ∑ x, Q.inputs.prob x * precisionCost A P K hA (Q.shot x)

/-- Weighted-tail integration gives precision-scale error rather than a terminal-scale floor. -/
public theorem precisionRegret_le (Q : RoutingPopulation X) (A P K : ℕ) (hA : 0 < A) (hKP : K ≤ P)
    (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) (hRatio : linearErrorRatio A s < 1)
    (htail : ∀ t > 0, marginMass Q.weightedMass Q.margin t ≤ C * t ^ s)
    (hpos : ∀ x, 0 < Q.margin x) (hfloor : K < P → ∀ x, marginThreshold K ≤ Q.margin x) :
    Q.precisionRegret A P K hA ≤
      (C * (2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2) / (1 - linearErrorRatio A s)) *
        marginThreshold P ^ s := by
  have hw (x : X) : 0 ≤ Q.weightedMass x := mul_nonneg (Q.inputs.nonneg x) (Q.penalty_nonneg x)
  let F := C * (2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let D := Real.exp (-2 * (A : ℝ))
  let kernel (j : ℕ) (x : X) := Real.exp (-2 * (Q.margin x / marginThreshold j) ^ 2)
  calc
    _ ≤ ∑ x, Q.weightedMass x * (∑ j ∈ Finset.range (P + 1), D ^ (P - j) * kernel j x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (precisionError_le A P K hA hKP (Q.shot x) (hpos x) (fun h => hfloor h x)) (hw x)
    _ = ∑ j ∈ Finset.range (P + 1), D ^ (P - j) * ∑ x, Q.weightedMass x * kernel j x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ j ∈ Finset.range (P + 1), D ^ (P - j) * (F * marginThreshold j ^ s) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      have h := gaussian_margin_sum_le Q.weightedMass Q.margin C s (marginThreshold j) 2 hw
        (fun _ => abs_nonneg _) hs (marginThreshold_pos j) (by norm_num) htail
      convert h using 1
      dsimp [F]
      ring
    _ = F * ∑ j ∈ Finset.range (P + 1), D ^ (P - j) * marginThreshold j ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ F * (marginThreshold P ^ s * (1 / (1 - linearErrorRatio A s))) :=
      mul_le_mul_of_nonneg_left (linear_error_power_le A P s hRatio) hF
    _ = _ := by dsimp [F]; ring

/-- Keeping only K+1 scales makes the expected critical charge linear in
the precision index after reaching the last possible margin scale. -/
public theorem precisionBudget_critical (Q : RoutingPopulation X) (A P K : ℕ) (hA : 0 < A)
    (C : ℝ) (htail : ∀ t > 0, marginMass Q.inputs.prob Q.margin t ≤ C * t ^ (2 : ℝ)) :
    Q.precisionBudget A P K hA ≤ reachCoefficient C 2 * (A : ℝ) * ((P : ℝ) + 1) * ((K : ℝ) + 1) := by
  let sch := linearSchedule A P hA
  let r (j : ℕ) (x : X) := sch.reachProbabilityBound (Q.margin x) j
  have hc : 0 ≤ reachCoefficient C 2 :=
    (Real.rpow_nonneg (by norm_num) (2 : ℝ)).trans (le_max_left _ _)
  calc
    _ ≤ ∑ x, Q.inputs.prob x * (∑ j ∈ Finset.range (K + 1), (linearShots A P j : ℝ) * r j x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (by
          have h := sch.expectedRecordShots_le_conditionalSum K (Q.shot x) (trueExpert (Q.shot x))
          rw [oriented_trueExpert] at h
          exact h) (Q.inputs.nonneg x)
    _ = ∑ j ∈ Finset.range (K + 1), (linearShots A P j : ℝ) * ∑ x, Q.inputs.prob x * r j x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ j ∈ Finset.range (K + 1),
        (linearShots A P j : ℝ) * (reachCoefficient C 2 * marginThreshold j ^ (2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans (Finset.sum_le_sum ?_) (mean_reach_le_power Q 0 j C 2 (by norm_num) htail)
      exact fun x _ => mul_le_mul_of_nonneg_left (linear_reach_le A P hA (Q.margin x) j) (Q.inputs.nonneg x)
    _ = reachCoefficient C 2 * (∑ j ∈ Finset.range (K + 1),
        (A : ℝ) * ((P - j : ℕ) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.rpow_two, show (linearShots A P j : ℝ) *
        (reachCoefficient C 2 * marginThreshold j ^ 2) =
          reachCoefficient C 2 * ((linearShots A P j : ℝ) * marginThreshold j ^ 2) by ring,
        linearShots_mul_threshold_sq]
    _ ≤ reachCoefficient C 2 * (∑ _j ∈ Finset.range (K + 1), (A : ℝ) * ((P : ℝ) + 1)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (Nat.sub_le P j)) le_rfl)
        (Nat.cast_nonneg _)
    _ = _ := by simp; ring

/-- The floor-capped execution satisfies both shot budgets and the precision risk bound
using one independently drawn record per input. -/
public theorem hiddenCritical_rule (Q : RoutingPopulation X) (A P J : ℕ) (hA : 0 < A)
    (C₀ C₁ s : ℝ) (hC₁ : 0 ≤ C₁) (hs : 0 < s) (hRatio : linearErrorRatio A s < 1)
    (htail : ∀ t > 0, marginMass Q.inputs.prob Q.margin t ≤ C₀ * t ^ (2 : ℝ))
    (hweighted : ∀ t > 0, marginMass Q.weightedMass Q.margin t ≤ C₁ * t ^ s)
    (hfloor : ∀ x, marginThreshold J ≤ Q.margin x) :
    let K := min P J
    Q.precisionBudget A P K hA ≤ reachCoefficient C₀ 2 * (A : ℝ) * ((P : ℝ) + 1) * ((K : ℝ) + 1) ∧
    (∀ bits, (linearSchedule A P hA).usedShots K bits ≤ A * (4 ^ (K + 2) * (P - K + 1))) ∧
    Q.precisionRegret A P K hA ≤
      (C₁ * (2 : ℝ) ^ (-(s / 2)) * Real.Gamma (1 + s / 2) / (1 - linearErrorRatio A s)) *
        marginThreshold P ^ s := by
  let K := min P J
  have hKP : K ≤ P := min_le_left _ _
  refine ⟨Q.precisionBudget_critical A P K hA C₀ htail,
    fun bits => (linearSchedule A P hA).usedShots_le_terminal K bits, ?_⟩
  refine Q.precisionRegret_le A P K hA hKP C₁ s hC₁ hs hRatio hweighted
    (fun x => (marginThreshold_pos J).trans_le (hfloor x)) ?_
  intro hlt x
  have hKJ : K = J := by dsimp [K] at *; omega
  rw [hKJ]
  exact hfloor x

end RoutingPopulation
end QuantumMachineLearning.FiniteShotQuantumExpertRouting
