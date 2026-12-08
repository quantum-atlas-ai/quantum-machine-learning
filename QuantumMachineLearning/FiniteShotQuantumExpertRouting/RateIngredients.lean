module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.DyadicStopping
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Charging and testing ingredients for adaptive routing

Expected shot cost is charged to reached stages of the implemented decision. The
triangular schedule has the required inverse-cube geometric bound. For the hard
pair of Born means, the actual binary relative entropy is bounded quadratically.

-/

open scoped BigOperators

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Charging the entire cumulative cost at every reached stage upper bounds the
actual cost of the run. -/
public theorem usedShots_le_stage_charges (K : ℕ) (bits : ℕ → Bool) :
    (usedShots K bits : ℝ) ≤
      ∑ j ∈ Finset.range (K + 1),
        if j ≤ stopStage K bits 0 K then (stageShots K j : ℝ) else 0 := by
  let j := stopStage K bits 0 K
  have hj : j ∈ Finset.range (K + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [j] using (stopStage_bounds K bits 0 K).2))
  have hsum := Finset.single_le_sum
    (s := Finset.range (K + 1))
    (f := fun k => if k ≤ j then (stageShots K k : ℝ) else 0)
    (fun k _ => by split <;> positivity) hj
  simpa [j, usedShots] using hsum

/-- The mass of streams reaching a stage, using the same run that makes the final decision. -/
@[expose] public noncomputable def reachMass {W : Type*} [Fintype W] (K j : ℕ)
    (mass : W → ℝ) (stream : W → ℕ → Bool) : ℝ :=
  ∑ w, if j ≤ stopStage K (stream w) 0 K then mass w else 0

/-- Under every finite nonnegative stream law, expected cost is bounded by the
stage schedule weighted by its actual reach probabilities. -/
public theorem expected_shots_le_stage_charges {W : Type*} [Fintype W] (K : ℕ)
    (mass : W → ℝ) (stream : W → ℕ → Bool) (hmass : ∀ w, 0 ≤ mass w) :
    (∑ w, mass w * (usedShots K (stream w) : ℝ)) ≤
      ∑ j ∈ Finset.range (K + 1), (stageShots K j : ℝ) * reachMass K j mass stream := by
  calc
    _ ≤ ∑ w, mass w * (∑ j ∈ Finset.range (K + 1),
          if j ≤ stopStage K (stream w) 0 K then (stageShots K j : ℝ) else 0) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (usedShots_le_stage_charges K (stream w)) (hmass w)
    _ = _ := by
      simp only [Finset.mul_sum, reachMass]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : j ≤ stopStage K (stream w) 0 K <;> simp [h, mul_comm]

/-- The triangular weight is a binomial coefficient. -/
public theorem remainingWeight_eq_choose (r : ℕ) :
    remainingWeight r = (r + 2).choose 2 := by
  rw [Nat.choose_two_right, show r + 2 - 1 = r + 1 by omega, mul_comm (r + 2),
    ← twice_remainingWeight]
  omega

/-- The finite triangular geometric sum is bounded by the full inverse cube. -/
public theorem sum_remainingWeight_mul_pow_le (K : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (∑ j ∈ Finset.range (K + 1), (remainingWeight j : ℝ) * x ^ j) ≤ 1 / (1 - x) ^ 3 := by
  have hn : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hx1
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 2 hn
  rw [← h.tsum_eq]
  simp_rw [remainingWeight_eq_choose]
  exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)

/-- Binary relative entropy of the laws with success probabilities
`1/2+t` and `1/2-t`, in that order. -/
@[expose] public noncomputable def oppositeBernoulliKL (t : ℝ) : ℝ :=
  (1 / 2 + t) * Real.log ((1 / 2 + t) / (1 / 2 - t)) +
    (1 / 2 - t) * Real.log ((1 / 2 - t) / (1 / 2 + t))

/-- On the hard interval a single shot of the measured diagonal qubit provides
relative entropy at most `16 t²`. -/
public theorem oppositeBernoulliKL_le {t : ℝ} (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4) :
    oppositeBernoulliKL t ≤ 16 * t ^ 2 := by
  have hp : 0 < (1 : ℝ) / 2 + t := by linarith
  have hq : 0 < (1 : ℝ) / 2 - t := by linarith
  have hr : 0 < ((1 : ℝ) / 2 + t) / (1 / 2 - t) := div_pos hp hq
  calc
    oppositeBernoulliKL t =
        (2 * t) * Real.log (((1 : ℝ) / 2 + t) / (1 / 2 - t)) := by
      unfold oppositeBernoulliKL
      rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
      ring
    _ ≤ (2 * t) * ((((1 : ℝ) / 2 + t) / (1 / 2 - t)) - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) (by positivity)
    _ = 4 * t ^ 2 / ((1 : ℝ) / 2 - t) := by
      rw [div_sub_one hq.ne']
      rw [show (1 : ℝ) / 2 + t - (1 / 2 - t) = 2 * t by ring]
      ring
    _ ≤ 16 * t ^ 2 := (div_le_iff₀ hq).mpr (by
      have ht' : 0 ≤ (1 : ℝ) / 4 - t := sub_nonneg.mpr hquarter
      nlinarith [mul_nonneg (sq_nonneg t) ht'])

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
