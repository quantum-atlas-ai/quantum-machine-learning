module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.DyadicStopping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable dyadic threshold rule with a prescribed schedule

A deterministic nondecreasing sequence specifies cumulative record lengths.
The crossing comparison and the decision use integers, with no access to
measurements past the charged prefix.

-/

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Positive, nondecreasing cumulative counts for the dyadic threshold test. -/
public structure ScheduledShots where
  shots : ℕ → ℕ
  positive : ∀ j, 0 < shots j
  increasing : Monotone shots

namespace ScheduledShots

/-- Integer test for the empirical margin to be at least `2 ^ (-(j+2))`. -/
@[expose] public def crosses (schedule : ScheduledShots) (j : ℕ) (bits : ℕ → Bool) : Bool :=
  let n := schedule.shots j
  let s := prefixSuccesses bits n
  decide (n ≤ 2 ^ (j + 1) * ((2 : ℤ) * (s : ℤ) - (n : ℤ)).natAbs)

/-- First crossing at or after `j`, or the last stage when the search is exhausted. -/
@[expose] public def stopStage (schedule : ScheduledShots) (bits : ℕ → Bool) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | fuel + 1 => if crosses schedule j bits then j else stopStage schedule bits (j + 1) fuel

/-- The expert selected at the first crossing, with ties assigned to the positive expert. -/
@[expose] public def selectExpert (schedule : ScheduledShots) (K : ℕ) (bits : ℕ → Bool) : Bool :=
  let n := schedule.shots (stopStage schedule bits 0 K)
  decide (n ≤ 2 * prefixSuccesses bits n)

/-- Total shots charged for that same decision. -/
@[expose] public def usedShots (schedule : ScheduledShots) (K : ℕ) (bits : ℕ → Bool) : ℕ :=
  schedule.shots (stopStage schedule bits 0 K)

/-- Every return stage is within the stages available to the current call. -/
public theorem stopStage_bounds (schedule : ScheduledShots) (bits : ℕ → Bool) (j fuel : ℕ) :
    j ≤ stopStage schedule bits j fuel ∧ stopStage schedule bits j fuel ≤ j + fuel := by
  induction fuel generalizing j with
  | zero => simp [stopStage]
  | succ fuel ih =>
    simp only [stopStage]
    split
    · omega
    · have h := ih (j + 1)
      omega

/-- A strictly early return is justified by a crossing at the actual return stage. -/
public theorem crosses_of_stopStage_lt (schedule : ScheduledShots) (bits : ℕ → Bool) (j fuel : ℕ)
    (h : stopStage schedule bits j fuel < j + fuel) :
    crosses schedule (stopStage schedule bits j fuel) bits = true := by
  induction fuel generalizing j with
  | zero => simp [stopStage] at h
  | succ fuel ih =>
    cases he : crosses schedule j bits with
    | false =>
      simp [stopStage, he] at h ⊢
      exact ih (j + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using h)
    | true => simp [stopStage, he]

/-- The rule did not cross at any stage it passed through. -/
public theorem notCross_before_stopStage (schedule : ScheduledShots) (bits : ℕ → Bool) (j fuel k : ℕ)
    (hleft : j ≤ k) (hright : k < stopStage schedule bits j fuel) :
    crosses schedule k bits = false := by
  induction fuel generalizing j with
  | zero => simp [stopStage] at hright; omega
  | succ fuel ih =>
    cases hc : crosses schedule j bits with
    | true =>
      simp [stopStage, hc] at hright
      omega
    | false =>
      by_cases h : k = j
      · simpa [h] using hc
      · simp [stopStage, hc] at hright
        exact ih (j + 1) (by omega) hright

/-- The empirical Bernoulli mean of the same stream prefix used by the decision. -/
@[expose] public noncomputable def empiricalMean (schedule : ScheduledShots) (j : ℕ) (bits : ℕ → Bool) : ℝ :=
  (prefixSuccesses bits (schedule.shots j) : ℝ) / (schedule.shots j : ℝ)

/-- The integer crossing test implements the stated real margin threshold exactly. -/
public theorem crosses_eq_true_iff (schedule : ScheduledShots) (j : ℕ) (bits : ℕ → Bool) :
    crosses schedule j bits = true ↔ marginThreshold j ≤ |empiricalMean schedule j bits - 1 / 2| := by
  dsimp [crosses, marginThreshold, empiricalMean]
  rw [decide_eq_true_eq]
  set n := schedule.shots j
  set s := prefixSuccesses bits n
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (schedule.positive j)
  have he : (s : ℝ) / (n : ℝ) - 1 / 2 =
      (2 * (s : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by field_simp
  rw [he, abs_div, abs_of_pos (show 0 < 2 * (n : ℝ) by positivity)]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (j + 2)) (by positivity)]
  have hc :
      (n ≤ 2 ^ (j + 1) * ((2 : ℤ) * (s : ℤ) - (n : ℤ)).natAbs) ↔
        (n : ℝ) ≤ 2 ^ (j + 1) * |2 * (s : ℝ) - (n : ℝ)| := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_natAbs,
      Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
  rw [hc]
  rw [show (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ (j + 1) * 2 from pow_succ _ _]
  rw [one_mul, show |2 * (s : ℝ) - (n : ℝ)| * (2 ^ (j + 1) * 2) =
    2 * (2 ^ (j + 1) * |2 * (s : ℝ) - (n : ℝ)|) by ring]
  constructor <;> intro h <;> linarith only [h]

/-- A prefix count only uses bits in its specified range. -/
private theorem prefixSuccesses_congr (bits other : ℕ → Bool) (n : ℕ)
    (h : ∀ i < n, bits i = other i) :
    prefixSuccesses bits n = prefixSuccesses other n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-- If a second stream agrees through the actual cost, it follows the same stopping path. -/
public theorem stopStage_eq_of_agree (schedule : ScheduledShots) (bits other : ℕ → Bool) (j fuel : ℕ)
    (h : ∀ i < schedule.shots (stopStage schedule bits j fuel), bits i = other i) :
    stopStage schedule bits j fuel = stopStage schedule other j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    have hstep := schedule.increasing (stopStage_bounds schedule bits j (fuel + 1)).1
    have hc : crosses schedule j bits = crosses schedule j other := by
      dsimp only [crosses]
      rw [prefixSuccesses_congr bits other (schedule.shots j)
        (fun i hi => h i (lt_of_lt_of_le hi hstep))]
    cases hb : crosses schedule j bits with
    | false =>
      have ho : crosses schedule j other = false := hc.symm.trans hb
      simpa [stopStage, hb, ho] using
        ih (j + 1) (by simpa [stopStage, hb] using h)
    | true =>
      have ho : crosses schedule j other = true := hc.symm.trans hb
      simp [stopStage, hb, ho]

/-- Agreement through the returned shot count fixes both the output and the charge. -/
public theorem decision_and_cost_eq_of_agree (schedule : ScheduledShots) (K : ℕ) (bits other : ℕ → Bool)
    (h : ∀ i < usedShots schedule K bits, bits i = other i) :
    selectExpert schedule K bits = selectExpert schedule K other ∧ usedShots schedule K bits = usedShots schedule K other := by
  have hs := stopStage_eq_of_agree schedule bits other 0 K h
  have hn : usedShots schedule K bits = usedShots schedule K other := by simp only [usedShots, hs]
  refine ⟨?_, hn⟩
  change decide (usedShots schedule K bits ≤ 2 * prefixSuccesses bits (usedShots schedule K bits)) =
    decide (usedShots schedule K other ≤ 2 * prefixSuccesses other (usedShots schedule K other))
  rw [← hn, prefixSuccesses_congr bits other (usedShots schedule K bits) h]

/-- The same execution costs at most the last scheduled record length. -/
public theorem usedShots_le_terminal (schedule : ScheduledShots) (K : ℕ) (bits : ℕ → Bool) :
    usedShots schedule K bits ≤ schedule.shots K := by
  exact schedule.increasing (by simpa using (stopStage_bounds schedule bits 0 K).2)

end ScheduledShots

/-- The cumulative linear allocation used at and above the critical margin exponent. -/
@[expose] public def linearShots (A K j : ℕ) : ℕ :=
  A * (4 ^ (j + 2) * (K - j + 1))

/-- The linear schedule increases, including when only the terminal multiplier remains. -/
public theorem linearShots_mono (A K : ℕ) : Monotone (linearShots A K) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold linearShots
  apply Nat.mul_le_mul_left
  have hp : (4 : ℕ) ^ (j + 1 + 2) = 4 ^ (j + 2) * 4 := by
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]
  rw [hp, mul_assoc]
  apply Nat.mul_le_mul_left
  omega

/-- The linear schedule specifies positive shot counts whenever its coefficient is positive. -/
@[expose] public def linearSchedule (A K : ℕ) (hA : 0 < A) : ScheduledShots where
  shots := linearShots A K
  positive j := Nat.mul_pos hA (Nat.mul_pos (by positivity) (by omega))
  increasing := linearShots_mono A K

/-- A linear-schedule decision has a deterministic worst-input cap at the terminal count. -/
public theorem linear_usedShots_le (A K : ℕ) (hA : 0 < A) (bits : ℕ → Bool) :
    (linearSchedule A K hA).usedShots K bits ≤ A * 4 ^ (K + 2) := by
  simpa [linearSchedule, linearShots] using
    (linearSchedule A K hA).usedShots_le_terminal K bits

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
