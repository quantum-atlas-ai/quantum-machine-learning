module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dyadic stopping for a binary measured router

The implementation uses integer comparisons for the empirical sign and the empirical
distance from one half. The same run fixes both the returned expert and the shot ledger.

-/

open scoped BigOperators

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Triangular weight at distance `r` from the terminal stage. -/
@[expose] public def remainingWeight : ℕ → ℕ
  | 0 => 1
  | r + 1 => remainingWeight r + (r + 2)

/-- Cumulative budget at stage `j` of the rule that ends at stage `K`. -/
@[expose] public def stageShots (K j : ℕ) : ℕ :=
  4 ^ (j + 2) * remainingWeight (K - j)

/-- Number of successful measurements among the first `n` bits of the stream. -/
@[expose] public def prefixSuccesses (bits : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if bits i then 1 else 0

/-- Integer test for the empirical margin to be at least `2 ^ (-(j+2))`. -/
@[expose] public def crosses (K j : ℕ) (bits : ℕ → Bool) : Bool :=
  let n := stageShots K j
  let s := prefixSuccesses bits n
  decide (n ≤ 2 ^ (j + 1) * ((2 : ℤ) * (s : ℤ) - (n : ℤ)).natAbs)

/-- First crossing at or after `j`, or the last stage when the search is exhausted. -/
@[expose] public def stopStage (K : ℕ) (bits : ℕ → Bool) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | fuel + 1 => if crosses K j bits then j else stopStage K bits (j + 1) fuel

/-- The expert selected at the first crossing, with ties assigned to the positive expert. -/
@[expose] public def selectExpert (K : ℕ) (bits : ℕ → Bool) : Bool :=
  let n := stageShots K (stopStage K bits 0 K)
  decide (n ≤ 2 * prefixSuccesses bits n)

/-- Total shots charged for that same decision. -/
@[expose] public def usedShots (K : ℕ) (bits : ℕ → Bool) : ℕ :=
  stageShots K (stopStage K bits 0 K)

/-- The triangular schedule multiplier is positive. -/
public theorem remainingWeight_pos (r : ℕ) : 0 < remainingWeight r := by
  cases r <;> simp [remainingWeight]

/-- The triangular weight is the closed-form multiplier of the research schedule. -/
public theorem twice_remainingWeight (r : ℕ) :
    2 * remainingWeight r = (r + 1) * (r + 2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    simp only [remainingWeight]
    calc
      2 * (remainingWeight r + (r + 2)) =
          2 * remainingWeight r + 2 * (r + 2) := by ring
      _ = (r + 1 + 1) * (r + 1 + 2) := by rw [ih]; ring

/-- Increasing the remaining distance by one adds at most three present weights. -/
private theorem increment_le (r : ℕ) : r + 2 ≤ 3 * remainingWeight r := by
  induction r with
  | zero => decide
  | succ r ih =>
    simp only [remainingWeight]
    omega

/-- Every stage charges a positive number of measurements. -/
public theorem stageShots_pos (K j : ℕ) : 0 < stageShots K j := by
  exact Nat.mul_pos (pow_pos (by decide) _) (remainingWeight_pos _)

/-- The cumulative schedule grows monotonically as the routine moves between stages. -/
public theorem stageShots_mono (K : ℕ) : Monotone (stageShots K) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold stageShots
  have hp : (4 : ℕ) ^ (j + 1 + 2) = 4 ^ (j + 2) * 4 := by
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]
  rw [hp, mul_assoc]
  apply Nat.mul_le_mul_left
  by_cases hj : j < K
  · have hs : K - j = (K - (j + 1)) + 1 := by omega
    rw [hs, remainingWeight]
    have hi := increment_le (K - (j + 1))
    omega
  · have hsj : K - j = 0 := by omega
    have hsj1 : K - (j + 1) = 0 := by omega
    rw [hsj, hsj1]
    simp [remainingWeight]

/-- The last stage costs exactly the inverse square of its dyadic margin. -/
public theorem stageShots_terminal (K : ℕ) : stageShots K K = 4 ^ (K + 2) := by
  simp [stageShots, remainingWeight]

/-- Every return stage is within the stages available to the current call. -/
public theorem stopStage_bounds (K : ℕ) (bits : ℕ → Bool) (j fuel : ℕ) :
    j ≤ stopStage K bits j fuel ∧ stopStage K bits j fuel ≤ j + fuel := by
  induction fuel generalizing j with
  | zero => simp [stopStage]
  | succ fuel ih =>
    simp only [stopStage]
    split
    · omega
    · have h := ih (j + 1)
      omega

/-- A strictly early return is justified by a crossing at the actual return stage. -/
public theorem crosses_of_stopStage_lt (K : ℕ) (bits : ℕ → Bool) (j fuel : ℕ)
    (h : stopStage K bits j fuel < j + fuel) :
    crosses K (stopStage K bits j fuel) bits = true := by
  induction fuel generalizing j with
  | zero => simp [stopStage] at h
  | succ fuel ih =>
    cases he : crosses K j bits with
    | false =>
      simp [stopStage, he] at h ⊢
      exact ih (j + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using h)
    | true => simp [stopStage, he]

/-- The rule did not cross at any stage it passed through. -/
public theorem notCross_before_stopStage (K : ℕ) (bits : ℕ → Bool) (j fuel k : ℕ)
    (hleft : j ≤ k) (hright : k < stopStage K bits j fuel) :
    crosses K k bits = false := by
  induction fuel generalizing j with
  | zero => simp [stopStage] at hright; omega
  | succ fuel ih =>
    cases hc : crosses K j bits with
    | true =>
      simp [stopStage, hc] at hright
      omega
    | false =>
      by_cases h : k = j
      · simpa [h] using hc
      · simp [stopStage, hc] at hright
        exact ih (j + 1) (by omega) hright

/-- The dyadic margin threshold at stage `j`. -/
@[expose] public noncomputable def marginThreshold (j : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (j + 2)

/-- The empirical Bernoulli mean of the same stream prefix used by the decision. -/
@[expose] public noncomputable def empiricalMean (K j : ℕ) (bits : ℕ → Bool) : ℝ :=
  (prefixSuccesses bits (stageShots K j) : ℝ) / (stageShots K j : ℝ)

/-- The integer crossing test implements the stated real margin threshold exactly. -/
public theorem crosses_eq_true_iff (K j : ℕ) (bits : ℕ → Bool) :
    crosses K j bits = true ↔ marginThreshold j ≤ |empiricalMean K j bits - 1 / 2| := by
  dsimp [crosses, marginThreshold, empiricalMean]
  rw [decide_eq_true_eq]
  set n := stageShots K j
  set s := prefixSuccesses bits n
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (stageShots_pos K j)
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

/-- Pointwise shot cap of the actual decision, irrespective of the unseen Bernoulli mean. -/
public theorem usedShots_le (K : ℕ) (bits : ℕ → Bool) :
    usedShots K bits ≤ 4 ^ (K + 2) := by
  rw [← stageShots_terminal]
  exact stageShots_mono K (by simpa using (stopStage_bounds K bits 0 K).2)

/-- A prefix count only uses bits in its specified range. -/
private theorem prefixSuccesses_congr (bits other : ℕ → Bool) (n : ℕ)
    (h : ∀ i < n, bits i = other i) :
    prefixSuccesses bits n = prefixSuccesses other n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-- If a second stream agrees through the actual cost, it follows the same stopping path. -/
public theorem stopStage_eq_of_agree (K : ℕ) (bits other : ℕ → Bool) (j fuel : ℕ)
    (h : ∀ i < stageShots K (stopStage K bits j fuel), bits i = other i) :
    stopStage K bits j fuel = stopStage K other j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    have hstep := stageShots_mono K (stopStage_bounds K bits j (fuel + 1)).1
    have hc : crosses K j bits = crosses K j other := by
      dsimp only [crosses]
      rw [prefixSuccesses_congr bits other (stageShots K j)
        (fun i hi => h i (lt_of_lt_of_le hi hstep))]
    cases hb : crosses K j bits with
    | false =>
      have ho : crosses K j other = false := hc.symm.trans hb
      simpa [stopStage, hb, ho] using
        ih (j + 1) (by simpa [stopStage, hb] using h)
    | true =>
      have ho : crosses K j other = true := hc.symm.trans hb
      simp [stopStage, hb, ho]

/-- Agreement through the returned shot count fixes both the output and the charge. -/
public theorem decision_and_cost_eq_of_agree (K : ℕ) (bits other : ℕ → Bool)
    (h : ∀ i < usedShots K bits, bits i = other i) :
    selectExpert K bits = selectExpert K other ∧ usedShots K bits = usedShots K other := by
  have hs := stopStage_eq_of_agree K bits other 0 K h
  have hn : usedShots K bits = usedShots K other := by simp only [usedShots, hs]
  refine ⟨?_, hn⟩
  change decide (usedShots K bits ≤ 2 * prefixSuccesses bits (usedShots K bits)) =
    decide (usedShots K other ≤ 2 * prefixSuccesses other (usedShots K other))
  rw [← hn, prefixSuccesses_congr bits other (usedShots K bits) h]

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
