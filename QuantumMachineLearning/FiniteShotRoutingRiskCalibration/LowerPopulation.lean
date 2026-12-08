module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.LowerFrontier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower family stays in a fixed weighted tail class

Dyadic shell masses telescope. Each allocated address has enough price-weighted
mass to invalidate a null-sharp report when its sign is flipped. All constants
are independent of the terminal shell.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Geometric shell mass with the normalization used in the manuscript. -/
@[expose] public noncomputable def shellMass (s : ℝ) (j : ℕ) : ℝ :=
  (1-(1/2:ℝ)^s)*marginThreshold j^s

/-- Successive differences of the tail powers equal the shell masses. -/
public theorem shellMass_eq_sub (s : ℝ) (j : ℕ) :
    shellMass s j = marginThreshold j^s-marginThreshold (j+1)^s := by
  have h : marginThreshold (j+1) = (1/2:ℝ)*marginThreshold j := by rw [marginThreshold_succ j]; ring
  rw [h, Real.mul_rpow (by norm_num) (marginThreshold_pos _).le]
  unfold shellMass
  ring

private theorem gap_power_mono (s : ℝ) (hs : 0 < s) {i j : ℕ} (h : i ≤ j) :
    marginThreshold j^s ≤ marginThreshold i^s := by
  apply Real.rpow_le_rpow (marginThreshold_pos j).le _ hs.le
  have he := marginThreshold_eq_terminal_mul j i h
  have hpow : (1:ℝ) ≤ 2^(j-i) := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hpow (marginThreshold_pos j).le]

private theorem shellMass_nn (s : ℝ) (hs : 0 < s) (j : ℕ) : 0 ≤ shellMass s j := by
  rw [shellMass_eq_sub]
  exact sub_nonneg.mpr (gap_power_mono s hs (Nat.le_succ j))

/-- All shells above an initial index carry at most the tail power at that initial index. -/
private theorem shellWindow (s : ℝ) (start k : ℕ) :
    (∑ i ∈ Finset.range k, shellMass s (start+i)) = marginThreshold start^s-marginThreshold (start+k)^s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, shellMass_eq_sub]
    rw [show start+(k+1)=start+k+1 by omega]
    ring

/-- Every finite prefix obeys the same pure power sublevel bound, including threshold atoms. -/
public theorem shell_sublevel (s : ℝ) (hs : 0 < s) (u : ℝ) (hu : 0 < u) (start k : ℕ) :
    (∑ i ∈ Finset.range k, if marginThreshold (start+i) ≤ u then shellMass s (start+i) else 0) ≤ u^s := by
  induction k generalizing start with
  | zero => simp [Real.rpow_nonneg hu.le]
  | succ k ih =>
    by_cases h : marginThreshold start ≤ u
    · calc
        _ ≤ ∑ i ∈ Finset.range (k+1), shellMass s (start+i) := Finset.sum_le_sum fun i _ => by
          split <;> first | exact le_rfl | exact shellMass_nn s hs _
        _ ≤ marginThreshold start^s := by
          rw [shellWindow s]
          exact sub_le_self _ (Real.rpow_nonneg (marginThreshold_pos _).le _)
        _ ≤ u^s := Real.rpow_le_rpow (marginThreshold_pos _).le h hs.le
    · rw [Finset.sum_range_succ']
      simp only [h, ite_false, add_zero]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start+1)

/-- The all-positive anchor has the complementary mass, so every sign-flip alternative
meets one fixed sublevel bound, even when the smallest margin tends to zero. -/
public theorem anchored_sublevel (s : ℝ) (hs : 0 < s) (d : ℕ) (u : ℝ) (hu : 0 < u) :
    (if (1/2:ℝ) ≤ u then 1-∑ j ∈ Finset.range (d+1), shellMass s j else 0) +
      (∑ j ∈ Finset.range (d+1), if marginThreshold j ≤ u then shellMass s j else 0) ≤
        (2:ℝ)^s*u^s := by
  have h2 : 1 ≤ (2:ℝ)^s := Real.one_le_rpow (by norm_num) hs.le
  by_cases h : (1/2:ℝ) ≤ u
  · rw [ite_eq_left h]
    have hb : 1 ≤ (2:ℝ)^s*u^s := by
      rw [← Real.mul_rpow (by norm_num) hu.le]
      exact Real.one_le_rpow (by linarith) hs.le
    have hsum : (∑ j ∈ Finset.range (d+1), if marginThreshold j ≤ u then shellMass s j else 0) ≤
          ∑ j ∈ Finset.range (d+1), shellMass s j := Finset.sum_le_sum fun j _ => by
        split <;> first | exact le_rfl | exact shellMass_nn s hs _
    linarith
  · rw [ite_eq_right h, zero_add]
    have hw := shell_sublevel s hs u hu 0 (d+1)
    simp only [Nat.zero_add] at hw
    exact hw.trans (by simpa using mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu.le s))

/-- The anchor's residual mass is nonnegative on every positive tail class. -/
public theorem anchor_nonnegative (s : ℝ) (hs : 0 < s) (d : ℕ) :
    0 ≤ 1-∑ j ∈ Finset.range (d+1), shellMass s j := by
  have h := shellWindow s 0 (d+1)
  simp only [Nat.zero_add] at h
  rw [h]
  have hb : marginThreshold 0 ^ s ≤ 1 := Real.rpow_le_one (marginThreshold_pos _).le
    (by norm_num [marginThreshold]) hs.le
  linarith [Real.rpow_nonneg (marginThreshold_pos (d+1)).le s]

/-- At the manuscript's alternative threshold, every single flipped address has the
promised risk for the fixed positive decision, preserving the tail law above. -/
public theorem one_address_mass (s : ℝ) (hs : 0 < s) (d j : ℕ) (hj : j ≤ d) :
    let η := shellMass s d / 2
    let n := ⌊shellMass s j / η⌋₊
    0 < n ∧ η ≤ shellMass s j / n ∧ shellMass s j / n ≤ 2*η := by
  let A : ℝ := 1-(1/2:ℝ)^s
  have hA : 0 < A := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hs)
  have hη : 0 < shellMass s d / 2 := div_pos (mul_pos hA (Real.rpow_pos_of_pos (marginThreshold_pos d) s)) (by norm_num)
  have h := floor_shell_count (shellMass s j) _ hη (by
    have hmono := mul_le_mul_of_nonneg_left (gap_power_mono s hs hj) hA.le
    change 2*(A*marginThreshold d^s/2) ≤ A*marginThreshold j^s
    linarith)
  exact ⟨h.1,h.2.2⟩

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
