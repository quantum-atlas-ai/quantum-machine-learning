module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ReferenceSchedule
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.CalibrationBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three regimes of the actual integer reference schedule

The weighted count sum is the part of the finite block ledger that distinguishes
the heavy, critical, and light weighted margin tails. Constants depend on the
tail exponent but are independent of depth and of the input law.

-/

open scoped BigOperators
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Geometric moment of the actual rounded logarithmic intensities at both endpoints. -/
@[expose] public noncomputable def intensitySum (d : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), z^j * referenceIntensity d j

/-- Away from the critical ratio a triangular majorant at either endpoint suffices. -/
private theorem intensity_le_tri (d j r : ℕ) (h : edgeDistance d j ≤ r) :
    (referenceIntensity d j : ℝ) ≤ 64 * (remainingWeight r : ℝ) := by
  have harg : 0 < allocationBase d j := by unfold allocationBase; positivity
  have harg1 : 1 ≤ allocationBase d j := by
    unfold allocationBase
    have he : 0 ≤ (edgeDistance d j : ℝ) := by positivity
    nlinarith [sq_nonneg (edgeDistance d j : ℝ)]
  have hc := Nat.ceil_lt_add_one (Real.log_nonneg harg1)
  have hl := Real.log_le_sub_one_of_pos harg
  have hh : (2+(edgeDistance d j : ℝ))^2 ≤ (2+(r:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add_right (by exact_mod_cast h) _
  have ht : 2*(remainingWeight r:ℝ) = ((r:ℝ)+1)*((r:ℝ)+2) := by exact_mod_cast twice_remainingWeight r
  change (⌈Real.log (allocationBase d j)⌉₊ : ℝ) ≤ _
  have hb : allocationBase d j ≤ 16*(2+(r:ℝ))^2 := mul_le_mul_of_nonneg_left hh (by norm_num)
  nlinarith [show 0 ≤ (r:ℝ) by positivity]

/-- For a ratio below one, the full count sum is bounded independently of depth. -/
public theorem intensitySum_light (d : ℕ) (z : ℝ) (hz : 0 ≤ z) (h1 : z < 1) :
    intensitySum d z ≤ 64 / (1-z)^3 := by
  calc
    _ ≤ 64 * ∑ j ∈ Finset.range (d+1), (remainingWeight j:ℝ) * z^j := by
      unfold intensitySum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (intensity_le_tri d j j (Nat.min_le_left ..)) (pow_nonneg hz j)
      linarith only [h]
    _ ≤ _ := by
      have h := sum_remainingWeight_mul_pow_le d hz h1
      simpa only [div_eq_mul_inv, one_mul] using (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64))

/-- For a ratio above one, reflecting the same schedule gives the terminal geometric power. -/
public theorem intensitySum_heavy (d : ℕ) (z : ℝ) (h1 : 1 < z) :
    intensitySum d z ≤ z^d * (64 / (1 - z⁻¹)^3) := by
  have hz : 0 < z := by linarith
  have hrev : intensitySum d z = z^d * intensitySum d z⁻¹ := by
    unfold intensitySum
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j : ℕ =>
      z^d * ((z⁻¹)^j * (referenceIntensity d j:ℝ))) (d+1)]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hr : referenceIntensity d (d-j) = referenceIntensity d j := by
      unfold referenceIntensity allocationBase edgeDistance
      rw [Nat.sub_sub_self h, min_comm]
    have he : d = j + (d-j) := by omega
    rw [hr, inv_pow, ← mul_assoc, show z^d * (z^(d-j))⁻¹ = z^j by
      conv_lhs => lhs; rw [he, pow_add]
      field_simp]
  rw [hrev]
  exact mul_le_mul_of_nonneg_left (intensitySum_light d _ (inv_pos.mpr hz).le (inv_lt_one_of_one_lt₀ h1))
    (pow_nonneg hz.le d)

/-- At the critical ratio the cost is at most linear in depth times its rounded log. -/
public theorem intensitySum_critical (d : ℕ) :
    intensitySum d 1 ≤ (d+1:ℕ) * (Real.log (16*(2+(d:ℝ))^2)+1) := by
  let a : ℝ := 16*(2+(d:ℝ))^2
  have h1 (j : ℕ) : 1 ≤ allocationBase d j := by
    unfold allocationBase
    have he : 0 ≤ (edgeDistance d j:ℝ) := by positivity
    nlinarith [sq_nonneg (edgeDistance d j:ℝ)]
  calc
    _ ≤ ∑ _j ∈ Finset.range (d+1), (Real.log a+1) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [one_pow, one_mul]
      have hd : edgeDistance d j ≤ d := (Nat.min_le_left ..).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      have hb : allocationBase d j ≤ a := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply pow_le_pow_left₀ (by positivity)
        exact add_le_add_right (by exact_mod_cast hd) _
      have h := Nat.ceil_lt_add_one (Real.log_nonneg (h1 j))
      exact h.le.trans (add_le_add_left (Real.log_le_log (by linarith [h1 j]) hb) 1)
    _ = _ := by simp [a]; ring

/-- Exact count times squared threshold for the integer schedule. -/
public theorem countExposure (d j : ℕ) :
    2 * (referenceCount d j : ℝ) * marginThreshold j ^ 2 = referenceIntensity d j := by
  unfold referenceCount marginThreshold
  push_cast
  rw [pow_add, show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
  field_simp
  ring

/-- Exact cost moment of the actual schedule, with geometric ratio determined by the
weighted tail exponent. The three intensity-sum theorems therefore concern the real counts. -/
public theorem countMoment_eq (d : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range (d+1), (referenceCount d j : ℝ) * marginThreshold j ^ s) =
      8 * (1/4:ℝ)^s * intensitySum d (4*(1/2:ℝ)^s) := by
  unfold intensitySum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hscale : marginThreshold j = (1/4:ℝ)*(1/2:ℝ)^j := by
    unfold marginThreshold
    rw [pow_add, div_pow, one_pow]
    norm_num
  have hpow : ((1/2:ℝ)^j)^s = ((1/2:ℝ)^s)^j := by
    rw [← Real.rpow_natCast (1/2:ℝ) j, ← Real.rpow_mul (by norm_num),
      mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num)]
  rw [hscale, Real.mul_rpow (by norm_num) (by positivity), hpow, mul_pow]
  unfold referenceCount
  push_cast
  ring

/-- The Gaussian remainder for an actual scheduled prefix decays as its margin threshold
to the weighted tail exponent on every fixed tail class. -/
public theorem scheduled_residual_le (d j : ℕ) (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) :
    prefixResidual (referenceSchedule d) C s j ≤
      (C * (2:ℝ)^s * (1+Real.Gamma (1+s/2))) * marginThreshold j ^ s := by
  let b := marginThreshold j
  let N : ℝ := referenceCount d j
  have hb : 0 < b := marginThreshold_pos _
  have hN : 0 < N := Nat.cast_pos.mpr ((referenceSchedule d).positive j)
  have hi : 1 ≤ referenceIntensity d j := by
    have hh := (referenceSchedule d).positive j
    by_contra! hn
    have hz : referenceIntensity d j = 0 := by omega
    change 0 < referenceCount d j at hh
    simp [referenceCount, hz] at hh
  have hexp : (1:ℝ) ≤ 2*N*b^2 := by
    dsimp [N,b]
    rw [countExposure]
    exact_mod_cast hi
  have hinv : (N/2)⁻¹ ≤ (2*b)^2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hinv (by linarith : 0 ≤ s/2)
  rw [← Real.rpow_neg_eq_inv_rpow] at hpow
  rw [← Real.rpow_two (2*b), ← Real.rpow_mul (by positivity), show 2*(s/2)=s by ring] at hpow
  have hg := (Real.Gamma_pos_of_pos (by linarith : 0 < 1+s/2)).le
  change C * (2*b)^s + C * (1:ℝ)^s * (N/2)^(-(s/2))*Real.Gamma (1+s/2) ≤ _
  rw [Real.one_rpow, mul_one, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb.le] at *
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hg
  dsimp only [b] at *
  linarith only [hmul]

/-- The successive increments telescope to the increase in the cumulative count. -/
private theorem increments_sum (sch : ScheduledShots) (d : ℕ) :
    ∑ j ∈ Finset.range d, extraShots sch j = (sch.shots d : ℝ)-sch.shots 0 := by
  induction d with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; unfold extraShots; ring

/-- The finite tail ledger of the actual capped audit is bounded by the explicit depth
moment, plus a single terminal charge per unit of true risk. The geometric ratio
is four times two to the negative weighted exponent, so its crossover is s = 2. -/
public theorem concreteLedger_le {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool) (a : X → Bool)
    (d : ℕ) (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) :
    blockLedger w p a (referenceSchedule d) d C s ≤
      (∑ x, w x) * (referenceCount d 0 : ℝ) + (referenceCount d d : ℝ) * priceRisk w p a +
      (C * (2:ℝ)^s * (1+Real.Gamma (1+s/2))) * (2:ℝ)^s *
        (8 * (1/4:ℝ)^s * intensitySum d (4*(1/2:ℝ)^s)) := by
  let sch := referenceSchedule d
  let R := priceRisk w p a
  let B := C * (2:ℝ)^s * (1+Real.Gamma (1+s/2))
  let moment (j : ℕ) := (referenceCount d j : ℝ) * marginThreshold j ^ s
  have hR : 0 ≤ R := Finset.sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact hw x
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC (by positivity))
    (by linarith [Real.Gamma_pos_of_pos (by linarith : 0 < 1+s/2)])
  have hshift : (∑ j ∈ Finset.range d, moment (j+1)) ≤ ∑ j ∈ Finset.range (d+1), moment j := by
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (marginThreshold_pos _).le _))
  have hsmall : (∑ j ∈ Finset.range d, extraShots sch j * prefixResidual sch C s j) ≤
      B * (2:ℝ)^s * (8 * (1/4:ℝ)^s * intensitySum d (4*(1/2:ℝ)^s)) := by
    rw [← countMoment_eq]
    calc
      _ ≤ B * (2:ℝ)^s * ∑ j ∈ Finset.range d, moment (j+1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        have he : 0 ≤ extraShots sch j := by
          unfold extraShots
          exact sub_nonneg.mpr (Nat.cast_le.mpr (sch.increasing (Nat.le_succ j)))
        have hcost : extraShots sch j ≤ (referenceCount d (j+1):ℝ) := by
          unfold extraShots
          exact sub_le_self _ (Nat.cast_nonneg _)
        have hr := scheduled_residual_le d j C s hC hs
        calc
          _ ≤ extraShots sch j * (B * marginThreshold j ^ s) := mul_le_mul_of_nonneg_left hr he
          _ ≤ (referenceCount d (j+1):ℝ) * (B * marginThreshold j ^ s) :=
            mul_le_mul_of_nonneg_right hcost (mul_nonneg hB (Real.rpow_nonneg (marginThreshold_pos _).le _))
          _ = B * (2:ℝ)^s * moment (j+1) := by
            unfold moment
            rw [marginThreshold_succ j, Real.mul_rpow (by norm_num) (marginThreshold_pos _).le]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hshift (mul_nonneg hB (by positivity))
  have hh : (∑ j ∈ Finset.range d, extraShots sch j * R) ≤ (referenceCount d d : ℝ) * R := by
    rw [← Finset.sum_mul, increments_sum]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hR
  change (∑ x, w x) * (referenceCount d 0 : ℝ) + ∑ j ∈ Finset.range d, extraShots sch j *
    (R + prefixResidual sch C s j) ≤ _
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith only [hh, hsmall]

/-- Closed-form envelope for all three regimes of the rounded-schedule moment. -/
@[expose] public noncomputable def phaseEnvelope (d : ℕ) (s : ℝ) : ℝ :=
  let z := 4*(1/2:ℝ)^s
  if s < 2 then z^d * (64/(1-z⁻¹)^3)
  else if 2 < s then 64/(1-z)^3
  else ((d+1:ℕ):ℝ) * (Real.log (16*(2+(d:ℝ))^2)+1)

/-- The left, right and critical branches correspond exactly to the tail exponent. -/
public theorem intensitySum_le_envelope (d : ℕ) (s : ℝ) :
    intensitySum d (4*(1/2:ℝ)^s) ≤ phaseEnvelope d s := by
  unfold phaseEnvelope
  split_ifs with hsub hsup
  · have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num) hsub
    rw [Real.rpow_two] at h
    apply intensitySum_heavy
    linarith
  · have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num) hsup
    rw [Real.rpow_two] at h
    apply intensitySum_light _ _ (by positivity)
    linarith
  · have he : s = 2 := by linarith
    subst s
    norm_num [Real.rpow_two]
    simpa using intensitySum_critical d

/-- A finite fixed-tail budget with its depth-dependent sum already evaluated in all
three phases; this can be substituted directly in the physical block and median theorems. -/
public theorem concreteLedger_phases {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool) (a : X → Bool)
    (d : ℕ) (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) :
    blockLedger w p a (referenceSchedule d) d C s ≤
      (∑ x, w x) * (referenceCount d 0 : ℝ) + (referenceCount d d : ℝ) * priceRisk w p a +
      (C * (2:ℝ)^s * (1+Real.Gamma (1+s/2))) * (2:ℝ)^s *
        (8 * (1/4:ℝ)^s * phaseEnvelope d s) := by
  apply (concreteLedger_le w hw p a d C s hC hs).trans
  apply add_le_add le_rfl
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < 1+s/2)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left (intensitySum_le_envelope d s) (by positivity)

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
