module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MeasureAudit
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-regime sharpness as a function of calibration resources

Only a class constant is needed for the asymptotic comparison. The audit receives
an external budget and precision and does not use the tail exponent.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Precision attainable at a reference block budget proportional to four to the depth. -/
@[expose] public noncomputable def precisionProfile (d : ℕ) (s : ℝ) : ℝ :=
  if s < 2 then ((1/2:ℝ)^s)^d
  else if 2 < s then (1/4:ℝ)^d
  else ((d+1:ℕ):ℝ)*(Real.log (16*(2+(d:ℝ))^2)+1)*(1/4:ℝ)^d

/-- Constants from the two noncritical geometric sums depend only on the fixed exponent. -/
@[expose] public noncomputable def phaseConstant (s : ℝ) : ℝ :=
  let z := 4*(1/2:ℝ)^s
  if s < 2 then 64/(1-z⁻¹)^3 else if 2 < s then 64/(1-z)^3 else 1

private theorem fourth_pow_cancel (d : ℕ) : (4:ℝ)^d*(1/4:ℝ)^d=1 := by rw [← mul_pow]; norm_num

/-- The term dependent on depth factors exactly into the budget, precision profile and
an exponent-only constant, including the critical logarithm. -/
public theorem envelope_eq_budget_profile (d : ℕ) (s : ℝ) :
    phaseEnvelope d s = phaseConstant s * ((4:ℝ)^d*precisionProfile d s) := by
  unfold phaseEnvelope phaseConstant precisionProfile
  split_ifs
  · dsimp only
    rw [mul_pow]; ring
  · rw [fourth_pow_cancel, mul_one]
  · let T := ((d+1:ℕ):ℝ)*(Real.log (16*(2+(d:ℝ))^2)+1)
    change T = 1*((4:ℝ)^d*(T*(1/4:ℝ)^d))
    rw [one_mul, show (4:ℝ)^d*(T*(1/4:ℝ)^d)=T*((4:ℝ)^d*(1/4:ℝ)^d) by ring,
      fourth_pow_cancel, mul_one]

private theorem crit_one (d : ℕ) : 1 ≤ ((d+1:ℕ):ℝ)*(Real.log (16*(2+(d:ℝ))^2)+1) := by
  have h : 0 ≤ Real.log (16*(2+(d:ℝ))^2) := Real.log_nonneg (by nlinarith [sq_nonneg (d:ℝ), Nat.cast_nonneg (α:=ℝ) d])
  have hd : 1 ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ d+1)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (d+1)) h]

/-- The budget times the comparison precision is at least one in all three regimes. -/
public theorem one_le_budget_profile (d : ℕ) (s : ℝ) : 1 ≤ (4:ℝ)^d*precisionProfile d s := by
  unfold precisionProfile
  split_ifs with hsub hlight
  · rw [← mul_pow]
    apply one_le_pow₀
    have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num) hsub
    rw [Real.rpow_two] at h
    linarith
  · exact (fourth_pow_cancel d).ge
  · have h := crit_one d
    have hprod : (4:ℝ)^d * (((d+1:ℕ):ℝ)*(Real.log (16*(2+(d:ℝ))^2)+1)*(1/4:ℝ)^d) =
        ((d+1:ℕ):ℝ)*(Real.log (16*(2+(d:ℝ))^2)+1) := by
      calc
        _ = ((d+1:ℕ):ℝ)*(Real.log (16*(2+(d:ℝ))^2)+1)*((4:ℝ)^d*(1/4:ℝ)^d) := by ring
        _ = _ := by rw [fourth_pow_cancel, mul_one]
    rwa [hprod]

/-- The attainable comparison precision dominates the terminal reference bias scale. -/
public theorem bias_profile (d : ℕ) (s : ℝ) :
    marginThreshold d ^ s ≤ (1/4:ℝ)^s * precisionProfile d s := by
  have hg : marginThreshold d = (1/4:ℝ)*(1/2:ℝ)^d := by
    unfold marginThreshold
    rw [pow_add, div_pow, one_pow]
    norm_num
  rw [hg, Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast (1/2:ℝ) d, ← Real.rpow_mul (by norm_num),
    mul_comm (d:ℝ), Real.rpow_mul_natCast (by norm_num)]
  unfold precisionProfile
  split_ifs with hsub hsup
  · exact le_rfl
  · apply pow_le_pow_left₀ (by positivity)
    have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num) hsup
    rw [Real.rpow_two] at h
    linarith
  · have h : s=2 := by linarith
    subst s
    norm_num only [Real.rpow_two, one_div, inv_pow]
    have h' : (2:ℝ)⁻¹^2 = (4:ℝ)⁻¹ := by norm_num
    apply le_trans _ (mul_le_mul_of_nonneg_right (crit_one d) (show 0 ≤ (1/4:ℝ)^d by positivity))
    norm_num

/-- The probability statement for every measurable input law now has one class-dependent
constant and a precision profile involving only depth. A hard allowance between successive
depth thresholds has the same rate up to constants. -/
public theorem exists_precision_frontier (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type} [MeasurableSpace X] (P : AuditPopulation X)
      (d m r : ℕ) (ε q : ℝ), 0 < ε → 0 < q → 1 ≤ (m:ℝ)*ε → (m:ℝ)*ε ≤ 2 →
      100000*(4:ℝ)^d ≤ q → P.risk ≤ ε → P.Tail C s → K*precisionProfile d s ≤ ε →
      let sch := referenceSchedule d
      let row := P.records (sch.shots d)
      let report := auditReport (realizedCharge id sch d) (realizedFlag id sch d) m q (Real.log 64)
      (iidBlockLaw row m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow Bool (sch.shots d) =>
        sortedBlockMedian r (report ∘ z) < P.risk ∨ 32*ε < sortedBlockMedian r (report ∘ z)) ≤
        Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  let A := tailFactor C s * (1/4:ℝ)^s
  let B := tailFactor C s * (2:ℝ)^s * (8*(1/4:ℝ)^s) * phaseConstant s
  let K := 1 + |A| + 64*(40+|B|)
  have hF : 0 ≤ tailFactor C s := by
    unfold tailFactor
    have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 1+s/2)
    positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro X _ P d m r ε q hε hq hm hm' hd hr ht hprec
  have hprof := one_le_budget_profile d s
  have hP : 0 ≤ precisionProfile d s := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (4:ℝ)^d)
    linarith
  apply P.rate d m r ε C s q hε hC hs hq hm hm' hd hr ht
  · calc
      _ ≤ A * precisionProfile d s := by
        dsimp [A]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bias_profile d s) hF
      _ ≤ ε := (mul_le_mul_of_nonneg_right (show A ≤ K by dsimp [K]; linarith [le_abs_self A, abs_nonneg B]) hP).trans hprec
  · have he : normalWork d C s = 40+B*((4:ℝ)^d*precisionProfile d s) := by
      unfold normalWork
      rw [envelope_eq_budget_profile]
      dsimp [B]
      ring
    have hb : 64*(40+|B|) ≤ K := by dsimp [K]; linarith [abs_nonneg A]
    have hw : 64 * normalWork d C s ≤ K*precisionProfile d s * (4:ℝ)^d := by
      rw [he]
      have hB := mul_le_mul_of_nonneg_right (le_abs_self B) (show 0 ≤ (4:ℝ)^d*precisionProfile d s by linarith)
      have hK := mul_le_mul_of_nonneg_right hb (show 0 ≤ (4:ℝ)^d*precisionProfile d s by linarith)
      nlinarith only [hprof,hB,hK]
    have hd' : (4:ℝ)^d ≤ q := by nlinarith [show 0 ≤ (4:ℝ)^d by positivity]
    exact hw.trans (mul_le_mul hprec hd' (by positivity) hε.le)

/-- Depth selected from the externally given integer block allowance, without a tail parameter. -/
@[expose] public def budgetDepth (q : ℕ) : ℕ := Nat.log 4 (q / 100000)

/-- Rounding the hard budget to the allowed schedule loses less than a factor four. -/
public theorem budgetDepth_bounds (q : ℕ) (hq : 100000 ≤ q) :
    100000 * 4^budgetDepth q ≤ q ∧ q < 400000 * 4^budgetDepth q := by
  have hq' : 0 < q/100000 := Nat.div_pos hq (by decide)
  have hl := Nat.pow_log_le_self 4 hq'.ne'
  have hh := Nat.lt_pow_succ_log_self (by decide : 1<4) (q/100000)
  rw [pow_succ] at hh
  unfold budgetDepth
  omega

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
