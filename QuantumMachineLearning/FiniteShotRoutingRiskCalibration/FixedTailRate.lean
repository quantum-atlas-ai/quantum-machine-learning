module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ReferencePhases
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MedianReport
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit finite-tail precision guarantee

The resource conditions below depend only on input count, reference allowance,
depth and tail constants. They imply correctness of the actual clipped block
median without assuming that its cost or sharpness is already known.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- The universal endpoint intensity: both first and last stages use log(64), rounded up. -/
public theorem reference_endpoints (d : ℕ) : referenceCount d 0 = 40 ∧ referenceCount d d = 40*4^d := by
  have hl : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
  have h5 : ⌈Real.log 64⌉₊ = 5 := by
    apply Nat.le_antisymm
    · apply Nat.ceil_le.mpr; rw [hl]; norm_num; linarith [Real.log_two_lt_d9]
    · have h : (4 : ℝ) < Real.log 64 := by rw [hl]; linarith [Real.log_two_gt_d9]
      have h' : 4 < ⌈Real.log 64⌉₊ := Nat.lt_ceil.mpr h
      omega
  have h0a : allocationBase d 0 = 64 := by norm_num [allocationBase, edgeDistance]
  have hda : allocationBase d d = 64 := by norm_num [allocationBase, edgeDistance]
  have h0 : referenceIntensity d 0 = 5 := by simp [referenceIntensity, h0a, h5]
  have hd : referenceIntensity d d = 5 := by simp [referenceIntensity, hda, h5]
  constructor
  · simp [referenceCount, h0]
  · rw [referenceCount, hd]; ring

/-- Class constant in the upper measure of unresolved retained correct rows. -/
@[expose] public noncomputable def tailFactor (C s : ℝ) : ℝ :=
  C * (2:ℝ)^s * (1+Real.Gamma (1+s/2))

/-- The part of mean work excluding the terminal true-risk charge, evaluated by phase. -/
@[expose] public noncomputable def normalWork (d : ℕ) (C s : ℝ) : ℝ :=
  40 + tailFactor C s * (2:ℝ)^s * (8*(1/4:ℝ)^s * phaseEnvelope d s)

/-- From resource thresholds alone, the median of the physical reports covers the true
risk and is at most 32 epsilon. No empirical report, population-cost feasibility, or tail
exponent supplied to the protocol is a premise. -/
public theorem finiteTail_rate {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (D : X → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (p : X → FinDist Bool) (a : X → Bool)
    (d m r : ℕ) (ε C s q : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) (hs : 0 < s) (hq : 0 < q)
    (hm : 1 ≤ (m:ℝ)*ε) (hm' : (m:ℝ)*ε ≤ 2)
    (hdepth : 100000*(4:ℝ)^d ≤ q)
    (hrisk : priceRisk (fun x => ρ.prob x * D x) p a ≤ ε)
    (htail : ∀ t > 0, marginMass (fun x => ρ.prob x * D x) (fun x => bernoulliMargin (p x)) t ≤ C*t^s)
    (hprecision : tailFactor C s * marginThreshold d ^ s ≤ ε)
    (hwork : 64 * normalWork d C s ≤ ε*q) :
    let sch := referenceSchedule d
    let row := auditRowLaw ρ D hD p (sch.shots d)
    let report := auditReport (realizedCharge a sch d) (realizedFlag a sch d) m q (Real.log 64)
    let R := priceRisk (fun x => ρ.prob x * D x) p a
    (iidBlockLaw row m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow X (sch.shots d) =>
      sortedBlockMedian r (report ∘ z) < R ∨ 32*ε < sortedBlockMedian r (report ∘ z)) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  let w (x : X) := ρ.prob x * D x
  have hw (x : X) : 0 ≤ w x := mul_nonneg (ρ.nonneg x) (hD x).1
  have hsum : ∑ x, w x ≤ 1 := by
    rw [← ρ.sum_one]
    apply Finset.sum_le_sum
    intro x _
    exact (mul_le_mul_of_nonneg_left (hD x).2 (ρ.nonneg x)).trans_eq (mul_one _)
  have hn : 0 < m := by
    cases m with
    | zero => norm_num at hm
    | succ m => omega
  have hn' : 0 < (m:ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log 64 ≤ 5 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  apply actualMedian_fixedTail ρ D hD p a d m r hn C s q (Real.log 64) (32*ε) hs hq htail
    (by linarith)
  · have hres := (scheduled_residual_le d d C s hC hs).trans hprecision
    have div : 4*Real.log 64 / m ≤ 20*ε := by
      apply (div_le_iff₀ hn').mpr
      linarith
    linarith
  · have hbound := concreteLedger_phases w hw p a d C s hC hs
    rcases reference_endpoints d with ⟨hfirst,hlast⟩
    rw [hfirst,hlast] at hbound
    push_cast at hbound
    have hR : priceRisk w p a ≤ ε := hrisk
    have hW : blockLedger w p a (referenceSchedule d) d C s ≤ normalWork d C s + 40*(4:ℝ)^d*ε := by
      unfold normalWork tailFactor
      nlinarith only [hbound, hsum, mul_le_mul_of_nonneg_left hR (show 0 ≤ 40*(4:ℝ)^d by positivity)]
    have hnormal : (m:ℝ)*normalWork d C s ≤ q/32 := by
      have h := mul_le_mul_of_nonneg_left hwork hn'.le
      have h' := mul_le_mul_of_nonneg_right hm' hq.le
      linarith only [h,h']
    have herr := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 40*(4:ℝ)^d by positivity)
    have hscaled : (m:ℝ)*blockLedger w p a (referenceSchedule d) d C s / q ≤ 1/16 := by
      apply (div_le_iff₀ hq).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hW hn'.le, hnormal, herr, hdepth, hq]
    rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (64:ℝ))]
    change 2*(64:ℝ)⁻¹ + (m:ℝ)*blockLedger w p a (referenceSchedule d) d C s / q ≤ 1/4
    linarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
