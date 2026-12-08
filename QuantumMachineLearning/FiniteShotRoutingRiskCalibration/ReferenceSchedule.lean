module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PopulationAudit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The explicit two-ended reference schedule

Both endpoint allocations share a telescoping error bound. This file constructs
the actual integer counts and consumes them in the price-weighted honesty
theorem with a universal error constant.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Distance to the nearer end of the reference stage range. -/
@[expose] public def edgeDistance (d k : ℕ) := min k (d-k)
/-- Reciprocal of the one-stage error allocation before rounding. -/
@[expose] public def allocationBase (d k : ℕ) : ℝ := 16 * (2 + (edgeDistance d k : ℝ)) ^ 2
/-- Rounded logarithmic multiplier in the cumulative reference budget. -/
@[expose] public noncomputable def referenceIntensity (d k : ℕ) : ℕ := ⌈Real.log (allocationBase d k)⌉₊

/-- Cumulative number of reference bits examined at stage k of a depth-d audit. -/
@[expose] public noncomputable def referenceCount (d k : ℕ) : ℕ :=
  8 * 4^k * referenceIntensity d k

/-- A single step can reduce the logarithmic intensity by at most a factor two. -/
private theorem intensity_step (d k : ℕ) : referenceIntensity d k ≤ 2 * referenceIntensity d (k+1) := by
  have hd : edgeDistance d k ≤ edgeDistance d (k+1) + 1 := by unfold edgeDistance; omega
  have hx : (edgeDistance d k : ℝ) ≤ (edgeDistance d (k+1) : ℝ) + 1 := by exact_mod_cast hd
  have hy : 0 ≤ (edgeDistance d (k+1) : ℝ) := by positivity
  have hx0 : 0 ≤ (edgeDistance d k : ℝ) := by positivity
  have hx' : (2 + (edgeDistance d k : ℝ)) ^ 2 ≤ (2*(2+(edgeDistance d (k+1) : ℝ)))^2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have hb : 4 ≤ allocationBase d (k+1) := by unfold allocationBase; nlinarith [sq_nonneg (edgeDistance d (k+1) : ℝ)]
  have hsmall : allocationBase d k ≤ 4*allocationBase d (k+1) := by unfold allocationBase; nlinarith
  have hbase : allocationBase d k ≤ (allocationBase d (k+1))^2 := hsmall.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ allocationBase d (k+1))])
  have hap : 0 < allocationBase d k := by unfold allocationBase; positivity
  have hl := Real.log_le_log hap hbase
  rw [Real.log_pow] at hl
  unfold referenceIntensity
  apply Nat.ceil_le.mpr
  push_cast
  have hn := Nat.le_ceil (Real.log (allocationBase d (k+1)))
  norm_num at hl ⊢
  linarith

/-- The stated integer prescription is a valid nested record schedule. -/
@[expose] public noncomputable def referenceSchedule (d : ℕ) : ScheduledShots where
  shots := referenceCount d
  positive k := by
    have hbase : 1 < allocationBase d k := by
      unfold allocationBase
      have h : 0 ≤ (edgeDistance d k : ℝ) := by positivity
      nlinarith [sq_nonneg (edgeDistance d k : ℝ)]
    have h : 0 < referenceIntensity d k := by
      exact Nat.ceil_pos.mpr (Real.log_pos hbase)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) h
  increasing := monotone_nat_of_le_succ (by
    intro k
    have h : referenceIntensity d k ≤ 4 * referenceIntensity d (k+1) := by have := intensity_step d k; omega
    unfold referenceCount
    calc
      _ ≤ 8*4^k*(4*referenceIntensity d (k+1)) := Nat.mul_le_mul_left _ h
      _ = 8*4^(k+1)*referenceIntensity d (k+1) := by rw [pow_succ]; ring)

/-- Error charge assigned to one endpoint position, expressed as a telescoping difference. -/
private noncomputable def fee (k : ℕ) : ℝ := 1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+2)

/-- A finite sequence of endpoint charges costs at most one. -/
private theorem sum_fees (n : ℕ) : ∑ k ∈ Finset.range n, fee k = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold fee
    push_cast
    ring

/-- The opposite endpoint reflection gives one further copy of the same finite budget. -/
private theorem inverse_square_le_fee (k : ℕ) : 1/(2+(k:ℝ))^2 ≤ fee k := by
  unfold fee
  have h0 : 0 ≤ (k:ℝ) := by positivity
  field_simp
  nlinarith

/-- Hoeffding at each stage is paid for by its distance to one of the two endpoints. -/
private theorem stage_fee (d k : ℕ) :
    Real.exp (-2 * (referenceCount d k : ℝ) * marginThreshold k ^ 2) ≤
      (fee k + fee (d-k)) / 16 := by
  have harg : 0 < allocationBase d k := by unfold allocationBase; positivity
  have hceil := Nat.le_ceil (Real.log (allocationBase d k))
  have he : 2 * (referenceCount d k : ℝ) * marginThreshold k ^ 2 = referenceIntensity d k := by
    unfold referenceCount marginThreshold
    push_cast
    rw [pow_add, show (4:ℝ)^k = ((2:ℝ)^k)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    field_simp
    ring
  have hpol : Real.exp (-2 * (referenceCount d k : ℝ) * marginThreshold k ^ 2) ≤
      (allocationBase d k)⁻¹ := by
    rw [show -2 * (referenceCount d k : ℝ) * marginThreshold k ^ 2 =
      - (2 * (referenceCount d k : ℝ) * marginThreshold k ^ 2) by ring, he]
    rw [← Real.exp_log harg, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hceil)
  have hfee (i : ℕ) : 0 ≤ fee i := (by positivity : 0 ≤ 1/(2+(i:ℝ))^2).trans (inverse_square_le_fee i)
  have hterm := inverse_square_le_fee (edgeDistance d k)
  have hmin : fee (edgeDistance d k) ≤ fee k + fee (d-k) := by
    unfold edgeDistance
    rcases le_total k (d-k) with h | h
    · rw [min_eq_left h]; linarith [hfee (d-k)]
    · rw [min_eq_right h]; linarith [hfee k]
  apply hpol.trans
  unfold allocationBase
  rw [mul_inv_rev, ← one_div ((2+(edgeDistance d k:ℝ))^2)]
  linarith [hterm.trans hmin]

/-- The true cumulative integer schedule spends at most one eighth on false agreement. -/
public theorem reference_error_sum (d : ℕ) :
    (∑ j : Fin (d+1), Real.exp (-2 * ((referenceSchedule d).shots j : ℝ) * marginThreshold j ^ 2)) ≤ 1/8 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.exp (-2 * ((referenceSchedule d).shots j : ℝ) * marginThreshold j^2))]
  calc
    _ ≤ ∑ j ∈ Finset.range (d+1), (fee j + fee (d-j))/16 :=
      Finset.sum_le_sum fun j _ => stage_fee d j
    _ = ((∑ j ∈ Finset.range (d+1), fee j) + ∑ j ∈ Finset.range (d+1), fee j)/16 := by
      have hr : (∑ j ∈ Finset.range (d+1), fee (d-j)) = ∑ j ∈ Finset.range (d+1), fee j := by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect fee (d+1)
      rw [← Finset.sum_div, Finset.sum_add_distrib, hr]
    _ ≤ _ := by
      rw [sum_fees]
      have h : 0 ≤ 1/(((d+1:ℕ):ℝ)+1) := by positivity
      linarith

/-- A predeclared zero-shot candidate on any finite weighted population can be audited
using these exact integer stages with distribution-free coverage of its priced risk. -/
public theorem concrete_priceRisk_lower {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (d : ℕ) :
    (1-1/8) * priceRisk w p a ≤ ∑ x, w x * flagProbability (referenceSchedule d) d (p x) (a x) :=
  priceRisk_lower w hw p a (referenceSchedule d) d (1/8) (reference_error_sum d)

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
