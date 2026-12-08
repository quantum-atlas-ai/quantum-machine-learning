module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative accuracy of uncensored audit blocks

The observable is the Bernoulli terminal flag, so both exponential tilts can be
calculated directly from its success probability. All events use the actual
product record. The thresholds retain the rare-error sample scale.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- A finite independent record obeys the exponential Markov bound at any threshold. -/
public theorem event_exp_bound {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X)
    (n : ℕ) (f : X → ℝ) (a b : ℝ) (E : (Fin n → X) → Prop)
    (hE : ∀ w, E w → a ≤ ∑ i, f (w i)) (hmgf : p.expect (fun x => Real.exp (f x)) ≤ Real.exp b) :
    p.probEvent E ≤ Real.exp ((n : ℝ) * b - a) := by
  have hm (w : Fin n → X) : 0 ≤ p.probOf w := Finset.prod_nonneg fun i _ => p.nonneg (w i)
  have hx : Real.exp a * p.probEvent E ≤
      ∑ w : Fin n → X, p.probOf w * ∏ i, Real.exp (f (w i)) := by
    unfold FinDist.probEvent
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ w ∈ Finset.univ.filter E, p.probOf w * ∏ i, Real.exp (f (w i)) := by
        apply Finset.sum_le_sum
        intro w hw
        rw [mul_comm, ← Real.exp_sum]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hE w (Finset.mem_filter.mp hw).2)) (hm w)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun w _ _ => mul_nonneg (hm w) (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le))
  rw [p.expect_prod (fun _ x => Real.exp (f x))] at hx
  have hr : (∏ _ : Fin n, ∑ x, p.prob x * Real.exp (f x)) ≤ Real.exp ((n : ℝ)*b) := by
    rw [Real.exp_nat_mul]
    simpa using pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos _).le)) hmgf n
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos a), mul_comm]
  exact hx.trans hr

/-- Number of positive flags on one uncensored block, as a real-valued count. -/
@[expose] public def flaggedCount {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i, if w i then (1 : ℝ) else 0

/-- Exact-confidence lower tail for the mean multiplied by the number of audited rows. -/
public theorem underreport_tail (p : FinDist Bool) (n : ℕ) (u : ℝ) :
    p.probEvent (fun w : Fin n → Bool => 2 * (Real.log 2 * flaggedCount w + u) < n * p.prob true) ≤
      Real.exp (-u) := by
  let f (v : Bool) := -Real.log 2 * (if v then (1 : ℝ) else 0)
  have hp : p.prob true + p.prob false = 1 := by simpa using p.sum_one
  have hf : p.expect (fun v => Real.exp (f v)) = 1 - p.prob true / 2 := by
    simp [FinDist.expect, f, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2:ℝ))]
    linarith
  have h := event_exp_bound p n f (u - n * p.prob true / 2) (-(p.prob true / 2))
    (fun w => 2 * (Real.log 2 * flaggedCount w + u) < n * p.prob true) (by
      intro w hw
      change _ ≤ ∑ i, -Real.log 2 * (if w i then (1 : ℝ) else 0)
      rw [← Finset.mul_sum]
      change _ ≤ -Real.log 2 * flaggedCount w
      linarith) (by rw [hf]; linarith [Real.add_one_le_exp (-(p.prob true / 2))])
  convert h using 2; ring

/-- Exact-confidence upper tail for the number of audit flags on the same block. -/
public theorem overreport_tail (p : FinDist Bool) (n : ℕ) (u : ℝ) :
    p.probEvent (fun w : Fin n → Bool => n * p.prob true + u < Real.log 2 * flaggedCount w) ≤
      Real.exp (-u) := by
  let f (v : Bool) := Real.log 2 * (if v then (1 : ℝ) else 0)
  have hp : p.prob true + p.prob false = 1 := by simpa using p.sum_one
  have hf : p.expect (fun v => Real.exp (f v)) = 1 + p.prob true := by
    simp [FinDist.expect, f, Real.exp_log (by norm_num : 0 < (2:ℝ))]
    linarith
  have h := event_exp_bound p n f (n * p.prob true + u) (p.prob true)
    (fun w => n * p.prob true + u < Real.log 2 * flaggedCount w) (by
      intro w hw
      change _ ≤ ∑ i, Real.log 2 * (if w i then (1 : ℝ) else 0)
      rw [← Finset.mul_sum]
      exact hw.le) (by rw [hf]; linarith [Real.add_one_le_exp (p.prob true)])
  convert h using 2; ring

/-- Tilting a general row by its binary flag multiplies its mean by an explicit factor. -/
private theorem flagMoment {X : Type} [Fintype X] (p : FinDist X) (v : X → Bool) (t : ℝ) :
    p.expect (fun x => Real.exp (t * (if v x then (1:ℝ) else 0))) =
      1 + (Real.exp t - 1)*p.expect (fun x => if v x then (1:ℝ) else 0) := by
  unfold FinDist.expect
  conv_rhs => lhs; rw [← p.sum_one]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : v x <;> simp [h]; ring

/-- Two confidence tails on arbitrary physical row records scored by their observed flag. -/
public theorem physical_flag_tails {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X)
    (v : X → Bool) (m : ℕ) (u : ℝ) :
    let μ := p.expect (fun x => if v x then (1:ℝ) else 0)
    p.probEvent (fun w : Fin m → X => 2*(Real.log 2 * flaggedCount (v ∘ w) + u) < m*μ) ≤ Real.exp (-u) ∧
    p.probEvent (fun w : Fin m → X => m*μ + u < Real.log 2 * flaggedCount (v ∘ w)) ≤ Real.exp (-u) := by
  dsimp only
  let μ := p.expect (fun x => if v x then (1:ℝ) else 0)
  constructor
  · have h := event_exp_bound p m (fun x => -Real.log 2 * (if v x then (1:ℝ) else 0))
      (u - m*μ/2) (-(μ/2)) (fun w => 2*(Real.log 2 * flaggedCount (v ∘ w) + u) < m*μ)
      (by
        intro w hw
        rw [← Finset.mul_sum]
        change _ ≤ -Real.log 2 * flaggedCount (v ∘ w)
        linarith)
      (by
        rw [flagMoment, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2:ℝ))]
        change 1 + (2⁻¹-1)*μ ≤ _
        linarith [Real.add_one_le_exp (-(μ/2))])
    convert h using 2; ring
  · have h := event_exp_bound p m (fun x => Real.log 2 * (if v x then (1:ℝ) else 0))
      (m*μ+u) μ (fun w => m*μ+u < Real.log 2 * flaggedCount (v ∘ w))
      (by
        intro w hw
        rw [← Finset.mul_sum]
        exact hw.le)
      (by
        rw [flagMoment, Real.exp_log (by norm_num : 0 < (2:ℝ))]
        change 1 + (2-1)*μ ≤ _
        linarith [Real.add_one_le_exp μ])
    convert h using 2; ring

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
