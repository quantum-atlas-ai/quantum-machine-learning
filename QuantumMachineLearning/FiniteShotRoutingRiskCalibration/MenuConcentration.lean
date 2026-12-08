module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.BlockConfidence
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous confidence for observable menu scores

Each positive-shot stopping cost is a bounded fraction on the common row. The
same multiplicative certificate applies to its charge and to the observable
risk surrogate. Independence is required across rows only.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

private theorem exp_chord (t z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) :
    Real.exp (t*z) ≤ 1+(Real.exp t-1)*z := by
  calc
    _ = Real.exp ((1-z)*0+z*t) := by ring_nf
    _ ≤ (1-z)*Real.exp 0 + z*Real.exp t :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith [hz.2]) hz.1 (by ring)
    _ = _ := by rw [Real.exp_zero]; ring

private theorem score_moment {X : Type} [Fintype X] (p : FinDist X) (y : X → ℝ)
    (hy : ∀ x, 0 ≤ y x ∧ y x ≤ 1) (t : ℝ) :
    p.expect (fun x => Real.exp (t*y x)) ≤ 1+(Real.exp t-1)*p.expect y := by
  calc
    _ ≤ ∑ x, p.prob x*(1+(Real.exp t-1)*y x) := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (exp_chord t (y x) (hy x)) (p.nonneg x)
    _ = _ := by
      have he (x : X) : p.prob x*(1+(Real.exp t-1)*y x) = p.prob x+(Real.exp t-1)*(p.prob x*y x) := by ring
      simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,p.sum_one,FinDist.expect]

@[expose] public noncomputable def scoreReport {X : Type} {n : ℕ} (y : X → ℝ)
    (u : ℝ) (w : Fin n → X) : ℝ := min 1 (2*(Real.log 2*(∑ i, y (w i)) + u)/n)

public theorem score_prob_or {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (n : ℕ)
    (E F : (Fin n → X) → Prop) [DecidablePred E] [DecidablePred F] :
    p.probEvent (fun w => E w ∨ F w) ≤ p.probEvent E + p.probEvent F := by
  unfold FinDist.probEvent
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hn : 0 ≤ p.probOf w := Finset.prod_nonneg fun i _ => p.nonneg (w i)
  by_cases e : E w <;> by_cases f : F w <;> simp [e,f,hn]

/-- Both inequalities hold for the actual clipped report except on 2 exp(-u)
probability under the i.i.d. joint calibration row. -/
public theorem score_report_tail {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X)
    (y : X → ℝ) (hy : ∀ x, 0 ≤ y x ∧ y x ≤ 1) (n : ℕ) (hn : 0 < n) (u : ℝ) :
    p.probEvent (fun w : Fin n → X => scoreReport y u w < p.expect y ∨
      2*p.expect y+4*u/n < scoreReport y u w) ≤ 2*Real.exp (-u) := by
  let μ := p.expect y
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hunit : μ ≤ 1 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (hy x).2 (p.nonneg x))
    simpa only [μ,FinDist.expect,mul_one,p.sum_one] using hh
  have hlo := event_exp_bound p n (fun x => -Real.log 2*y x) (u-n*μ/2) (-(μ/2))
    (fun w => scoreReport y u w < μ) (by
      intro w hw
      have hraw : 2*(Real.log 2*(∑ i, y (w i))+u)/n < μ := by
        rcases min_lt_iff.mp hw with h|h
        · linarith
        · exact h
      rw [div_lt_iff₀ hn'] at hraw
      rw [← Finset.mul_sum]; linarith) (by
      have he := score_moment p y hy (-Real.log 2)
      rw [Real.exp_neg,Real.exp_log (by norm_num : 0 < (2:ℝ))] at he
      change _ ≤ Real.exp (-(p.expect y/2))
      linarith [Real.add_one_le_exp (-(p.expect y/2))])
  have hhi := event_exp_bound p n (fun x => Real.log 2*y x) (n*μ+u) μ
    (fun w => 2*μ+4*u/n < scoreReport y u w) (by
      intro w hw
      have hh := hw.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hn'] at hh
      rw [← Finset.mul_sum]
      have hx : 4*u/n*n=4*u := div_mul_cancel₀ _ hn'.ne'
      nlinarith) (by
      have he := score_moment p y hy (Real.log 2)
      rw [Real.exp_log (by norm_num : 0 < (2:ℝ))] at he
      change _ ≤ Real.exp (p.expect y)
      linarith [Real.add_one_le_exp (p.expect y)])
  have h1 : (n:ℝ)*(-(μ/2))-(u-n*μ/2) = -u := by ring
  have h2 : (n:ℝ)*μ-(n*μ+u) = -u := by ring
  rw [h1] at hlo; rw [h2] at hhi
  exact (score_prob_or p n _ _).trans (by linarith only [hlo,hhi])

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
