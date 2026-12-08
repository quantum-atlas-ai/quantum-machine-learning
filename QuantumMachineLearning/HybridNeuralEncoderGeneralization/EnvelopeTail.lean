module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A one-sided empirical envelope bound

An envelope is a predeclared function taking values in the unit interval. The
multiplicative tail detects when its population mean exceeds both twice the
empirical mean and the prescribed budget-dependent remainder.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

private theorem exp_neg_log_two_mul_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Real.exp (-(Real.log 2) * x) ≤ 1 - x / 2 := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(Real.log 2)))
    (sub_nonneg.mpr hx.2) hx.1 (show (1 - x) + x = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  rw [mul_comm (-(Real.log 2)) x]
  nlinarith only [h]

/-- A declared bounded envelope can be estimated on the training sample, with a
logarithmic confidence charge divided by sample size. -/
public theorem empiricalEnvelope_tail {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : FinDist X) (e : X → ℝ) (hn : 0 < n) (he : ∀ x, e x ∈ Set.Icc 0 1)
    (r : ℝ) (hr : 0 ≤ r) :
    p.probEvent (fun s : Fin n → X => 2 * FinDist.avg e s + 8 * r / (n : ℝ) ≤ p.expect e) ≤
      Real.exp (-r) := by
  let μ := p.expect e
  let theta := Real.log 2
  let a := -(n : ℝ) * μ / 2
  let b := -theta * (n : ℝ) * μ / 2
  let m (x : X) := Real.exp (-theta * e x)
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htheta : 0 ≤ theta := Real.log_nonneg (by norm_num)
  have htheta' : theta ≤ 3 / 4 := by
    dsimp [theta]
    linarith [Real.log_two_lt_d9]
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (he x).1
  have hm : p.expect m ≤ Real.exp (-μ / 2) := by
    calc
      _ ≤ ∑ x, p.prob x * (1 - e x / 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (exp_neg_log_two_mul_le (he x)) (p.nonneg x)
      _ = 1 - μ / 2 := by
        simp only [mul_sub, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div, p.sum_one]
        rfl
      _ ≤ _ := by linarith [Real.add_one_le_exp (-μ / 2)]
  have hmprod : (∑ s : Fin n → X, p.probOf s * Real.exp (-theta * (∑ i, e (s i)))) ≤
      Real.exp a := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    rw [p.expect_prod (fun _ => m)]
    calc
      _ ≤ ∏ _i : Fin n, Real.exp (-μ / 2) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.sum_nonneg fun x _ =>
            mul_nonneg (p.nonneg x) (Real.exp_nonneg _)
        · intro i _
          exact hm
      _ = Real.exp a := by
        rw [← Real.exp_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        dsimp [a]
        ring
  have hweighted :
      p.probEvent (fun s : Fin n → X => 2 * FinDist.avg e s + 8 * r / (n : ℝ) ≤ μ) *
        Real.exp b ≤ Real.exp a := by
    refine le_trans ?_ hmprod
    simp only [FinDist.probEvent, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro s _
    have hspos : 0 ≤ p.probOf s :=
      Finset.prod_nonneg fun i _ => p.nonneg (s i)
    split_ifs with h
    · apply mul_le_mul_of_nonneg_left _ hspos
      apply Real.exp_le_exp.mpr
      have h' := (div_le_iff₀ hpos).mp
        (show (∑ i, e (s i)) / (n : ℝ) ≤ μ / 2 by
          have hrem : 0 ≤ 8 * r / (n : ℝ) := div_nonneg (by positivity) hpos.le
          dsimp [FinDist.avg] at h
          linarith)
      dsimp [b]
      linarith [mul_le_mul_of_nonneg_left h' htheta]
    · simp only [zero_mul]
      exact mul_nonneg hspos (Real.exp_nonneg _)
  by_cases hex : ∃ s : Fin n → X, 2 * FinDist.avg e s + 8 * r / (n : ℝ) ≤ μ
  swap
  · rw [show p.probEvent (fun s : Fin n → X =>
        2 * FinDist.avg e s + 8 * r / (n : ℝ) ≤ p.expect e) = 0 by
      simp only [FinDist.probEvent, Finset.sum_filter]
      exact Finset.sum_eq_zero fun s _ => ite_eq_right (fun hs => hex ⟨s, hs⟩)]
    exact Real.exp_nonneg _
  obtain ⟨s, hs⟩ := hex
  have havg : 0 ≤ FinDist.avg e s :=
    div_nonneg (Finset.sum_nonneg fun i _ => (he (s i)).1) hpos.le
  have hbound : 8 * r ≤ μ * (n : ℝ) := (div_le_iff₀ hpos).mp
    (show 8 * r / (n : ℝ) ≤ μ by linarith)
  have ha : a - b ≤ -r := by
    have hh := mul_le_mul_of_nonneg_right htheta' (mul_nonneg hpos.le hμ)
    dsimp [a, b]
    nlinarith
  calc
    _ ≤ Real.exp a / Real.exp b := (le_div_iff₀ (Real.exp_pos b)).mpr hweighted
    _ = Real.exp (a - b) := (Real.exp_sub a b).symm
    _ ≤ _ := Real.exp_le_exp.mpr ha

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
