module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RoutingTesting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential testing with actual adaptive shot costs

The affinity of finite positive laws is bounded below by Jensen and above
by the geometric mean of the total smaller and larger masses. Applying the
result to the stopped leaf laws charges information to the same finite tree.
The mixture bound allows an arbitrary finite seed distribution.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Jensen for the exponential on a finite law, including seeds with zero weight. -/
private theorem exp_expect_le_expect_exp {X : Type} [Fintype X] (p : FinDist X)
    (f : X → ℝ) : Real.exp (p.expect f) ≤ p.expect (fun x => Real.exp (f x)) := by
  simpa only [FinDist.expect, smul_eq_mul] using
    convexOn_exp.map_sum_le (t := Finset.univ) (w := p.prob) (p := f)
      (fun x _ => p.nonneg x) p.sum_one (fun _ _ => Set.mem_univ _)

/-- A finite positive pair of laws gives a summed testing error at least half
the exponential of its negative KL divergence. -/
public theorem finite_testing_exp_lower {X : Type} [Fintype X] (p q : FinDist X)
    (hp : ∀ x, 0 < p.prob x) (hq : ∀ x, 0 < q.prob x) (decision : X → Bool) :
    Real.exp (-FiniteInformationDivergence.kl p q) / 2 ≤
      FiniteInformationDivergence.errorSum p q decision := by
  let f (x : X) := -(Real.log (p.prob x) - Real.log (q.prob x)) / 2
  let a (x : X) := p.prob x * Real.exp (f x)
  have hscale : p.expect f = -FiniteInformationDivergence.kl p q / 2 := by
    unfold FinDist.expect FiniteInformationDivergence.kl
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun x _ => by dsimp [f]; ring)
  have hJ : Real.exp (-FiniteInformationDivergence.kl p q / 2) ≤ ∑ x, a x := by
    have h := exp_expect_le_expect_exp p f
    rw [hscale] at h
    simpa only [FinDist.expect, a] using h
  have hsq (x : X) : a x ^ 2 = p.prob x * q.prob x := by
    dsimp [a]
    rw [mul_pow, pow_two (Real.exp (f x)), ← Real.exp_add]
    have hf : f x + f x = Real.log (q.prob x) - Real.log (p.prob x) := by dsimp [f]; ring
    rw [hf, Real.exp_sub, Real.exp_log (hq x), Real.exp_log (hp x)]
    field_simp [(hp x).ne']
  have hminmax (x : X) : min (p.prob x) (q.prob x) * max (p.prob x) (q.prob x) =
      p.prob x * q.prob x := by
    rcases le_total (p.prob x) (q.prob x) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have hCS : (∑ x, a x) ^ 2 ≤
      (∑ x, min (p.prob x) (q.prob x)) * (∑ x, max (p.prob x) (q.prob x)) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun x _ => le_min (p.nonneg x) (q.nonneg x)
    · exact fun x _ => (p.nonneg x).trans (le_max_left _ _)
    · exact fun x _ => (hsq x).trans_le (hminmax x).symm.le
  have hmax : (∑ x, max (p.prob x) (q.prob x)) ≤ 2 := by
    calc
      _ ≤ ∑ x, (p.prob x + q.prob x) := Finset.sum_le_sum
        (fun x _ => max_le (le_add_of_nonneg_right (q.nonneg x)) (le_add_of_nonneg_left (p.nonneg x)))
      _ = _ := by rw [Finset.sum_add_distrib, p.sum_one, q.sum_one]; norm_num
  have hmin : (∑ x, min (p.prob x) (q.prob x)) ≤
      FiniteInformationDivergence.errorSum p q decision := by
    apply Finset.sum_le_sum
    intro x _
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hexpand :
      (Real.exp (-FiniteInformationDivergence.kl p q / 2)) ^ 2 =
        Real.exp (-FiniteInformationDivergence.kl p q) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsqJ := (sq_le_sq₀ (Real.exp_pos _).le ((Real.exp_pos _).le.trans hJ)).2 hJ
  rw [hexpand] at hsqJ
  have htwo := hsqJ.trans (hCS.trans (mul_le_mul_of_nonneg_left hmax
    (Finset.sum_nonneg fun x _ => le_min (p.nonneg x) (q.nonneg x))))
  linarith only [htwo, hmin]

namespace BernoulliPolicy

/-- Each adaptively stopped test has exponentially bounded summed error, with
information charged to the expected length in the positive-margin world. -/
public theorem hardErrorSum_exp_lower (policy : BernoulliPolicy) {t : ℝ}
    (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4) :
    Real.exp (-(16 * t ^ 2 * expectedCost (1 / 2 + t) policy)) / 2 ≤ hardErrorSum policy t := by
  let p : ℝ := 1 / 2 + t
  let q : ℝ := 1 / 2 - t
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have htest := finite_testing_exp_lower (policy.leafLaw p hp hp1) (policy.leafLaw q hq hq1)
    (fun i => wordMass_pos p hp hp1 (policy.leafRecord i).1)
    (fun i => wordMass_pos q hq hq1 (policy.leafRecord i).1)
    (fun i => !(policy.leafRecord i).2)
  have herr : FiniteInformationDivergence.errorSum (policy.leafLaw p hp hp1)
      (policy.leafLaw q hq hq1) (fun i => !(policy.leafRecord i).2) = hardErrorSum policy t := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : (policy.leafRecord i).2 <;> simp [h, leafLaw, p, q]
  rw [herr, leafLaw_kl, transcriptKL_eq_expectedCost p q policy hp hp1 hq hq1,
    oppositeBitKL_eq hp hq] at htest
  have hcost := mul_le_mul_of_nonneg_right (oppositeBernoulliKL_le ht hquarter)
    (expectedCost_nonneg policy p hp hp1)
  apply le_trans _ htest
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost)) (by norm_num)

/-- Independent finite randomization preserves the exponential lower bound at
the mixture's expected number of shots. -/
public theorem randomizedHardErrorSum_exp_lower {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → BernoulliPolicy) {t : ℝ}
    (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4) :
    Real.exp (-(16 * t ^ 2 * law.expect (fun s => expectedCost (1 / 2 + t) (policy s)))) / 2 ≤
      law.expect (fun s => hardErrorSum (policy s) t) := by
  let f (s : S) := -(16 * t ^ 2 * expectedCost (1 / 2 + t) (policy s))
  have hscale : law.expect f = -(16 * t ^ 2 * law.expect
      (fun s => expectedCost (1 / 2 + t) (policy s))) := by
    unfold FinDist.expect
    rw [← neg_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => by dsimp [f]; ring)
  calc
    _ = Real.exp (law.expect f) / 2 := by rw [hscale]
    _ ≤ law.expect (fun s => Real.exp (f s)) / 2 :=
      div_le_div_of_nonneg_right (exp_expect_le_expect_exp law f) (by norm_num)
    _ ≤ _ := by
      unfold FinDist.expect
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro s _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hardErrorSum_exp_lower (policy s) ht hquarter) (law.nonneg s)

end BernoulliPolicy
end QuantumMachineLearning.FiniteShotQuantumExpertRouting
