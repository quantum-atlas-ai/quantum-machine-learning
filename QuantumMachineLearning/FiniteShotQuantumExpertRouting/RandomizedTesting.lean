module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RoutingTesting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized two-point routing tests

A seed drawn independently of the world chooses a finite adaptive policy.
Expected information is charged to the mixture's expected number of shots.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

/-- The two-point error lower bound carries over to finite mixtures of actual adaptive
policies, with the square root applied to the mixture's expected cost. -/
public theorem randomizedHardErrorSum_lower {Seed : Type} [Fintype Seed]
    (law : FinDist Seed) (policy : Seed → BernoulliPolicy) {t : ℝ}
    (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4) :
    1 - Real.sqrt (8 * t ^ 2 * law.expect (fun s => expectedCost (1 / 2 + t) (policy s))) ≤
      law.expect (fun s => hardErrorSum (policy s) t) := by
  let g (s : Seed) := 8 * t ^ 2 * expectedCost (1 / 2 + t) (policy s)
  have hg (s : Seed) : 0 ≤ g s := mul_nonneg (by positivity)
    (expectedCost_nonneg (policy s) _ (by linarith) (by linarith))
  have hterm : 1 - law.expect (fun s => Real.sqrt (g s)) ≤
      law.expect (fun s => hardErrorSum (policy s) t) := by
    calc
      _ = ∑ s, law.prob s * (1 - Real.sqrt (g s)) := by
        simp only [FinDist.expect, mul_sub, mul_one, Finset.sum_sub_distrib, law.sum_one]
      _ ≤ _ := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hardErrorSum_lower (policy s) ht hquarter) (law.nonneg s)
  have hcs : (law.expect (fun s => Real.sqrt (g s))) ^ 2 ≤ law.expect g := by
    unfold FinDist.expect
    rw [← one_mul (∑ s, law.prob s * g s), ← law.sum_one]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun s _ => law.nonneg s
    · exact fun s _ => mul_nonneg (law.nonneg s) (hg s)
    · intro s _
      rw [mul_pow, Real.sq_sqrt (hg s)]
      ring_nf
      exact le_rfl
  have hroots : law.expect (fun s => Real.sqrt (g s)) ≤ Real.sqrt (law.expect g) := by
    have hnonneg : 0 ≤ law.expect g :=
      Finset.sum_nonneg fun s _ => mul_nonneg (law.nonneg s) (hg s)
    have hpos : 0 ≤ law.expect (fun s => Real.sqrt (g s)) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (law.nonneg s) (Real.sqrt_nonneg _)
    refine (sq_le_sq₀ hpos (Real.sqrt_nonneg _)).mp ?_
    rwa [Real.sq_sqrt hnonneg]
  have hscale : law.expect g = 8 * t ^ 2 * law.expect (fun s => expectedCost (1 / 2 + t) (policy s)) := by
    unfold FinDist.expect
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by dsimp [g]; ring
  rw [hscale] at hroots
  exact (sub_le_sub_left hroots 1).trans hterm

/-- If an input occurs with mass `q`, a global expected budget bounds the testing
information at that input and yields a weighted regret lower bound. -/
public theorem randomizedRareInput_error_lower {Seed : Type} [Fintype Seed]
    (law : FinDist Seed) (policy : Seed → BernoulliPolicy) {t q penalty budget : ℝ}
    (ht : 0 ≤ t) (hquarter : t ≤ 1 / 4) (hq : 0 < q) (hpenalty : 0 ≤ penalty)
    (hcost : q * law.expect (fun s => expectedCost (1 / 2 + t) (policy s)) ≤ budget)
    (hcal : 32 * t ^ 2 * budget ≤ q) :
    q * penalty / 2 ≤ q * penalty * law.expect (fun s => hardErrorSum (policy s) t) := by
  let m := law.expect (fun s => expectedCost (1 / 2 + t) (policy s))
  have hmc : 32 * t ^ 2 * m ≤ 1 := by
    apply le_of_mul_le_mul_left _ hq
    calc
      q * (32 * t ^ 2 * m) = 32 * t ^ 2 * (q * m) := by ring
      _ ≤ 32 * t ^ 2 * budget := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ ≤ q * 1 := by simpa using hcal
  have hroot : Real.sqrt (8 * t ^ 2 * m) ≤ 1 / 2 := by
    calc
      _ ≤ Real.sqrt (((1 : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by norm_num)
  have htest := randomizedHardErrorSum_lower law policy ht hquarter
  change 1 - Real.sqrt (8 * t ^ 2 * m) ≤ _ at htest
  have hhalf : (1 : ℝ) / 2 ≤ law.expect (fun s => hardErrorSum (policy s) t) := by linarith
  calc
    _ = q * penalty * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hq.le hpenalty)

end QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy
