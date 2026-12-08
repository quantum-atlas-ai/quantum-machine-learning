module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalFrontier
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite-depth lower rates from the real stopped-policy information budget

The first r hard scales give a loss-price exponential in B/r plus r.
One hard scale gives a separate exponential in its per-input cap.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Sum of the r consecutive scale indices, expressed directly over the real field. -/
private theorem sum_real_scale_index {r : ℕ} (hr : 0 < r) :
    (∑ j : Fin r, (j.val : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ))]
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two r)
  push_cast [Nat.cast_sub (Nat.succ_le_of_lt hr)] at h
  linarith

/-- The joint cost of the first r scales forces the finite-depth exponential
lower bound for every admissible stopped policy. -/
public theorem criticalPrefixRegret_lower {S : Type} [Fintype S] {r : ℕ} (hr : 0 < r)
    (law : FinDist S) (policy : Fin r → S → BernoulliPolicy) (g : Fin r → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4)
    {W eps B β : ℝ} (hW : 0 < W) (heps : 0 < eps)
    (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (herror : ∀ j : Fin r, W * Real.exp (-β * (j.val : ℝ)) *
      law.expect (fun s => hardErrorSum (policy j s) (g j)) ≤ 2 * eps) :
    W / 4 * Real.exp (-(64 * B / (3 * (r : ℝ)) + β * ((r : ℝ) - 1) / 2)) ≤ eps := by
  let L := Real.log (W / (4 * eps))
  let w (j : Fin r) := W * Real.exp (-β * (j.val : ℝ))
  have hw (j : Fin r) : 0 < w j := mul_pos hW (Real.exp_pos _)
  have hlog (j : Fin r) : Real.log (w j / (4 * eps)) = L - β * (j.val : ℝ) := by
    dsimp [w, L]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hW.ne' (Real.exp_ne_zero _),
      Real.log_exp, Real.log_div hW.ne' (by positivity)]
    ring
  have hcost := critical_log_budget_lower law policy g w hg hgq hw heps hbudget herror
  have hs : (3 / 64 : ℝ) * (∑ j : Fin r, (L - β * (j.val : ℝ))) ≤ B := by
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num : (0 : ℝ) ≤ 3 / 64)).trans hcost
    intro j _
    rw [← hlog j]
    exact le_max_right _ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_real_scale_index hr] at hs
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hle : L ≤ 64 * B / (3 * (r : ℝ)) + β * ((r : ℝ) - 1) / 2 := by
    refine (mul_le_mul_iff_of_pos_left hr').mp ?_
    rw [show (r : ℝ) * (64 * B / (3 * (r : ℝ)) + β * ((r : ℝ) - 1) / 2) =
      64 * B / 3 + β * ((r : ℝ) * ((r : ℝ) - 1) / 2) by field_simp]
    linarith only [hs]
  have he := Real.exp_le_exp.mpr (neg_le_neg hle)
  have hval : Real.exp (-L) = (4 * eps) / W := by
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [hval] at he
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ W / 4 by positivity)
  rwa [show W / 4 * ((4 * eps) / W) = eps by field_simp] at hh

/-- Any hard scale yields the cap-dependent risk lower bound, even when total
budget is also constrained. -/
public theorem criticalSingleScaleCap_lower {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4)
    (B M eps : ℝ) (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (hcap : ∀ j s (i : (policy j s).Leaf), (((policy j s).leafRecord i).1.length : ℝ) ≤ M)
    (j : J) (hw : 0 ≤ w j)
    (herror : w j * law.expect (fun s => hardErrorSum (policy j s) (g j)) ≤ 2 * eps) :
    w j / 4 * Real.exp (-(16 * g j ^ 2 * M)) ≤ eps := by
  have hcap' := ((criticalExposure_feasible law policy g hg hgq B M hbudget hcap).2 j).2
  have htest := randomizedHardErrorSum_exp_lower law (policy j) (hg j) (hgq j)
  have hcomp := (Real.exp_le_exp.mpr (neg_le_neg hcap')).trans
    (show Real.exp (-criticalExposure law (policy j) (g j)) ≤
      2 * law.expect (fun s => hardErrorSum (policy j s) (g j)) by
      change Real.exp (-criticalExposure law (policy j) (g j)) / 2 ≤ _ at htest
      linarith)
  have hscaled := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ w j / 4 by positivity)
  linarith only [hscaled, herror]

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
