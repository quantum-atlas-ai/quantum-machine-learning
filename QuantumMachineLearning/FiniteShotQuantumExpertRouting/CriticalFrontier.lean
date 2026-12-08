module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalAllocation
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.ExponentialTesting
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RareWorldRates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite critical routing budget ledger

Each informative atom has probability three quarters of its squared margin.
The reference world uses a positive sign at every atom, so all conditional
stopped costs enter one expected budget. Pairwise errors are evaluated on
the same conditional policies in their two opposite sign worlds.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The exponential information bound at one hard atom, using its actual expected stopped length. -/
@[expose] public noncomputable def criticalExposure {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → BernoulliPolicy) (g : ℝ) : ℝ :=
  16 * g ^ 2 * law.expect (fun s => expectedCost (1 / 2 + g) (policy s))

/-- The atom's contribution to the all-positive expected shot bill. -/
@[expose] public noncomputable def criticalHardCost {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → BernoulliPolicy) (g : ℝ) : ℝ :=
  (3 * g ^ 2 / 4) * law.expect (fun s => expectedCost (1 / 2 + g) (policy s))

/-- Critical margins make the exposure proportional to the population cost. -/
public theorem criticalExposure_eq_cost {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → BernoulliPolicy) (g : ℝ) :
    criticalExposure law policy g = (64 / 3) * criticalHardCost law policy g := by
  unfold criticalExposure criticalHardCost
  ring

/-- The hard atom's contribution to the average of its two sign-world regrets. -/
@[expose] public noncomputable def criticalAverageRegret {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ) : ℝ :=
  (∑ j, w j * law.expect (fun s => hardErrorSum (policy j s) (g j))) / 2

/-- The finite critical averaged regret bounds the sum of actual-cost exponentials.
For a sign hypercube with local access, this average is charged across the hard inputs. -/
public theorem criticalAverageRegret_exp_lower {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * Real.exp (-criticalExposure law (policy j) (g j))) / 4 ≤
      criticalAverageRegret law policy g w := by
  unfold criticalAverageRegret
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hh := mul_le_mul_of_nonneg_left
    (randomizedHardErrorSum_exp_lower law (policy j) (hg j) (hgq j)) (hw j)
  change w j * (Real.exp (-criticalExposure law (policy j) (g j)) / 2) ≤
    w j * law.expect (fun s => hardErrorSum (policy j s) (g j)) at hh
  rw [← mul_div_assoc] at hh
  linarith only [hh]

/-- The actual exposure vector satisfies the total shot constraint and every per-input cap. -/
public theorem criticalExposure_feasible {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4) (B M : ℝ)
    (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (hcap : ∀ j s (i : (policy j s).Leaf), (((policy j s).leafRecord i).1.length : ℝ) ≤ M) :
    (∑ j, criticalExposure law (policy j) (g j)) ≤ (64 / 3) * B ∧
      ∀ j, 0 ≤ criticalExposure law (policy j) (g j) ∧
        criticalExposure law (policy j) (g j) ≤ 16 * g j ^ 2 * M := by
  constructor
  · simp_rw [criticalExposure_eq_cost]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
  · intro j
    have hp : 0 < (1 : ℝ) / 2 + g j := by linarith [hg j]
    have hp1 : (1 : ℝ) / 2 + g j < 1 := by linarith [hgq j]
    have hexpect : law.expect (fun s => expectedCost (1 / 2 + g j) (policy j s)) ≤ M := by
      calc
        _ ≤ ∑ s, law.prob s * M := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left
            (expectedCost_le_leaf_cap (policy j s) _ M hp.le hp1.le (hcap j s)) (law.nonneg s)
        _ = _ := by rw [← Finset.sum_mul, law.sum_one, one_mul]
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
      mul_nonneg (law.nonneg s) (expectedCost_nonneg (policy j s) _ hp hp1)),
      mul_le_mul_of_nonneg_left hexpect (by positivity)⟩

/-- The same actual stopped-policy exposure witnesses feasibility and the
exponential risk lower certificate for the finite critical frontier. -/
public theorem criticalFrontier_lower_certificate {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4) (hw : ∀ j, 0 ≤ w j) (B M : ℝ)
    (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (hcap : ∀ j s (i : (policy j s).Leaf), (((policy j s).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ z : J → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 16 * g j ^ 2 * M) ∧
      (∑ j, z j) ≤ (64 / 3) * B ∧
      (∑ j, w j * Real.exp (-z j)) / 4 ≤ criticalAverageRegret law policy g w := by
  have h := criticalExposure_feasible law policy g hg hgq B M hbudget hcap
  exact ⟨fun j => criticalExposure law (policy j) (g j), h.2, h.1,
    criticalAverageRegret_exp_lower law policy g w hg hgq hw⟩

/-- Actual weighted regret in a sign assignment. Since each decision has access
to its own input only, changing a sign leaves all other conditional policies fixed. -/
@[expose] public noncomputable def criticalSignRegret {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ) (sign : J → Bool) : ℝ :=
  ∑ j, w j * law.expect (fun s =>
    policyWrongMass (policy j s) (1 / 2 + if sign j then g j else -g j) (sign j))

/-- The finite hypercube contains a sign assignment realizing at least the paired regret. -/
public theorem exists_signRegret_ge_pair {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    ∃ sign, criticalAverageRegret law policy g w ≤ criticalSignRegret law policy g w sign := by
  let wrong (j : J) (b : Bool) := law.expect (fun s =>
    policyWrongMass (policy j s) (1 / 2 + if b then g j else -g j) b)
  have hpair (j : J) : wrong j true + wrong j false =
      law.expect (fun s => hardErrorSum (policy j s) (g j)) := by
    unfold wrong FinDist.expect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [ite_true, Bool.false_eq_true, ite_false, ← mul_add]
    rw [← sub_eq_add_neg, policyWrongMass_pair]
  let sign (j : J) := if wrong j false ≤ wrong j true then true else false
  refine ⟨sign, ?_⟩
  unfold criticalAverageRegret criticalSignRegret
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  rw [← hpair, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  change (wrong j true + wrong j false) / 2 ≤ wrong j (sign j)
  by_cases h : wrong j false ≤ wrong j true
  · rw [show sign j = true from ite_eq_left h]
    linarith only [h]
  · rw [show sign j = false from ite_eq_right h]
    linarith only [le_of_not_ge h]

/-- Every local stopped policy has a sign world whose regret is at least one
quarter of the optimized lower frontier. -/
public theorem criticalFrontier_clipped_lower {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4) (hw : ∀ j, 0 < w j)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (hcap : ∀ j s (i : (policy j s).Leaf), (((policy j s).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ x : ℝ, let A (j : J) := 16 * g j ^ 2 * M
      let z (j : J) := clippedExposure (w j) (A j) x
      (∑ j, z j) = min ((64 / 3) * B) (∑ j, A j) ∧
      ∃ sign, exposureRisk w z / 4 ≤ criticalSignRegret law policy g w sign := by
  obtain ⟨x, _, hx, hopt⟩ := exists_clippedExposure_optimal w (fun j => 16 * g j ^ 2 * M)
    hw (fun _ => by positivity) (show 0 ≤ (64 / 3) * B by positivity)
  obtain ⟨y, hy, hycost, hlower⟩ :=
    criticalFrontier_lower_certificate law policy g w hg hgq (fun j => (hw j).le) B M hbudget hcap
  obtain ⟨sign, hsign⟩ := exists_signRegret_ge_pair law policy g w (fun j => (hw j).le)
  have hcompare := div_le_div_of_nonneg_right (hopt y hy hycost) (show 0 ≤ (4 : ℝ) by norm_num)
  exact ⟨x, hx, sign, hcompare.trans (hlower.trans hsign)⟩

/-- Small error against each single flip forces the sum of positive logarithmic
costs into the same all-positive budget. -/
public theorem critical_log_budget_lower {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hgq : ∀ j, g j ≤ 1 / 4) (hw : ∀ j, 0 < w j)
    {eps B : ℝ} (heps : 0 < eps)
    (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (herror : ∀ j, w j * law.expect (fun s => hardErrorSum (policy j s) (g j)) ≤ 2 * eps) :
    (3 / 64) * (∑ j, max 0 (Real.log (w j / (4 * eps)))) ≤ B := by
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum ?_) hbudget
  intro j _
  let A := criticalExposure law (policy j) (g j)
  have hJ := mul_le_mul_of_nonneg_left
    (randomizedHardErrorSum_exp_lower law (policy j) (hg j) (hgq j)) (hw j).le
  change w j * (Real.exp (-A) / 2) ≤ _ at hJ
  rw [← mul_div_assoc] at hJ
  have hr : Real.exp (-A) ≤ (4 * eps) / w j := by
    apply (le_div_iff₀ (hw j)).2
    linarith only [hJ, herror j]
  have hlog := Real.log_le_log (Real.exp_pos _) hr
  have hfour : 0 < 4 * eps := by positivity
  rw [Real.log_exp, Real.log_div hfour.ne' (hw j).ne'] at hlog
  have htarget : Real.log (w j / (4 * eps)) ≤ A := by
    rw [Real.log_div (hw j).ne' hfour.ne']
    linarith
  have hA : 0 ≤ A := by
    have hp : 0 < (1 : ℝ) / 2 + g j := by linarith [hg j]
    have hp1 : (1 : ℝ) / 2 + g j < 1 := by linarith [hgq j]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
      mul_nonneg (law.nonneg s) (expectedCost_nonneg (policy j s) _ hp hp1))
  calc
    _ ≤ (3 / 64) * A := mul_le_mul_of_nonneg_left (max_le hA htarget) (by norm_num)
    _ = _ := by dsimp [A]; rw [criticalExposure_eq_cost]; ring

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
