module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalFixedShots
import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalFrontier
import Mathlib.Tactic.NormNum

/-! Strict consumers for the two finite-depth routing certificates and the clipped allocation. -/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

example : clippedExposure (Real.exp 3) 2 0 = 2 := by
  unfold clippedExposure
  rw [Real.log_exp]
  norm_num

example : clippedExposure (Real.exp 1) 2 0 = 1 := by
  unfold clippedExposure
  rw [Real.log_exp]
  norm_num

example : clippedExposure (Real.exp (-1)) 2 0 = 0 := by
  unfold clippedExposure
  rw [Real.log_exp]
  norm_num

example (tie : Bool) (s : Fin 0 → Bool) : fixedShotDecision tie s = tie := by
  simp [fixedShotDecision]

example {S J : Type} [Fintype S] [Fintype J]
    (law : FinDist S) (policy : J → S → BernoulliPolicy) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) (hq : ∀ j, g j ≤ 1 / 4) (hw : ∀ j, 0 < w j)
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbudget : (∑ j, criticalHardCost law (policy j) (g j)) ≤ B)
    (hcap : ∀ j s (i : (policy j s).Leaf), (((policy j s).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ x : ℝ, (∑ j, clippedExposure (w j) (16 * g j ^ 2 * M) x) =
        min ((64 / 3) * B) (∑ j, 16 * g j ^ 2 * M) ∧
      ∃ sign : J → Bool,
        exposureRisk w (fun j => clippedExposure (w j) (16 * g j ^ 2 * M) x) / 4 ≤
          criticalSignRegret law policy g w sign :=
  criticalFrontier_clipped_lower law policy g w hg hq hw hB hM hbudget hcap

example {J : Type} [Fintype J] (g w : J → ℝ) (B : ℝ) (hg : ∀ j, 0 < g j)
    (hw : ∀ j, 0 < w j) (hB : (∑ j, 3 * g j ^ 2 / 4) ≤ B) :
    ∃ x : ℝ, ∀ j, criticalRoundedShots (g j) (clippedExposure (w j) 0 x) = 0 := by
  obtain ⟨x, _, hcap, _, _⟩ := criticalFrontier_clipped_upper g w B 0 hg hw hB
  refine ⟨x, fun j => Nat.le_zero.mp ?_⟩
  simpa only [Nat.cast_zero, mul_zero] using hcap j

example {J : Type} [Fintype J] (g w : J → ℝ) (B : ℝ) (M : ℕ)
    (hg : ∀ j, 0 < g j) (hw : ∀ j, 0 < w j) (hB : (∑ j, 3 * g j ^ 2 / 4) ≤ B)
    (p : J → FinDist Bool) (sign tie : J → Bool)
    (hp : ∀ j, orientedMargin (sign j) ((p j).prob true) = g j) :
    ∃ x : ℝ, let z (j : J) := clippedExposure (w j) (2 * g j ^ 2 * (M : ℝ)) x
      (∑ j, w j * fixedShotError (p j) (criticalRoundedShots (g j) (z j)) (sign j) (tie j)) ≤
        exposureRisk w z := by
  obtain ⟨x, _, _, _, hrisk⟩ := criticalFrontier_clipped_upper g w B M hg hw hB
  exact ⟨x, hrisk p sign tie hp⟩

#print axioms exists_clippedExposure_optimal
#print axioms criticalFrontier_clipped_lower
#print axioms criticalFrontier_clipped_upper
