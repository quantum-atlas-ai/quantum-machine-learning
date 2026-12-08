module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.DyadicStopping
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihoodConcentration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concentration of the realized dyadic threshold check

The fixed-stage event uses the very crossing test of the executable policy.
The record law supplies fresh independent bits.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Extend a finite bit record into the input representation of the stopping rule.
The value outside the recorded prefix does not affect that stage. -/
@[expose] public def streamFromRecord {n : ℕ} (s : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then s ⟨i, h⟩ else false

/-- Numeric value of one measured bit. -/
@[expose] public def shotValue (b : Bool) : ℝ := if b then 1 else 0

/-- The implemented stage mean is the arithmetic average of the actual bits. -/
public theorem empiricalMean_record (K j : ℕ) (s : Fin (stageShots K j) → Bool) :
    empiricalMean K j (streamFromRecord s) = FinDist.avg shotValue s := by
  unfold empiricalMean prefixSuccesses FinDist.avg
  simp only [Nat.cast_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h : streamFromRecord s i = s i := dite_eq_left i.isLt
  rw [h]
  cases s i <;> simp [shotValue]

/-- With a nonnegative true margin, an observed crossing on the negative side has
the Hoeffding exponent of the true margin plus the stage threshold. -/
public theorem wrong_negative_crossing_tail (K j : ℕ) (p : FinDist Bool)
    (hmean : (1 : ℝ) / 2 ≤ p.prob true) :
    p.probEvent (fun s : Fin (stageShots K j) → Bool =>
      crosses K j (streamFromRecord s) = true ∧
      empiricalMean K j (streamFromRecord s) ≤ 1 / 2) ≤
      Real.exp (-2 * (stageShots K j : ℝ) *
        (p.prob true - 1 / 2 + marginThreshold j) ^ 2) := by
  let f (b : Bool) : ℝ := -shotValue b
  let u := p.prob true - 1 / 2 + marginThreshold j
  have hu : 0 < u := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hmean)
    (by unfold marginThreshold; positivity)
  have hf (b : Bool) : f b ∈ Set.Icc (-1) 0 := by cases b <;> norm_num [f, shotValue]
  have hpop : p.expect f = -p.prob true := by simp [FinDist.expect, f, shotValue]
  have havg (s : Fin (stageShots K j) → Bool) :
      FinDist.avg f s = -empiricalMean K j (streamFromRecord s) := by
    rw [empiricalMean_record]
    simp [FinDist.avg, f, Finset.sum_neg_distrib, neg_div]
  calc
    _ ≤ p.probEvent (fun s : Fin (stageShots K j) → Bool => p.expect f + u ≤ FinDist.avg f s) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        obtain ⟨hc, hs⟩ := (Finset.mem_filter.mp hs).2
        have ht := (crosses_eq_true_iff K j (streamFromRecord s)).mp hc
        rw [abs_of_nonpos (sub_nonpos.mpr hs)] at ht
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hpop, havg]
        dsimp [u]
        linarith
      · intro s _ _
        exact Finset.prod_nonneg fun i _ => p.nonneg (s i)
    _ ≤ _ := by
      simpa [u] using FiniteLikelihoodConcentration.average_upper p f _
        (-1) 0 u (stageShots_pos K j) (by norm_num) hu hf

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
