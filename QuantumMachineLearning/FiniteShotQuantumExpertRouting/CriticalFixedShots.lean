module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalAllocation
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.FullRecordRouting
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A feasible fixed-shot policy from critical exposures

Each visible input uses one integer length, obtained by rounding its exposure up.
The error bound holds for both signs and for every choice on ties and empty records.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The majority on the measured record, with an externally supplied tie decision. -/
@[expose] public noncomputable def fixedShotDecision {n : ℕ} (tie : Bool) (s : Fin n → Bool) : Bool :=
  if n = 0 then tie
  else if FinDist.avg shotValue s = 1 / 2 then tie
  else decide (1 / 2 < FinDist.avg shotValue s)

/-- The probability that the majority decision differs from the actual sign. -/
@[expose] public noncomputable def fixedShotError (p : FinDist Bool) (n : ℕ) (sign tie : Bool) : ℝ :=
  p.probEvent (fun s : Fin n → Bool => fixedShotDecision tie s ≠ sign)

private theorem fixedShot_wrong_side {n : ℕ} (hn : 0 < n) (sign tie : Bool) (s : Fin n → Bool)
    (h : fixedShotDecision tie s ≠ sign) : orientedMargin sign (FinDist.avg shotValue s) ≤ 0 := by
  by_contra hside
  have hside' := lt_of_not_ge hside
  apply h
  cases sign with
  | false =>
    have hlt : FinDist.avg shotValue s < 1 / 2 := by simpa [orientedMargin] using hside'
    rw [fixedShotDecision, ite_eq_right hn.ne', ite_eq_right hlt.ne]
    exact decide_eq_false_iff_not.mpr (not_lt_of_ge hlt.le)
  | true =>
    have hlt : 1 / 2 < FinDist.avg shotValue s := by simpa [orientedMargin] using hside'
    rw [fixedShotDecision, ite_eq_right hn.ne', ite_eq_right hlt.ne']
    exact decide_eq_true hlt

/-- Hoeffding controls the actual fixed-shot error for each sign, including ties. -/
public theorem fixedShotError_le (p : FinDist Bool) (n : ℕ) (sign tie : Bool) {g : ℝ}
    (hg : 0 < g) (hp : orientedMargin sign (p.prob true) = g) :
    fixedShotError p n sign tie ≤ Real.exp (-2 * (n : ℝ) * g ^ 2) := by
  by_cases hn : n = 0
  · calc
      _ ≤ ∑ s : Fin n → Bool, p.probOf s := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro s _ _
        exact Finset.prod_nonneg fun i _ => p.nonneg (s i)
      _ = _ := by rw [p.sum_probOf, hn]; simp
  have ht := oriented_record_tail (Nat.pos_of_ne_zero hn) p sign g hg
  rw [hp, sub_self] at ht
  refine le_trans ?_ ht
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fixedShot_wrong_side
      (Nat.pos_of_ne_zero hn) sign tie s (Finset.mem_filter.mp hs).2⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

/-- Round a requested effective exposure up to an integer number of shots. -/
@[expose] public noncomputable def criticalRoundedShots (g z : ℝ) : ℕ :=
  ⌈z / (2 * g ^ 2)⌉₊

private theorem criticalRoundedShots_bounds {g z : ℝ} {M : ℕ} (hg : 0 < g) (hz : 0 ≤ z)
    (hcap : z ≤ 2 * g ^ 2 * (M : ℝ)) :
    criticalRoundedShots g z ≤ M ∧
    z ≤ (criticalRoundedShots g z : ℝ) * (2 * g ^ 2) ∧
    (3 * g ^ 2 / 4) * (criticalRoundedShots g z : ℝ) ≤ (3 / 8) * z + 3 * g ^ 2 / 4 := by
  have hdenom : 0 < 2 * g ^ 2 := by positivity
  have hzratio : 0 ≤ z / (2 * g ^ 2) := div_nonneg hz hdenom.le
  have hceil := Nat.ceil_lt_add_one hzratio
  have hscale := (lt_div_iff₀ hdenom).mp (show
      (criticalRoundedShots g z : ℝ) - 1 < z / (2 * g ^ 2) by
    exact sub_lt_iff_lt_add.mpr hceil)
  refine ⟨Nat.ceil_le.mpr ((div_le_iff₀ hdenom).mpr (by simpa only [mul_comm (M : ℝ)] using hcap)),
    (div_le_iff₀ hdenom).mp (Nat.le_ceil _), ?_⟩
  linarith only [hscale]

/-- The rounded allocation obeys both budgets and achieves the exponential certificate
for every assignment of Bernoulli signs and every choice of tie decisions. -/
public theorem criticalFixedShots_upper {J : Type} [Fintype J]
    (g w z : J → ℝ) (B : ℝ) (M : ℕ) (hg : ∀ j, 0 < g j) (hw : ∀ j, 0 ≤ w j)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 2 * g j ^ 2 * (M : ℝ))
    (hbudget : (∑ j, z j) ≤ 8 * (B - ∑ j, 3 * g j ^ 2 / 4) / 3) :
    (∀ j, criticalRoundedShots (g j) (z j) ≤ M) ∧
    (∑ j, (3 * g j ^ 2 / 4) * (criticalRoundedShots (g j) (z j) : ℝ)) ≤ B ∧
    ∀ (p : J → FinDist Bool) (sign tie : J → Bool),
      (∀ j, orientedMargin (sign j) ((p j).prob true) = g j) →
      (∑ j, w j * fixedShotError (p j) (criticalRoundedShots (g j) (z j)) (sign j) (tie j)) ≤
        exposureRisk w z := by
  have hround j := criticalRoundedShots_bounds (hg j) (hz j).1 (hz j).2
  refine ⟨fun j => (hround j).1, ?_, ?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hround j).2.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith only [hsum, hbudget]
  intro p sign tie hp
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hw j)
  refine (fixedShotError_le (p j) _ (sign j) (tie j) (hg j) (hp j)).trans ?_
  apply Real.exp_le_exp.mpr
  linarith only [(hround j).2.1]

/-- The optimized upper frontier has an integer majority policy feasible for both
budgets, with error control simultaneous over all input sign worlds. -/
public theorem criticalFrontier_clipped_upper {J : Type} [Fintype J]
    (g w : J → ℝ) (B : ℝ) (M : ℕ) (hg : ∀ j, 0 < g j) (hw : ∀ j, 0 < w j)
    (hB : (∑ j, 3 * g j ^ 2 / 4) ≤ B) :
    ∃ x : ℝ, let A (j : J) := 2 * g j ^ 2 * (M : ℝ)
      let U := 8 * (B - ∑ j, 3 * g j ^ 2 / 4) / 3
      let z (j : J) := clippedExposure (w j) (A j) x
      (∑ j, z j) = min U (∑ j, A j) ∧
      (∀ j, criticalRoundedShots (g j) (z j) ≤ M) ∧
      (∑ j, (3 * g j ^ 2 / 4) * (criticalRoundedShots (g j) (z j) : ℝ)) ≤ B ∧
      ∀ (p : J → FinDist Bool) (sign tie : J → Bool),
        (∀ j, orientedMargin (sign j) ((p j).prob true) = g j) →
        (∑ j, w j * fixedShotError (p j) (criticalRoundedShots (g j) (z j)) (sign j) (tie j)) ≤
          exposureRisk w z := by
  have hU : 0 ≤ 8 * (B - ∑ j, 3 * g j ^ 2 / 4) / 3 := by
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hB)) (by norm_num)
  obtain ⟨x, hz, hsum, _⟩ := exists_clippedExposure_optimal w
    (fun j => 2 * g j ^ 2 * (M : ℝ)) hw (fun _ => by positivity) hU
  refine ⟨x, hsum, criticalFixedShots_upper g w _ B M hg (fun j => (hw j).le) hz ?_⟩
  exact hsum.trans_le (min_le_left _ _)

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
