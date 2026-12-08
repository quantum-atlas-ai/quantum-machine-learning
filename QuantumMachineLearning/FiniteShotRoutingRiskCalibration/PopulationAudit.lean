module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.SequentialAudit
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.PopulationRouting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-population reference flags

The price-weighted input masses include independent retention and any simulated
candidate seed. Both sides of the bracket use the same flag on one record.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Terminal probability of flagging a retained input. -/
@[expose] public noncomputable def flagProbability (sch : ScheduledShots) (K : ℕ)
    (p : FinDist Bool) (a : Bool) : ℝ :=
  p.probEvent (fun s : Fin (sch.shots K) → Bool => ¬ agreed sch K a (streamFromRecord s))

/-- The flag is the exact complement of ever accepting on the same complete record. -/
public theorem flagProbability_complement (sch : ScheduledShots) (K : ℕ) (p : FinDist Bool)
    (a : Bool) : flagProbability sch K p a +
    p.probEvent (fun s : Fin (sch.shots K) → Bool => agreed sch K a (streamFromRecord s)) = 1 := by
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s => agreed sch K a (streamFromRecord s)) (fun s : Fin (sch.shots K) → Bool => p.probOf s)).trans
    (p.sum_probOf _)

/-- Weighted ideal-sign error of a candidate on finitely many row types, with ties positive. -/
@[expose] public noncomputable def priceRisk {X : Type*} [Fintype X] (w : X → ℝ)
    (p : X → FinDist Bool) (a : X → Bool) : ℝ :=
  ∑ x, if a x = trueExpert (p x) then 0 else w x

/-- If the false-agreement tails fit the error allowance, the population flag average
covers the true priced error on every finite law, including threshold ties. -/
public theorem priceRisk_lower {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (sch : ScheduledShots) (K : ℕ) (η : ℝ)
    (hspend : (∑ j : Fin (K+1), Real.exp (-2 * (sch.shots j : ℝ) * marginThreshold j ^ 2)) ≤ η) :
    (1 - η) * priceRisk w p a ≤ ∑ x, w x * flagProbability sch K (p x) (a x) := by
  unfold priceRisk
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : a x = trueExpert (p x)
  · simp only [ite_eq_left h, mul_zero]
    apply mul_nonneg (hw x)
    exact Finset.sum_nonneg fun z _ => Finset.prod_nonneg fun i _ => (p x).nonneg (z i)
  · simp only [ite_eq_right h]
    have hga : orientedMargin (a x) ((p x).prob true) ≤ 0 := by
      by_cases hp : (1 : ℝ) / 2 ≤ (p x).prob true
      · have ht : trueExpert (p x) = true := decide_eq_true hp
        have ha : a x = false := Bool.eq_false_of_ne_true (ht ▸ h)
        simpa [ha, orientedMargin] using hp
      · have ht : trueExpert (p x) = false := decide_eq_false_iff_not.mpr hp
        have ha : a x = true := Bool.eq_true_of_ne_false (ht ▸ h)
        simpa [ha, orientedMargin] using (le_of_not_ge hp)
    have hl := (falseAgreement_le sch K (p x) (a x) hga).trans hspend
    have hc := flagProbability_complement sch K (p x) (a x)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw x)

/-- Under a finite weighted margin-tail bound, the same audit's excess flag probability
is bounded by a small-margin mass plus an integrated Gaussian. -/
public theorem priceRisk_upper {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (sch : ScheduledShots) (K : ℕ)
    (C s : ℝ) (hs : 0 < s)
    (htail : ∀ u > 0, marginMass w (fun x => bernoulliMargin (p x)) u ≤ C * u ^ s) :
    (∑ x, w x * flagProbability sch K (p x) (a x)) ≤ priceRisk w p a +
      C * (2 * marginThreshold K) ^ s +
      C * (1 : ℝ) ^ s * ((sch.shots K : ℝ) / 2) ^ (-(s/2)) * Real.Gamma (1+s/2) := by
  let g (x : X) := bernoulliMargin (p x)
  have hb : 0 < marginThreshold K := by unfold marginThreshold; positivity
  have hgauss := gaussian_margin_sum_le w g C s 1 ((sch.shots K : ℝ)/2) hw
    (fun x => abs_nonneg _) hs zero_lt_one (by exact div_pos (Nat.cast_pos.mpr (sch.positive K)) (by norm_num)) htail
  have hsum : (∑ x, w x * flagProbability sch K (p x) (a x)) ≤ priceRisk w p a +
      marginMass w g (2 * marginThreshold K) +
      ∑ x, w x * Real.exp (-((sch.shots K : ℝ) / 2) * (g x / 1) ^ 2) := by
    unfold priceRisk marginMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hunit : flagProbability sch K (p x) (a x) ≤ 1 := by
      have hc := flagProbability_complement sch K (p x) (a x)
      have hp : 0 ≤ (p x).probEvent (fun z : Fin (sch.shots K) → Bool => agreed sch K (a x) (streamFromRecord z)) :=
        Finset.sum_nonneg fun z _ => Finset.prod_nonneg fun i _ => (p x).nonneg (z i)
      linarith
    have htotal : w x * flagProbability sch K (p x) (a x) ≤ w x :=
      (mul_le_mul_of_nonneg_left hunit (hw x)).trans_eq (mul_one _)
    have he : 0 ≤ w x * Real.exp (-((sch.shots K : ℝ) / 2) * (g x / 1) ^ 2) :=
      mul_nonneg (hw x) (Real.exp_pos _).le
    split_ifs with ha hg hg
    · linarith
    · have h := unresolved_le sch K K le_rfl (p x) (a x) (by
        rw [ha, oriented_trueExpert]; exact (le_of_not_ge hg))
      change flagProbability sch K (p x) (a x) ≤ _ at h
      rw [ha, oriented_trueExpert] at h
      rw [← ha] at h
      apply (mul_le_mul_of_nonneg_left h (hw x)).trans
      simp only [zero_add, div_one]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply Real.exp_le_exp.mpr
      dsimp [g]
      ring_nf
      exact le_rfl
    · linarith [hw x]
    · linarith
  exact hsum.trans (add_le_add (add_le_add le_rfl (htail (2 * marginThreshold K) (by positivity))) hgauss)

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
