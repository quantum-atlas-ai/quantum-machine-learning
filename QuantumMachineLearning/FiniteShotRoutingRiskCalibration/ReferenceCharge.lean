module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PopulationAudit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual reference preparations and fixed-tail block cost

An unresolved row consumes the difference between two cumulative stage counts.
Every summand below uses the same master record as the returned flag.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Additional preparations needed to extend the actual prefix by one stage. -/
@[expose] public def extraShots (sch : ScheduledShots) (j : ℕ) : ℝ :=
  (sch.shots (j+1) : ℝ) - sch.shots j

/-- Preparations consumed when earlier one-sided agreement discontinues a row. -/
@[expose] public noncomputable def rowCharge (sch : ScheduledShots) (a : Bool) (s : ℕ → Bool) : ℕ → ℝ
  | 0 => sch.shots 0
  | j+1 => rowCharge sch a s j + if agreed sch j a s then 0 else extraShots sch j

/-- Each prefix is charged at most once, even when agreement never occurs. -/
public theorem rowCharge_le (sch : ScheduledShots) (a : Bool) (s : ℕ → Bool) (k : ℕ) :
    rowCharge sch a s k ≤ sch.shots k := by
  induction k with
  | zero => exact le_rfl
  | succ j ih =>
    have hm : (sch.shots j : ℝ) ≤ sch.shots (j+1) := by exact_mod_cast (sch.increasing (Nat.le_succ j))
    rw [rowCharge]
    split
    · linarith
    · unfold extraShots; linarith

/-- Reading a larger master record leaves every prefix acceptance event unchanged. -/
private theorem unresolved_prefix (sch : ScheduledShots) (a : Bool) (j K : ℕ) (hj : j ≤ K)
    (p : FinDist Bool) :
    p.probEvent (fun z : Fin (sch.shots K) → Bool => ¬ agreed sch j a (streamFromRecord z)) =
      flagProbability sch j p a := by
  let h := sch.increasing hj
  have hm (z : Fin (sch.shots K) → Bool) (i : Fin (j+1)) :
      sch.empiricalMean i (streamFromRecord z) =
      sch.empiricalMean i (streamFromRecord (recordPrefix h z)) := by
    unfold ScheduledShots.empiricalMean prefixSuccesses
    congr 2
    apply Finset.sum_congr rfl
    intro r hr
    have hrj : r < sch.shots j := (Finset.mem_range.mp hr).trans_le (sch.increasing (Nat.le_of_lt_succ i.isLt))
    have hrK := hrj.trans_le h
    simp [streamFromRecord, recordPrefix, hrj, hrK]
  have hs (z : Fin (sch.shots K) → Bool) : agreed sch j a (streamFromRecord z) ↔
      agreed sch j a (streamFromRecord (recordPrefix h z)) := by
    unfold agreed
    exact exists_congr fun i => by rw [hm z i]
  calc
    _ = p.probEvent (fun z : Fin (sch.shots K) → Bool =>
          ¬ agreed sch j a (streamFromRecord (recordPrefix h z))) := by
      simp only [FinDist.probEvent, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      rw [hs]
    _ = _ := by
      unfold flagProbability
      convert probEvent_recordPrefix p h (fun z => ¬ agreed sch j a (streamFromRecord z)) using 1 <;>
        unfold FinDist.probEvent <;> congr 1 <;> ext z <;> simp

/-- Expected cost under a fixed Bernoulli input law is exactly initial charge plus
each incremental charge times its actual probability of being required. -/
public theorem rowCharge_expect (sch : ScheduledShots) (a : Bool) (p : FinDist Bool)
    (K j : ℕ) (h : j ≤ K) :
    (∑ z : Fin (sch.shots K) → Bool, p.probOf z * rowCharge sch a (streamFromRecord z) j) =
      sch.shots 0 + ∑ i ∈ Finset.range j, extraShots sch i * flagProbability sch i p a := by
  induction j with
  | zero => simp [rowCharge, ← Finset.sum_mul, p.sum_probOf]
  | succ j ih =>
    have hj : j ≤ K := (Nat.le_succ j).trans h
    simp only [rowCharge, mul_add, Finset.sum_add_distrib, ih hj, Finset.sum_range_succ]
    rw [← add_assoc]
    congr 1
    rw [← unresolved_prefix sch a j K hj p, FinDist.probEvent, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases ha : agreed sch j a (streamFromRecord z) <;> simp [ha, mul_comm]

/-- The integrated fixed-tail estimate for a prefix's correctly routed residual mass. -/
@[expose] public noncomputable def prefixResidual (sch : ScheduledShots) (C s : ℝ) (j : ℕ) : ℝ :=
  C * (2 * marginThreshold j) ^ s +
    C * (1 : ℝ) ^ s * ((sch.shots j : ℝ)/2) ^ (-(s/2)) * Real.Gamma (1+s/2)

/-- Total mean reference charge in a population, with weights absorbing input mass and
independent D-retention. Wrong rows pay at most the terminal charge per unit risk. -/
public theorem populationCharge_upper {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (sch : ScheduledShots) (K : ℕ) (C s : ℝ) (hs : 0 < s)
    (htail : ∀ u > 0, marginMass w (fun x => bernoulliMargin (p x)) u ≤ C * u ^ s) :
    (∑ x, w x * ∑ z : Fin (sch.shots K) → Bool, (p x).probOf z *
      rowCharge sch (a x) (streamFromRecord z) K) ≤
      (∑ x, w x) * sch.shots 0 +
      ∑ j ∈ Finset.range K, extraShots sch j * (priceRisk w p a + prefixResidual sch C s j) := by
  simp_rw [rowCharge_expect sch _ _ K K le_rfl, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  have hh : (∑ x, w x * flagProbability sch j (p x) (a x)) ≤ priceRisk w p a + prefixResidual sch C s j := by
    simpa only [prefixResidual, add_assoc] using priceRisk_upper w hw p a sch j C s hs htail
  have hn : 0 ≤ extraShots sch j := by
    apply sub_nonneg.mpr
    exact_mod_cast (sch.increasing (Nat.le_succ j))
  calc
    _ = extraShots sch j * ∑ x, w x * flagProbability sch j (p x) (a x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hn

/-- Mean charge across a full block of independent uncensored rows is its single-row
mean times the number of calibration inputs; the row variable can include all its coins. -/
public theorem blockCharge_mean {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (cost : X → ℝ) (m : ℕ) :
    (∑ z : Fin m → X, ρ.probOf z * ∑ i, cost (z i)) = m * ρ.expect cost := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [ρ.expect_coord _ cost]
  simp [FinDist.expect]

/-- Under a hard total reference allowance, the probability of clipping the actual
independent block is bounded by its total mean charge divided by that allowance. -/
public theorem hardCap_clip_probability {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (cost : X → ℝ) (hc : ∀ x, 0 ≤ cost x) (m : ℕ) (q : ℝ) (hq : 0 < q) :
    ρ.probEvent (fun z : Fin m → X => q < ∑ i, cost (z i)) ≤ m * ρ.expect cost / q := by
  rw [le_div_iff₀ hq, ← blockCharge_mean ρ cost m]
  unfold FinDist.probEvent
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro z _
  have hm : 0 ≤ ρ.probOf z := Finset.prod_nonneg fun i _ => ρ.nonneg (z i)
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h.le hm
  · exact mul_nonneg hm (Finset.sum_nonneg (fun i _ => hc (z i)))

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
