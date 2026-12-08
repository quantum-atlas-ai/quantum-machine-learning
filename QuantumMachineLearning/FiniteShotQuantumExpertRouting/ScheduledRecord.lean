module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.ScheduledStopping
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.FullRecordRouting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent-record bounds for a prescribed dyadic schedule

Fixed-stage probabilities use the product marginal of the one record from which
the procedure computes both its return value and its shot charge.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting.ScheduledShots

/-- The implemented stage mean is the arithmetic average of the actual bits. -/
public theorem empiricalMean_record (schedule : ScheduledShots) (j : ℕ) (s : Fin (schedule.shots j) → Bool) :
    empiricalMean schedule j (streamFromRecord s) = FinDist.avg shotValue s := by
  unfold empiricalMean prefixSuccesses FinDist.avg
  simp only [Nat.cast_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h : streamFromRecord s i = s i := dite_eq_left i.isLt
  rw [h]
  cases s i <;> simp [shotValue]

/-- The empirical mean on a longer record agrees with the mean on its stage prefix. -/
public theorem empiricalMean_prefix (schedule : ScheduledShots) (j n : ℕ) (hn : schedule.shots j ≤ n)
    (s : Fin n → Bool) :
    empiricalMean schedule j (streamFromRecord s) =
      empiricalMean schedule j (streamFromRecord (recordPrefix hn s)) := by
  unfold empiricalMean prefixSuccesses
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hfull : i < n := h.trans_le hn
  simp [streamFromRecord, recordPrefix, h, hfull]

/-- An actual positive-expert rejection puts the stopped empirical mean below one half. -/
private theorem mean_le_half_of_reject (schedule : ScheduledShots) (K : ℕ) (s : ℕ → Bool)
    (h : selectExpert schedule K s = false) :
    empiricalMean schedule (stopStage schedule s 0 K) s ≤ 1 / 2 := by
  simp only [selectExpert, decide_eq_false_iff_not] at h
  let j := stopStage schedule s 0 K
  have hc : 2 * prefixSuccesses s (schedule.shots j) ≤ schedule.shots j := by
    dsimp [j]
    omega
  have hc' : (2 : ℝ) * (prefixSuccesses s (schedule.shots j) : ℝ) ≤ (schedule.shots j : ℝ) := by
    exact_mod_cast hc
  unfold empiricalMean
  change (prefixSuccesses s (schedule.shots j) : ℝ) / (schedule.shots j : ℝ) ≤ 1 / 2
  apply (div_le_iff₀ (Nat.cast_pos.mpr (schedule.positive j))).mpr
  linarith

/-- An actual positive-expert choice puts the stopped empirical mean at or above one half. -/
private theorem half_le_mean_of_accept (schedule : ScheduledShots) (K : ℕ) (s : ℕ → Bool) (h : selectExpert schedule K s = true) :
    1 / 2 ≤ empiricalMean schedule (stopStage schedule s 0 K) s := by
  simp only [selectExpert, decide_eq_true_eq] at h
  let j := stopStage schedule s 0 K
  have hc : (schedule.shots j : ℝ) ≤ 2 * (prefixSuccesses s (schedule.shots j) : ℝ) := by
    exact_mod_cast h
  unfold empiricalMean
  change 1 / 2 ≤ (prefixSuccesses s (schedule.shots j) : ℝ) / (schedule.shots j : ℝ)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (schedule.positive j))).mpr
  linarith

/-- A lower tail in either orientation, lifted to the law of the same longer record. -/
public theorem oriented_stage_tail (schedule : ScheduledShots) (j n : ℕ) (hn : schedule.shots j ≤ n)
    (p : FinDist Bool) (b : Bool) (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → Bool =>
      orientedMargin b (empiricalMean schedule j (streamFromRecord s)) ≤
        orientedMargin b (p.prob true) - u) ≤ Real.exp (-2 * (schedule.shots j : ℝ) * u ^ 2) := by
  simp_rw [empiricalMean_prefix schedule j n hn]
  rw [probEvent_recordPrefix p hn (fun s =>
    orientedMargin b (empiricalMean schedule j (streamFromRecord s)) ≤ orientedMargin b (p.prob true) - u)]
  simp_rw [empiricalMean_record]
  exact oriented_record_tail (schedule.positive j) p b u hu

/-- When the final choice is wrong, the stopped mean is on the wrong side of one half. -/
private theorem orientedMean_nonpos_of_wrong (schedule : ScheduledShots) (K : ℕ) (s : ℕ → Bool) (b : Bool)
    (h : selectExpert schedule K s ≠ b) :
    orientedMargin b (empiricalMean schedule (stopStage schedule s 0 K) s) ≤ 0 := by
  cases b with
  | false =>
    have hs : selectExpert schedule K s = true := Bool.eq_true_of_ne_false h
    simpa [orientedMargin] using half_le_mean_of_accept schedule K s hs
  | true =>
    have hs : selectExpert schedule K s = false := Bool.eq_false_of_ne_true h
    simpa [orientedMargin] using mean_le_half_of_reject schedule K s hs

/-- The absolute distance from one half does not depend on the orientation. -/
private theorem abs_orientedMargin (b : Bool) (x : ℝ) : |orientedMargin b x| = |x - 1 / 2| := by
  cases b
  · simp only [orientedMargin, Bool.false_eq_true, ite_false, abs_sub_comm]
  · simp [orientedMargin]

/-- In either orientation, the realized rule's error is controlled by the early crossing tails
and terminal mean tail on one master record. -/
public theorem rejectCorrect_le_stageSum (schedule : ScheduledShots) (K : ℕ) (p : FinDist Bool) (b : Bool)
    (hmean : 0 < orientedMargin b (p.prob true)) :
    p.probEvent (fun s : Fin (schedule.shots K) → Bool =>
      selectExpert schedule K (streamFromRecord s) ≠ b) ≤
      ∑ j : Fin (K + 1), Real.exp (-2 * (schedule.shots j : ℝ) *
        (orientedMargin b (p.prob true) + if (j : ℕ) < K then marginThreshold j else 0) ^ 2) := by
  let extra (j : Fin (K + 1)) := if (j : ℕ) < K then marginThreshold j else 0
  let E (j : Fin (K + 1)) (s : Fin (schedule.shots K) → Bool) :=
    orientedMargin b (empiricalMean schedule j (streamFromRecord s)) ≤ -extra j
  have hcontain (s : Fin (schedule.shots K) → Bool)
      (hr : selectExpert schedule K (streamFromRecord s) ≠ b) : ∃ j, E j s := by
    let bits := streamFromRecord s
    let j := stopStage schedule bits 0 K
    have hj : j ≤ K := by simpa [j, bits] using (stopStage_bounds schedule bits 0 K).2
    let k : Fin (K + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hm := orientedMean_nonpos_of_wrong schedule K bits b hr
    refine ⟨k, ?_⟩
    by_cases hlt : j < K
    · have hc := crosses_of_stopStage_lt schedule bits 0 K (by simpa [j] using hlt)
      have h := (crosses_eq_true_iff schedule j bits).mp hc
      rw [← abs_orientedMargin b, abs_of_nonpos hm] at h
      simp only [E, extra, k, hlt, ite_true]
      linarith
    · simpa [E, extra, k, hlt, j, bits] using hm
  calc
    _ ≤ p.probEvent (fun s => ∃ j, E j s) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontain s (Finset.mem_filter.mp hs).2⟩
      · intro s _ _
        exact Finset.prod_nonneg fun i _ => p.nonneg (s i)
    _ ≤ ∑ j, p.probEvent (E j) := FinDist.union_bound p E
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have hj := schedule.increasing (Nat.le_of_lt_succ j.isLt)
      let u := orientedMargin b (p.prob true) + extra j
      have hnonneg : 0 ≤ extra j := by
        dsimp [extra]
        split
        · unfold marginThreshold
          positivity
        · exact le_rfl
      have ht := oriented_stage_tail schedule j _ hj p b u (add_pos_of_pos_of_nonneg hmean hnonneg)
      have he : orientedMargin b (p.prob true) - u = -extra j := by dsimp [u]; ring
      rw [he] at ht
      exact ht

/-- Above twice the current threshold, advancing to another stage has the one-sided
concentration bound at half of the positive oriented population margin. -/
public theorem advanceStage_le_tail (schedule : ScheduledShots) (K j : ℕ) (hj : j ≤ K) (p : FinDist Bool) (b : Bool)
    (hmean : 2 * marginThreshold j < orientedMargin b (p.prob true)) :
    p.probEvent (fun s : Fin (schedule.shots K) → Bool =>
      j < stopStage schedule (streamFromRecord s) 0 K) ≤
      Real.exp (-2 * (schedule.shots j : ℝ) * (orientedMargin b (p.prob true) / 2) ^ 2) := by
  have hpos : 0 < marginThreshold j := by unfold marginThreshold; positivity
  have ht := oriented_stage_tail schedule j _ (schedule.increasing hj) p b
    (orientedMargin b (p.prob true) / 2) (by linarith)
  refine le_trans ?_ ht
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    let bits := streamFromRecord s
    have hlate := (Finset.mem_filter.mp hs).2
    have hc := notCross_before_stopStage schedule bits 0 K j (Nat.zero_le _) hlate
    have ha : |orientedMargin b (empiricalMean schedule j bits)| < marginThreshold j := by
      rw [abs_orientedMargin]
      apply lt_of_not_ge
      intro he
      rw [(crosses_eq_true_iff schedule j bits).mpr he] at hc
      contradiction
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change orientedMargin b (empiricalMean schedule j bits) ≤ _
    linarith [(le_abs_self (orientedMargin b (empiricalMean schedule j bits))).trans ha.le]
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

/-- Conditional on the input's Bernoulli mean, a bound for the probability of
reaching stage `j`. The initial stage is always reached. -/
@[expose] public noncomputable def reachProbabilityBound (schedule : ScheduledShots) (margin : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => if 2 * marginThreshold j < margin then
      Real.exp (-2 * (schedule.shots j : ℝ) * (margin / 2) ^ 2) else 1

/-- Charging the entire cumulative cost at every reached stage upper bounds the
actual cost of the run. -/
public theorem usedShots_le_stage_charges (schedule : ScheduledShots) (K : ℕ) (bits : ℕ → Bool) :
    (usedShots schedule K bits : ℝ) ≤
      ∑ j ∈ Finset.range (K + 1),
        if j ≤ stopStage schedule bits 0 K then (schedule.shots j : ℝ) else 0 := by
  let j := stopStage schedule bits 0 K
  have hj : j ∈ Finset.range (K + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [j] using (stopStage_bounds schedule bits 0 K).2))
  have hsum := Finset.single_le_sum
    (s := Finset.range (K + 1))
    (f := fun k => if k ≤ j then (schedule.shots k : ℝ) else 0)
    (fun k _ => by split <;> positivity) hj
  simpa [j, usedShots] using hsum

/-- The mass of streams reaching a stage, using the same run that makes the final decision. -/
@[expose] public noncomputable def reachMass {W : Type*} [Fintype W] (schedule : ScheduledShots) (K j : ℕ)
    (mass : W → ℝ) (stream : W → ℕ → Bool) : ℝ :=
  ∑ w, if j ≤ stopStage schedule (stream w) 0 K then mass w else 0

/-- Under every finite nonnegative stream law, expected cost is bounded by the
stage schedule weighted by its actual reach probabilities. -/
public theorem expected_shots_le_stage_charges {W : Type*} [Fintype W] (schedule : ScheduledShots) (K : ℕ)
    (mass : W → ℝ) (stream : W → ℕ → Bool) (hmass : ∀ w, 0 ≤ mass w) :
    (∑ w, mass w * (usedShots schedule K (stream w) : ℝ)) ≤
      ∑ j ∈ Finset.range (K + 1), (schedule.shots j : ℝ) * reachMass schedule K j mass stream := by
  calc
    _ ≤ ∑ w, mass w * (∑ j ∈ Finset.range (K + 1),
          if j ≤ stopStage schedule (stream w) 0 K then (schedule.shots j : ℝ) else 0) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (usedShots_le_stage_charges schedule K (stream w)) (hmass w)
    _ = _ := by
      simp only [Finset.mul_sum, reachMass]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : j ≤ stopStage schedule (stream w) 0 K <;> simp [h, mul_comm]

/-- The actual expected number of shots is bounded by the scheduled costs of the
conditionally reachable stages, for either correct-expert orientation. -/
public theorem expectedRecordShots_le_conditionalSum (schedule : ScheduledShots) (K : ℕ) (p : FinDist Bool) (b : Bool) :
    (∑ s : Fin (schedule.shots K) → Bool, p.probOf s * (usedShots schedule K (streamFromRecord s) : ℝ)) ≤
      ∑ j ∈ Finset.range (K + 1),
        (schedule.shots j : ℝ) * reachProbabilityBound schedule (orientedMargin b (p.prob true)) j := by
  classical
  let g := orientedMargin b (p.prob true)
  have hm (s : Fin (schedule.shots K) → Bool) : 0 ≤ p.probOf s :=
    Finset.prod_nonneg fun i _ => p.nonneg (s i)
  have h₁ := expected_shots_le_stage_charges schedule K p.probOf (streamFromRecord (n := schedule.shots K)) hm
  apply h₁.trans
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hform : reachMass schedule K j p.probOf (streamFromRecord (n := schedule.shots K)) =
      p.probEvent (fun s : Fin (schedule.shots K) → Bool =>
        j ≤ stopStage schedule (streamFromRecord s) 0 K) := by
    simp only [reachMass, FinDist.probEvent, Finset.sum_filter]
  have htriv :
      p.probEvent (fun s : Fin (schedule.shots K) → Bool =>
        j ≤ stopStage schedule (streamFromRecord s) 0 K) ≤ 1 := by
    unfold FinDist.probEvent
    calc
      _ ≤ ∑ s : Fin (schedule.shots K) → Bool, p.probOf s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hm s)
      _ = 1 := p.sum_probOf _
  rw [hform]
  cases j with
  | zero => exact htriv
  | succ j =>
    have hj' : j ≤ K := by
      have h := Finset.mem_range.mp hj
      omega
    simp only [reachProbabilityBound]
    by_cases h : 2 * marginThreshold j < g
    · rw [ite_eq_left h]
      change p.probEvent (fun s : Fin (schedule.shots K) → Bool =>
        j + 1 ≤ stopStage schedule (streamFromRecord s) 0 K) ≤ _
      simp_rw [Nat.succ_le_iff]
      exact advanceStage_le_tail schedule K j hj' p b h
    · simpa [g, h] using htriv

end QuantumMachineLearning.FiniteShotQuantumExpertRouting.ScheduledShots
