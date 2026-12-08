module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.StageConcentration
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RateIngredients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage probabilities on the same independent record

The algorithm acts on one master record up to the terminal budget. Each fixed-stage
probability is transferred to that master law by an exact product marginal.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Restrict one actual measurement record to its first `m` bits. -/
@[expose] public def recordPrefix {m n : ℕ} (h : m ≤ n) (s : Fin n → Bool) (i : Fin m) : Bool :=
  s (Fin.castLE h i)

/-- Events on an independent record prefix have exactly their shorter-record probabilities. -/
public theorem probEvent_recordPrefix (p : FinDist Bool) {m n : ℕ} (h : m ≤ n)
    (E : (Fin m → Bool) → Prop) :
    p.probEvent (fun s : Fin n → Bool => E (recordPrefix h s)) = p.probEvent E := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [FinDist.probEvent, Finset.sum_filter]
  rw [← (Fin.appendEquiv (α := Bool) m d).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  have hm (r : Fin d → Bool) : p.probOf (Fin.append l r) = p.probOf l * p.probOf r := by
    unfold FinDist.probOf
    rw [Fin.prod_univ_add]
    simp
  have hp (r : Fin d → Bool) :
      recordPrefix h (Fin.append l r) = l := by
    funext i
    exact Fin.append_left l r i
  change (∑ r : Fin d → Bool,
    if E (recordPrefix h (Fin.append l r)) then p.probOf (Fin.append l r) else 0) =
    if E l then p.probOf l else 0
  simp_rw [hp, hm]
  by_cases he : E l
  · simp only [he, ite_true]
    rw [← Finset.mul_sum, p.sum_probOf, mul_one]
  · simp [he]

/-- The empirical mean on a longer record agrees with the mean on its stage prefix. -/
public theorem empiricalMean_prefix (K j n : ℕ) (hn : stageShots K j ≤ n)
    (s : Fin n → Bool) :
    empiricalMean K j (streamFromRecord s) =
      empiricalMean K j (streamFromRecord (recordPrefix hn s)) := by
  unfold empiricalMean prefixSuccesses
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hfull : i < n := h.trans_le hn
  simp [streamFromRecord, recordPrefix, h, hfull]

/-- An actual positive-expert rejection puts the stopped empirical mean below one half. -/
private theorem mean_le_half_of_reject (K : ℕ) (s : ℕ → Bool)
    (h : selectExpert K s = false) :
    empiricalMean K (stopStage K s 0 K) s ≤ 1 / 2 := by
  simp only [selectExpert, decide_eq_false_iff_not] at h
  let j := stopStage K s 0 K
  have hc : 2 * prefixSuccesses s (stageShots K j) ≤ stageShots K j := by
    dsimp [j]
    omega
  have hc' : (2 : ℝ) * (prefixSuccesses s (stageShots K j) : ℝ) ≤ (stageShots K j : ℝ) := by
    exact_mod_cast hc
  unfold empiricalMean
  change (prefixSuccesses s (stageShots K j) : ℝ) / (stageShots K j : ℝ) ≤ 1 / 2
  apply (div_le_iff₀ (Nat.cast_pos.mpr (stageShots_pos K j))).mpr
  linarith

private theorem recordMean_lower_tail {n : ℕ} (hn : 0 < n) (p : FinDist Bool) (u : ℝ)
    (hu : 0 < u) :
    p.probEvent (fun s : Fin n → Bool => FinDist.avg shotValue s ≤ p.prob true - u) ≤
      Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  let f (b : Bool) : ℝ := -shotValue b
  have hf (b : Bool) : f b ∈ Set.Icc (-1) 0 := by cases b <;> norm_num [f, shotValue]
  have hm : p.expect f = -p.prob true := by simp [FinDist.expect, f, shotValue]
  have he (s : Fin n → Bool) : FinDist.avg f s = -FinDist.avg shotValue s := by
    simp [FinDist.avg, f, Finset.sum_neg_distrib, neg_div]
  have ht := FiniteLikelihoodConcentration.average_upper p f n (-1) 0 u hn (by norm_num) hu hf
  rw [hm] at ht
  simp_rw [he] at ht
  have hneg (s : Fin n → Bool) :
      -p.prob true + u ≤ -FinDist.avg shotValue s ↔
        FinDist.avg shotValue s ≤ p.prob true - u := by
    constructor <;> intro h <;> linarith
  simp_rw [hneg] at ht
  simpa using ht

/-- A lower tail for the prefix mean compared to its true Bernoulli mean. -/
public theorem empiricalMean_lower_tail (K j : ℕ) (p : FinDist Bool) (u : ℝ)
    (hu : 0 < u) :
    p.probEvent (fun s : Fin (stageShots K j) → Bool =>
      empiricalMean K j (streamFromRecord s) ≤ p.prob true - u) ≤
      Real.exp (-2 * (stageShots K j : ℝ) * u ^ 2) := by
  simp_rw [empiricalMean_record]
  exact recordMean_lower_tail (stageShots_pos K j) p u hu

/-- An actual positive-expert choice puts the stopped empirical mean at or above one half. -/
private theorem half_le_mean_of_accept (K : ℕ) (s : ℕ → Bool) (h : selectExpert K s = true) :
    1 / 2 ≤ empiricalMean K (stopStage K s 0 K) s := by
  simp only [selectExpert, decide_eq_true_eq] at h
  let j := stopStage K s 0 K
  have hc : (stageShots K j : ℝ) ≤ 2 * (prefixSuccesses s (stageShots K j) : ℝ) := by
    exact_mod_cast h
  unfold empiricalMean
  change 1 / 2 ≤ (prefixSuccesses s (stageShots K j) : ℝ) / (stageShots K j : ℝ)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (stageShots_pos K j))).mpr
  linarith

/-- Distance from one half, signed in the direction of the nominated correct expert. -/
@[expose] public noncomputable def orientedMargin (positive : Bool) (mean : ℝ) : ℝ :=
  if positive then mean - 1 / 2 else 1 / 2 - mean

/-- Hoeffding's lower tail for an arbitrary fixed positive record length in either orientation. -/
public theorem oriented_record_tail {n : ℕ} (hn : 0 < n)
    (p : FinDist Bool) (b : Bool) (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → Bool =>
      orientedMargin b (FinDist.avg shotValue s) ≤
        orientedMargin b (p.prob true) - u) ≤ Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  cases b with
  | false =>
    have hm : p.expect shotValue = p.prob true := by simp [FinDist.expect, shotValue]
    have ht := FiniteLikelihoodConcentration.average_upper p shotValue n
      0 1 u hn (by norm_num) hu
      (fun b => by cases b <;> norm_num [shotValue])
    rw [hm] at ht
    have he (s : Fin n → Bool) :
        p.prob true + u ≤ FinDist.avg shotValue s ↔
          orientedMargin false (FinDist.avg shotValue s) ≤
            orientedMargin false (p.prob true) - u := by
      simp only [orientedMargin, Bool.false_eq_true, ite_false]
      constructor <;> intro h <;> linarith
    simp_rw [he] at ht
    simpa using ht
  | true =>
    have ht := recordMean_lower_tail hn p u hu
    have he (s : Fin n → Bool) :
        FinDist.avg shotValue s ≤ p.prob true - u ↔
          orientedMargin true (FinDist.avg shotValue s) ≤
            orientedMargin true (p.prob true) - u := by
      simp only [orientedMargin, ite_true]
      constructor <;> intro h <;> linarith
    simp_rw [he] at ht
    exact ht

/-- A lower tail in either orientation, lifted to the law of the same longer record. -/
public theorem oriented_stage_tail (K j n : ℕ) (hn : stageShots K j ≤ n)
    (p : FinDist Bool) (b : Bool) (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → Bool =>
      orientedMargin b (empiricalMean K j (streamFromRecord s)) ≤
        orientedMargin b (p.prob true) - u) ≤ Real.exp (-2 * (stageShots K j : ℝ) * u ^ 2) := by
  simp_rw [empiricalMean_prefix K j n hn]
  rw [probEvent_recordPrefix p hn (fun s =>
    orientedMargin b (empiricalMean K j (streamFromRecord s)) ≤ orientedMargin b (p.prob true) - u)]
  simp_rw [empiricalMean_record]
  exact oriented_record_tail (stageShots_pos K j) p b u hu

/-- When the final choice is wrong, the stopped mean is on the wrong side of one half. -/
private theorem orientedMean_nonpos_of_wrong (K : ℕ) (s : ℕ → Bool) (b : Bool)
    (h : selectExpert K s ≠ b) :
    orientedMargin b (empiricalMean K (stopStage K s 0 K) s) ≤ 0 := by
  cases b with
  | false =>
    have hs : selectExpert K s = true := Bool.eq_true_of_ne_false h
    simpa [orientedMargin] using half_le_mean_of_accept K s hs
  | true =>
    have hs : selectExpert K s = false := Bool.eq_false_of_ne_true h
    simpa [orientedMargin] using mean_le_half_of_reject K s hs

/-- The absolute distance from one half does not depend on the orientation. -/
private theorem abs_orientedMargin (b : Bool) (x : ℝ) : |orientedMargin b x| = |x - 1 / 2| := by
  cases b
  · simp only [orientedMargin, Bool.false_eq_true, ite_false, abs_sub_comm]
  · simp [orientedMargin]

/-- In either orientation, the realized rule's error is controlled by the early crossing tails
and terminal mean tail on one master record. -/
public theorem rejectCorrect_le_stageSum (K : ℕ) (p : FinDist Bool) (b : Bool)
    (hmean : 0 < orientedMargin b (p.prob true)) :
    p.probEvent (fun s : Fin (stageShots K K) → Bool =>
      selectExpert K (streamFromRecord s) ≠ b) ≤
      ∑ j : Fin (K + 1), Real.exp (-2 * (stageShots K j : ℝ) *
        (orientedMargin b (p.prob true) + if (j : ℕ) < K then marginThreshold j else 0) ^ 2) := by
  let extra (j : Fin (K + 1)) := if (j : ℕ) < K then marginThreshold j else 0
  let E (j : Fin (K + 1)) (s : Fin (stageShots K K) → Bool) :=
    orientedMargin b (empiricalMean K j (streamFromRecord s)) ≤ -extra j
  have hcontain (s : Fin (stageShots K K) → Bool)
      (hr : selectExpert K (streamFromRecord s) ≠ b) : ∃ j, E j s := by
    let bits := streamFromRecord s
    let j := stopStage K bits 0 K
    have hj : j ≤ K := by simpa [j, bits] using (stopStage_bounds K bits 0 K).2
    let k : Fin (K + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hm := orientedMean_nonpos_of_wrong K bits b hr
    refine ⟨k, ?_⟩
    by_cases hlt : j < K
    · have hc := crosses_of_stopStage_lt K bits 0 K (by simpa [j] using hlt)
      have h := (crosses_eq_true_iff K j bits).mp hc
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
      have hj := stageShots_mono K (Nat.le_of_lt_succ j.isLt)
      let u := orientedMargin b (p.prob true) + extra j
      have hnonneg : 0 ≤ extra j := by
        dsimp [extra]
        split
        · unfold marginThreshold
          positivity
        · exact le_rfl
      have ht := oriented_stage_tail K j _ hj p b u (add_pos_of_pos_of_nonneg hmean hnonneg)
      have he : orientedMargin b (p.prob true) - u = -extra j := by dsimp [u]; ring
      rw [he] at ht
      exact ht

/-- The positive-margin specialization of the realized stopping error bound. -/
public theorem rejectPositive_le_stageSum (K : ℕ) (p : FinDist Bool)
    (hmean : (1 : ℝ) / 2 < p.prob true) :
    p.probEvent (fun s : Fin (stageShots K K) → Bool =>
      selectExpert K (streamFromRecord s) = false) ≤
      ∑ j : Fin (K + 1), Real.exp (-2 * (stageShots K j : ℝ) *
        (p.prob true - 1 / 2 + if (j : ℕ) < K then marginThreshold j else 0) ^ 2) := by
  simpa only [orientedMargin, ite_true, Bool.not_eq_true] using
    rejectCorrect_le_stageSum K p true (sub_pos.mpr hmean)

/-- Above twice the current threshold, advancing to another stage has the one-sided
concentration bound at half of the positive oriented population margin. -/
public theorem advanceStage_le_tail (K j : ℕ) (hj : j ≤ K) (p : FinDist Bool) (b : Bool)
    (hmean : 2 * marginThreshold j < orientedMargin b (p.prob true)) :
    p.probEvent (fun s : Fin (stageShots K K) → Bool =>
      j < stopStage K (streamFromRecord s) 0 K) ≤
      Real.exp (-2 * (stageShots K j : ℝ) * (orientedMargin b (p.prob true) / 2) ^ 2) := by
  have hpos : 0 < marginThreshold j := by unfold marginThreshold; positivity
  have ht := oriented_stage_tail K j _ (stageShots_mono K hj) p b
    (orientedMargin b (p.prob true) / 2) (by linarith)
  refine le_trans ?_ ht
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    let bits := streamFromRecord s
    have hlate := (Finset.mem_filter.mp hs).2
    have hc := notCross_before_stopStage K bits 0 K j (Nat.zero_le _) hlate
    have ha : |orientedMargin b (empiricalMean K j bits)| < marginThreshold j := by
      rw [abs_orientedMargin]
      apply lt_of_not_ge
      intro he
      rw [(crosses_eq_true_iff K j bits).mpr he] at hc
      contradiction
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change orientedMargin b (empiricalMean K j bits) ≤ _
    linarith [(le_abs_self (orientedMargin b (empiricalMean K j bits))).trans ha.le]
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

/-- Conditional on the input's Bernoulli mean, a bound for the probability of
reaching stage `j`. The initial stage is always reached. -/
@[expose] public noncomputable def reachProbabilityBound (K : ℕ) (margin : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => if 2 * marginThreshold j < margin then
      Real.exp (-2 * (stageShots K j : ℝ) * (margin / 2) ^ 2) else 1

/-- The actual expected number of shots is bounded by the scheduled costs of the
conditionally reachable stages, for either correct-expert orientation. -/
public theorem expectedRecordShots_le_conditionalSum (K : ℕ) (p : FinDist Bool) (b : Bool) :
    (∑ s : Fin (stageShots K K) → Bool, p.probOf s * (usedShots K (streamFromRecord s) : ℝ)) ≤
      ∑ j ∈ Finset.range (K + 1),
        (stageShots K j : ℝ) * reachProbabilityBound K (orientedMargin b (p.prob true)) j := by
  classical
  let g := orientedMargin b (p.prob true)
  have hm (s : Fin (stageShots K K) → Bool) : 0 ≤ p.probOf s :=
    Finset.prod_nonneg fun i _ => p.nonneg (s i)
  have h₁ := expected_shots_le_stage_charges K p.probOf (streamFromRecord (n := stageShots K K)) hm
  apply h₁.trans
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hform : reachMass K j p.probOf (streamFromRecord (n := stageShots K K)) =
      p.probEvent (fun s : Fin (stageShots K K) → Bool =>
        j ≤ stopStage K (streamFromRecord s) 0 K) := by
    simp only [reachMass, FinDist.probEvent, Finset.sum_filter]
  have htriv :
      p.probEvent (fun s : Fin (stageShots K K) → Bool =>
        j ≤ stopStage K (streamFromRecord s) 0 K) ≤ 1 := by
    unfold FinDist.probEvent
    calc
      _ ≤ ∑ s : Fin (stageShots K K) → Bool, p.probOf s :=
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
      change p.probEvent (fun s : Fin (stageShots K K) → Bool =>
        j + 1 ≤ stopStage K (streamFromRecord s) 0 K) ≤ _
      simp_rw [Nat.succ_le_iff]
      exact advanceStage_le_tail K j hj' p b h
    · simpa [g, h] using htriv

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
