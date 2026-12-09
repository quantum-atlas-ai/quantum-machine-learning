module

public import QuantumMachineLearning.Papers.InformationBounds21.MagnitudeEstimation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Confidence amplification by comparing candidate predictions

A learner can compare candidate predictions to one another before it
knows the true process. Choosing a candidate with a strict majority of
neighbors and using independent repetitions reduces failure exponentially.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (weightedSum)
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore empiricalScore_tail)

noncomputable section
@[expose] public section

variable {K : Type} {r : ℕ}

/-- The output positions within the given distance of a candidate at position i. -/
def processCandidateNeighbors (distance : K → K → ℝ) (radius : ℝ)
    (outputs : Fin r → K) (i : Fin r) : Finset (Fin r) :=
  open scoped Classical in
  Finset.univ.filter (fun j => distance (outputs i) (outputs j) ≤ radius)

/-- Select an output with a strict majority of neighbors, or use the first output. -/
def processMajorityCandidate (distance : K → K → ℝ) (radius : ℝ)
    (hr : 0 < r) (outputs : Fin r → K) : K :=
  open scoped Classical in
  if h : ∃ i, r < 2 * (processCandidateNeighbors distance radius outputs i).card then
    outputs h.choose
  else outputs ⟨0, hr⟩

/-- When most runs are accurate, the chosen candidate has at most three
times the accuracy tolerance. The selection rule uses only pair distances. -/
theorem processMajorityCandidate_accuracy (distance : K → K → ℝ) (loss : K → ℝ)
    (hpair : ∀ i j, distance i j ≤ loss i + loss j)
    (hloss : ∀ i j, loss i ≤ distance i j + loss j)
    (ε : ℝ) (hr : 0 < r) (outputs : Fin r → K)
    (hgood : open scoped Classical in
      r < 2 * (Finset.univ.filter (fun i => loss (outputs i) ≤ ε)).card) :
    loss (processMajorityCandidate distance (2 * ε) hr outputs) ≤ 3 * ε := by
  classical
  let good := Finset.univ.filter (fun i : Fin r => loss (outputs i) ≤ ε)
  have hcount : r < 2 * good.card := hgood
  have hgoodPos : 0 < good.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hgoodPos
  have hnear : good ⊆ processCandidateNeighbors distance (2 * ε) outputs i := by
    intro j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (hpair _ _).trans ?_⟩
    linarith
  have he : ∃ i, r < 2 * (processCandidateNeighbors distance (2 * ε) outputs i).card :=
    ⟨i, hcount.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card hnear))⟩
  rw [processMajorityCandidate, dite_eq_left he]
  let near := processCandidateNeighbors distance (2 * ε) outputs he.choose
  have hnearCount : r < 2 * near.card := he.choose_spec
  have hcommon : ¬ Disjoint near good := by
    intro hdisjoint
    have hc : (near ∪ good).card ≤ r := by simpa using (near ∪ good).card_le_univ
    rw [Finset.card_union_of_disjoint hdisjoint] at hc
    omega
  obtain ⟨j, hnj, hgj⟩ := Finset.not_disjoint_iff.mp hcommon
  have hnearj : distance (outputs he.choose) (outputs j) ≤ 2 * ε :=
    (Finset.mem_filter.mp hnj).2
  have hgoodj : loss (outputs j) ≤ ε := (Finset.mem_filter.mp hgj).2
  exact (hloss _ _).trans (by linarith)

variable [Fintype K] [DecidableEq K]

/-- If a single run has failure probability at most one quarter, the
candidate selected from r independent runs has exponentially small
failure probability at three times the error tolerance. -/
theorem processMajorityCandidate_tail (distance : K → K → ℝ) (loss : K → ℝ)
    (hpair : ∀ i j, distance i j ≤ loss i + loss j)
    (hloss : ∀ i j, loss i ≤ distance i j + loss j)
    (law : FinDist K) (ε : ℝ) (hr : 0 < r)
    (hbad : open scoped Classical in
      (∑ j ∈ Finset.univ.filter (fun j => ε < loss j), law.prob j) ≤ 1 / 4) :
    open scoped Classical in
    law.probEvent (fun outputs : Fin r → K =>
      3 * ε < loss (processMajorityCandidate distance (2 * ε) hr outputs)) ≤
      2 * Real.exp (-(r : ℝ) / 32) := by
  classical
  let bad j := ε < loss j
  let indicator j : ℝ := if bad j then 1 else 0
  have hmean : law.expect indicator ≤ 1 / 4 := by
    unfold FinDist.expect
    simpa only [indicator, Finset.sum_filter, mul_ite, mul_one, mul_zero] using hbad
  have hbound (j : K) : indicator j ∈ Set.Icc (-1 : ℝ) 1 := by
    unfold indicator
    split_ifs <;> norm_num
  have hevent (outputs : Fin r → K)
      (h : 3 * ε < loss (processMajorityCandidate distance (2 * ε) hr outputs)) :
      (1 / 4 : ℝ) ≤ |empiricalScore indicator outputs - law.expect indicator| := by
    let good := Finset.univ.filter (fun i : Fin r => loss (outputs i) ≤ ε)
    let badSet := Finset.univ.filter (fun i : Fin r => bad (outputs i))
    have hg : ¬ r < 2 * good.card :=
      fun hg => (not_le.mpr h) (processMajorityCandidate_accuracy distance loss hpair hloss ε hr outputs hg)
    have hcount : badSet.card + good.card = r := by
      simpa only [badSet, good, bad, not_lt, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin r => bad (outputs i)))
    have hbig : r ≤ 2 * badSet.card := by omega
    have hbigR : (r : ℝ) ≤ 2 * (badSet.card : ℝ) := by exact_mod_cast hbig
    have hsum : (∑ i : Fin r, indicator (outputs i)) = (badSet.card : ℝ) := by
      simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, badSet]
    have hscore : (1 / 2 : ℝ) ≤ empiricalScore indicator outputs := by
      unfold empiricalScore weightedSum
      rw [← Finset.mul_sum, hsum, mul_comm, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by exact_mod_cast hr)).mpr (by linarith)
    exact (by linarith : (1 / 4 : ℝ) ≤ empiricalScore indicator outputs - law.expect indicator).trans
      (le_abs_self _)
  have htail := empiricalScore_tail law indicator hr hbound (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [show -(r : ℝ) * (1 / 4 : ℝ) ^ 2 / 2 = -(r : ℝ) / 32 from by ring] at htail
  refine le_trans ?_ htail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hevent x (Finset.mem_filter.mp hx).2⟩
  · intro x _ _
    exact Finset.prod_nonneg fun i _ => law.nonneg (x i)

/-- Independent repetitions suffice with a logarithmic dependence on failure tolerance. -/
def processSelectionRepetitions (δ : ℝ) : ℕ := ⌈32 * Real.log (2 / δ)⌉₊ + 1

/-- The majority-neighbor tail at the chosen repetition count is within the requested tolerance. -/
theorem processSelectionRepetitions_tail {δ : ℝ} (hδ : 0 < δ) :
    2 * Real.exp (-(processSelectionRepetitions δ : ℝ) / 32) ≤ δ := by
  have hR : 32 * Real.log (2 / δ) ≤ (processSelectionRepetitions δ : ℝ) := by
    unfold processSelectionRepetitions
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have h := Real.exp_le_exp.mpr (show -(processSelectionRepetitions δ : ℝ) / 32 ≤
      -Real.log (2 / δ) by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by field_simp)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
