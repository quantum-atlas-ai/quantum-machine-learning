module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledFixedGates

/-!

# Changes of basis at scheduled phase queries

A change of coordinates around a single query is absorbed into the adjacent
fixed channel segments. The original fixed gates remain in chronological
order and the raw query schedule and its sample windows are unchanged.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run run_append)

noncomputable section
@[expose] public section

private theorem channel_eq_of_map {D : ℕ} {A B : QuantumChannel D D}
    (h : A.map = B.map) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem channel_comp_assoc {D : ℕ} (A B C : QuantumChannel D D) :
    (A.comp B).comp C = A.comp (B.comp C) :=
  channel_eq_of_map rfl

/-- The basis gate preceding the indicated query, with identity at the
final fixed slot. -/
def stateSketchBasisBefore {D Q : ℕ} (before : Fin Q → QuantumChannel D D)
    (i : Fin (Q + 1)) : QuantumChannel D D :=
  if h : i.val < Q then before ⟨i.val, h⟩ else QuantumChannel.id D

/-- The new fixed segments do the old operation between the preceding query's
exit from its basis and the next query's entry into its basis. -/
def stateSketchAbsorbQueryBasis {D Q : ℕ} (fixed : Fin (Q + 1) → QuantumChannel D D)
    (before after : Fin Q → QuantumChannel D D) : Fin (Q + 1) → QuantumChannel D D :=
  Fin.cases ((stateSketchBasisBefore before 0).comp (fixed 0)) fun i =>
    (stateSketchBasisBefore before i.succ).comp ((fixed i.succ).comp (after i))

/-- Execute the initial segment and then each query together with its following segment. -/
theorem stateSketchFixedQueryWord_eq_run {D Q : ℕ}
    (fixed : Fin (Q + 1) → QuantumChannel D D) (raw : Fin Q → QuantumChannel D D) :
    stateSketchFixedQueryWord fixed raw =
      (run (List.ofFn fun q => (fixed q.succ).comp (raw q))).comp (fixed 0) := by
  cases Q with
  | zero => exact channel_eq_of_map (by simp [stateSketchFixedQueryWord, run, QuantumChannel.comp, QuantumChannel.id])
  | succ q =>
    have htail :
        (List.ofFn fun j : Fin q => stateSketchFixedQueryStep fixed j.succ (raw j.succ)) =
          (List.ofFn fun j : Fin q => (fixed j.succ.succ).comp (raw j.succ)) := by
      apply congrArg List.ofFn
      funext j
      exact channel_eq_of_map (by
        simp [stateSketchFixedQueryStep, QuantumChannel.comp, QuantumChannel.id])
    simp only [stateSketchFixedQueryWord, ite_eq_right (Nat.succ_ne_zero q), List.ofFn_succ, run, htail]
    exact channel_eq_of_map rfl

/-- Execute the terminal channel after the original final fixed segment. -/
def stateSketchFinishFixedSegments {D Q : ℕ}
    (fixed : Fin (Q + 1) → QuantumChannel D D) (finish : QuantumChannel D D)
    (j : Fin (Q + 1)) : QuantumChannel D D :=
  if j.val = Q then finish.comp (fixed j) else fixed j

private theorem stateSketch_run_concat_map {D : ℕ}
    (word : List (QuantumChannel D D)) (C : QuantumChannel D D) :
    (run (word.concat C)).map = C.map.comp (run word).map := by
  rw [List.concat_eq_append, run_append]
  simp [run, QuantumChannel.comp, QuantumChannel.id]

/-- Appending a terminal operation preserves the phase schedule, also
when the schedule has no phase calls. -/
theorem stateSketchFixedQueryWord_finish {D Q : ℕ}
    (fixed : Fin (Q + 1) → QuantumChannel D D) (finish : QuantumChannel D D)
    (raw : Fin Q → QuantumChannel D D) :
    stateSketchFixedQueryWord (stateSketchFinishFixedSegments fixed finish) raw =
      finish.comp (stateSketchFixedQueryWord fixed raw) := by
  simp only [stateSketchFixedQueryWord_eq_run]
  apply channel_eq_of_map
  cases Q with
  | zero =>
      simp [List.ofFn_zero, run, QuantumChannel.comp, QuantumChannel.id,
        stateSketchFinishFixedSegments]
  | succ q =>
      have hinit (j : Fin q) : j.castSucc.succ.val ≠ q + 1 := by
        have hj := j.isLt
        change j.val + 1 ≠ q + 1
        omega
      have hzero : 0 ≠ q + 1 := by omega
      simp only [List.ofFn_succ', stateSketch_run_concat_map, stateSketchFinishFixedSegments,
        hinit, ite_false, Fin.succ_last, Fin.val_last, ite_true, Fin.val_zero,
        hzero, QuantumChannel.comp, LinearMap.comp_assoc]

private theorem run_stateSketchBasisBefore {D Q : ℕ} (fixed : Fin (Q + 1) → QuantumChannel D D)
    (before after raw : Fin Q → QuantumChannel D D) :
    (run (List.ofFn fun q =>
      ((stateSketchBasisBefore before q.succ).comp ((fixed q.succ).comp (after q))).comp (raw q))).comp
      ((stateSketchBasisBefore before 0).comp (fixed 0)) =
    (run (List.ofFn fun q =>
      (fixed q.succ).comp ((after q).comp ((raw q).comp (before q))))).comp (fixed 0) := by
  induction Q with
  | zero =>
    exact channel_eq_of_map (by simp [stateSketchBasisBefore, run, QuantumChannel.comp, QuantumChannel.id])
  | succ q ih =>
    let Ft (i : Fin (q + 1)) := fixed i.succ
    let Bt (i : Fin q) := before i.succ
    have hpost (j : Fin q) : stateSketchBasisBefore before j.succ.succ = stateSketchBasisBefore Bt j.succ := by
      unfold stateSketchBasisBefore Bt
      have htest : j.succ.succ.val < q + 1 ↔ j.succ.val < q := by simp
      by_cases hj : j.succ.val < q
      · rw [dite_eq_left (htest.mpr hj), dite_eq_left hj]
        rfl
      · rw [dite_eq_right (mt htest.mp hj), dite_eq_right hj]
    have hinit : stateSketchBasisBefore before (Fin.succ (0 : Fin (q + 1))) =
        stateSketchBasisBefore Bt 0 := by
      unfold stateSketchBasisBefore Bt
      by_cases hq : 0 < q
      · rw [dite_eq_left (by simpa using hq), dite_eq_left (by simpa using hq)]
        rfl
      · rw [dite_eq_right (by simpa using hq), dite_eq_right (by simpa using hq)]
    have hfirst : stateSketchBasisBefore before 0 = before 0 := by
      unfold stateSketchBasisBefore
      rw [dite_eq_left (by simp)]
      rfl
    have htail :
        (List.ofFn fun j : Fin q =>
          ((stateSketchBasisBefore before j.succ.succ).comp ((fixed j.succ.succ).comp (after j.succ))).comp
            (raw j.succ)) =
        (List.ofFn fun j : Fin q =>
          ((stateSketchBasisBefore Bt j.succ).comp ((Ft j.succ).comp (after j.succ))).comp (raw j.succ)) := by
      apply congrArg List.ofFn
      funext j
      rw [hpost j]
    simp only [List.ofFn_succ, run, htail, hfirst, hinit]
    let T := run (List.ofFn fun j : Fin q =>
      ((stateSketchBasisBefore Bt j.succ).comp ((Ft j.succ).comp (after j.succ))).comp (raw j.succ))
    let U := run (List.ofFn fun j : Fin q =>
      (Ft j.succ).comp ((after j.succ).comp ((raw j.succ).comp (before j.succ))))
    have hrec : T.comp ((stateSketchBasisBefore Bt 0).comp (Ft 0)) = U.comp (Ft 0) :=
      ih Ft Bt (fun i => after i.succ) (fun i => raw i.succ)
    change (T.comp (((stateSketchBasisBefore Bt 0).comp ((Ft 0).comp (after 0))).comp (raw 0))).comp
        ((before 0).comp (fixed 0)) =
      (U.comp ((Ft 0).comp ((after 0).comp ((raw 0).comp (before 0))))).comp (fixed 0)
    rw [show ((stateSketchBasisBefore Bt 0).comp ((Ft 0).comp (after 0))).comp (raw 0) =
      (((stateSketchBasisBefore Bt 0).comp (Ft 0)).comp (after 0)).comp (raw 0) from channel_eq_of_map rfl]
    rw [← channel_comp_assoc T (((stateSketchBasisBefore Bt 0).comp (Ft 0)).comp (after 0)) (raw 0),
      ← channel_comp_assoc T ((stateSketchBasisBefore Bt 0).comp (Ft 0)) (after 0), hrec]
    exact channel_eq_of_map rfl

/-- Each substituted raw query is preceded by and followed by its basis
gates, without adding sampled queries. The empty schedule keeps its fixed gate. -/
theorem stateSketchFixedQueryWord_absorb_basis {D Q : ℕ}
    (fixed : Fin (Q + 1) → QuantumChannel D D)
    (before after raw : Fin Q → QuantumChannel D D) :
    stateSketchFixedQueryWord (stateSketchAbsorbQueryBasis fixed before after) raw =
      stateSketchFixedQueryWord fixed (fun q => (after q).comp ((raw q).comp (before q))) := by
  simp only [stateSketchFixedQueryWord_eq_run, stateSketchAbsorbQueryBasis,
    Fin.cases_zero, Fin.cases_succ]
  exact run_stateSketchBasisBefore fixed before after raw

end
end
end QuantumMachineLearning.Papers.MassiveData26
