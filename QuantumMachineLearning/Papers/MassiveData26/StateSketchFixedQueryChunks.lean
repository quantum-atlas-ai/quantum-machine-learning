module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledBasisGates

/-!

# Extracting the fixed segments from an actual chronological word

An instruction either applies a fixed channel or reads a numbered raw query.
The extracted segments compose the intervening channels in execution order.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)

noncomputable section
@[expose] public section

/-- The initial segment and the fixed segment immediately following each
query, in chronological order. -/
def stateSketchFixedQueryChunks {D Q : ℕ} :
    List (QuantumChannel D D ⊕ Fin Q) →
      QuantumChannel D D × List (Fin Q × QuantumChannel D D)
  | [] => (QuantumChannel.id D, [])
  | .inl gate :: rest =>
      let next := stateSketchFixedQueryChunks rest
      (next.1.comp gate, next.2)
  | .inr query :: rest =>
      let next := stateSketchFixedQueryChunks rest
      (QuantumChannel.id D, (query, next.1) :: next.2)

private theorem stateSketchFixedQueryChunks_labels {D Q : ℕ}
    (word : List (QuantumChannel D D ⊕ Fin Q)) :
    (stateSketchFixedQueryChunks word).2.map Prod.fst =
      word.filterMap (fun i => i.elim (fun _ => none) some) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
      cases i <;> simp only [stateSketchFixedQueryChunks, List.map_cons, List.filterMap_cons,
        Sum.elim_inl, Sum.elim_inr, ih]

private theorem stateSketchFixedQueryChunks_run_map {D Q : ℕ}
    (raw : Fin Q → QuantumChannel D D) (word : List (QuantumChannel D D ⊕ Fin Q)) :
    (run (word.map fun i => i.elim id raw)).map =
      ((run ((stateSketchFixedQueryChunks word).2.map fun p => p.2.comp (raw p.1))).comp
        (stateSketchFixedQueryChunks word).1).map := by
  induction word with
  | nil => simp [stateSketchFixedQueryChunks, run, QuantumChannel.comp, QuantumChannel.id]
  | cons i rest ih =>
      cases i <;> simp only [stateSketchFixedQueryChunks, List.map_cons, run,
        Sum.elim_inl, Sum.elim_inr, id_eq, QuantumChannel.comp, QuantumChannel.id, ih,
        LinearMap.comp_id, LinearMap.comp_assoc]

/-- Consecutive numbered queries give exactly one following segment per query. -/
theorem stateSketchFixedQueryChunks_length {D Q : ℕ}
    (word : List (QuantumChannel D D ⊕ Fin Q))
    (h : word.filterMap (fun i => i.elim (fun _ => none) some) = List.ofFn id) :
    (stateSketchFixedQueryChunks word).2.length = Q := by
  have hl := congrArg List.length ((stateSketchFixedQueryChunks_labels word).trans h)
  simpa only [List.length_map, List.length_ofFn] using hl

/-- The fixed channel at zero is the initial segment. Each subsequent
channel is the segment immediately after the previous query. -/
def stateSketchFixedQuerySegments {D Q : ℕ}
    (word : List (QuantumChannel D D ⊕ Fin Q))
    (h : word.filterMap (fun i => i.elim (fun _ => none) some) = List.ofFn id) :
    Fin (Q + 1) → QuantumChannel D D :=
  Fin.cases (stateSketchFixedQueryChunks word).1 fun q =>
    let pairs := (stateSketchFixedQueryChunks word).2
    (pairs.get (q.cast (stateSketchFixedQueryChunks_length word h).symm)).2

/-- Grouping the actual fixed channels gives the same executed map for
every choice of raw query channels. This includes the zero-query word. -/
theorem stateSketchFixedInstructionWord_eq {D Q : ℕ}
    (raw : Fin Q → QuantumChannel D D) (word : List (QuantumChannel D D ⊕ Fin Q))
    (hqueries : word.filterMap (fun i => i.elim (fun _ => none) some) = List.ofFn id) :
    (run (word.map fun i => i.elim id raw)).map =
      (stateSketchFixedQueryWord (stateSketchFixedQuerySegments word hqueries) raw).map := by
  let pairs := (stateSketchFixedQueryChunks word).2
  have hlen : pairs.length = Q := stateSketchFixedQueryChunks_length word hqueries
  let pair (q : Fin Q) := pairs.get (q.cast hlen.symm)
  have hlist : List.ofFn pair = pairs := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hlen.symm
    · intro i _ _
      rw [List.getElem_ofFn]
      rfl
  have hlabel (q : Fin Q) : (pair q).1 = q := by
    have hl : (List.ofFn pair).map Prod.fst = List.ofFn (id : Fin Q → Fin Q) := by
      rw [hlist]
      exact (stateSketchFixedQueryChunks_labels word).trans hqueries
    rw [List.map_ofFn] at hl
    exact congrFun (List.ofFn_injective hl) q
  rw [stateSketchFixedQueryWord_eq_run, stateSketchFixedQueryChunks_run_map]
  simp only [stateSketchFixedQuerySegments, Fin.cases_zero, Fin.cases_succ]
  have hsteps : (pairs.map fun p => p.2.comp (raw p.1)) =
      List.ofFn fun q => (pair q).2.comp (raw q) := by
    rw [← hlist, List.map_ofFn]
    apply congrArg List.ofFn
    funext q
    simp only [Function.comp_apply, hlabel]
  rw [hsteps]

end
end
end QuantumMachineLearning.Papers.MassiveData26
