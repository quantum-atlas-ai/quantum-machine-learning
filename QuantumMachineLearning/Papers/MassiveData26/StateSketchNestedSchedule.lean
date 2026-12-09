module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFixedQueryChunks
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedRecordOrder

/-!

# Scheduling the actual nested CPP labels

The source expansion produces the chronological query labels. After
recovering their finite indices, the fixed-query scheduler implements
the same channel word for any supplied raw phase channels.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QsvtCore.QsVtMain (CPPStep cppCounts)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)

noncomputable section
@[expose] public section

/-- Interpret fixed instructions as channels and query labels as finite
indices. The out-of-range case cannot occur in the actual expanded word. -/
def SampledSineNestedCPPInstruction.schedule {J : Type} {D Q : ℕ}
    (fixed : SampledSineNestedCPPInstruction J → QuantumChannel D D)
    (i : SampledSineNestedCPPInstruction J) : QuantumChannel D D ⊕ Fin Q :=
  match i.recordIndex with
  | none => .inl (fixed i)
  | some q => if h : q < Q then .inr ⟨q, h⟩ else .inl (fixed i)

/-- The schedule extracted from the nested word in actual execution order. -/
def sampledSineNestedSchedule {J : Type} {D : ℕ}
    (fixed : SampledSineNestedCPPInstruction J → QuantumChannel D D)
    (inner outer : List (CPPStep J)) :
    List (QuantumChannel D D ⊕ Fin (sampledSineNestedRecordWidth inner * (cppCounts outer).1)) :=
  (sampledSineNestedCPPInstructions inner outer).reverse.map
    (SampledSineNestedCPPInstruction.schedule fixed)

/-- Every label of the actual source expansion is in range and occurs at
its own chronological index. -/
theorem sampledSineNestedSchedule_queries {J : Type} {D : ℕ}
    (fixed : SampledSineNestedCPPInstruction J → QuantumChannel D D)
    (inner outer : List (CPPStep J)) :
    (sampledSineNestedSchedule fixed inner outer).filterMap
      (fun i => i.elim (fun _ => none) some) = List.ofFn id := by
  let instructions := (sampledSineNestedCPPInstructions inner outer).reverse
  let Q := sampledSineNestedRecordWidth inner * (cppCounts outer).1
  have horder : instructions.filterMap SampledSineNestedCPPInstruction.recordIndex =
      List.range Q := by
    simpa only [instructions, Q, List.filterMap_reverse] using
      sampledSineNestedCPPInstructions_recordOrder inner outer
  have hoff : List.ofFn (fun i : Fin Q => i.val) = List.range Q := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  apply (List.map_injective_iff.mpr (Fin.val_injective : Function.Injective (Fin.val : Fin Q → ℕ)))
  rw [List.map_ofFn]
  change (((sampledSineNestedSchedule fixed inner outer).filterMap
    (fun i => i.elim (fun _ => none) some)).map Fin.val) = List.ofFn (fun i : Fin Q => i.val)
  rw [hoff, ← horder, sampledSineNestedSchedule, List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro i hi
  cases i with
  | outerFixed _ => rfl
  | innerFixed _ _ => rfl
  | query out inn second j =>
      have hj : j ∈ List.range Q := by
        rw [← horder]
        exact List.mem_filterMap.mpr ⟨.query out inn second j, hi, rfl⟩
      have hj' : j < sampledSineNestedRecordWidth inner * (cppCounts outer).1 :=
        List.mem_range.mp hj
      simp [SampledSineNestedCPPInstruction.schedule, SampledSineNestedCPPInstruction.recordIndex, hj']

/-- Grouping the original fixed instructions around the numbered calls
preserves the nested channel execution. -/
theorem sampledSineNestedSchedule_run_map {J : Type} {D : ℕ}
    (fixed : SampledSineNestedCPPInstruction J → QuantumChannel D D)
    (inner outer : List (CPPStep J))
    (raw : Fin (sampledSineNestedRecordWidth inner * (cppCounts outer).1) → QuantumChannel D D) :
    (run ((sampledSineNestedSchedule fixed inner outer).map fun i => i.elim id raw)).map =
      (stateSketchFixedQueryWord
        (stateSketchFixedQuerySegments (sampledSineNestedSchedule fixed inner outer)
          (sampledSineNestedSchedule_queries fixed inner outer)) raw).map :=
  stateSketchFixedInstructionWord_eq raw _ (sampledSineNestedSchedule_queries fixed inner outer)

/-- Evaluate the actual query label using the callback for its directions
and sample window position. -/
def SampledSineNestedCPPInstruction.execute {J : Type} {D : ℕ}
    (fixed : SampledSineNestedCPPInstruction J → QuantumChannel D D)
    (phase : Bool → Bool → Bool → ℕ → QuantumChannel D D) :
    SampledSineNestedCPPInstruction J → QuantumChannel D D
  | .query out inn second q => phase out inn second q
  | i => fixed i

/-- The numbered schedule supplies exactly the original directions to each
sample-window query and preserves the map of the actual chronological word. -/
theorem sampledSineNestedSchedule_execute_map {J : Type} {D : ℕ}
    (fixed : SampledSineNestedCPPInstruction J → QuantumChannel D D)
    (phase : Bool → Bool → Bool → ℕ → QuantumChannel D D)
    (inner outer : List (CPPStep J)) :
    (run ((sampledSineNestedCPPInstructions inner outer).reverse.map
      (SampledSineNestedCPPInstruction.execute fixed phase))).map =
    (stateSketchFixedQueryWord
      (stateSketchFixedQuerySegments (sampledSineNestedSchedule fixed inner outer)
        (sampledSineNestedSchedule_queries fixed inner outer))
      (fun q =>
        let tag := sampledSineNestedPhaseTagAt inner outer q
        phase tag.1 tag.2.1 tag.2.2 q.val)).map := by
  let Q := sampledSineNestedRecordWidth inner * (cppCounts outer).1
  let raw (q : Fin Q) :=
    let tag := sampledSineNestedPhaseTagAt inner outer q
    phase tag.1 tag.2.1 tag.2.2 q.val
  change _ = (stateSketchFixedQueryWord _ raw).map
  rw [← sampledSineNestedSchedule_run_map fixed inner outer raw]
  apply congrArg (fun word => (run word).map)
  rw [sampledSineNestedSchedule, List.map_map]
  apply List.map_congr_left
  intro i hi
  cases i with
  | outerFixed _ => rfl
  | innerFixed _ _ => rfl
  | query out inn second j =>
      have hj : j ∈ List.range Q := by
        rw [← sampledSineNestedCPPInstructions_recordOrder inner outer, ← List.filterMap_reverse]
        exact List.mem_filterMap.mpr ⟨.query out inn second j, hi, rfl⟩
      have hj' : j < sampledSineNestedRecordWidth inner * (cppCounts outer).1 :=
        List.mem_range.mp hj
      have htag := sampledSineNestedPhaseTagAt_of_mem_query inner outer ⟨j, hj'⟩ out inn second hi
      simp only [SampledSineNestedCPPInstruction.execute, Function.comp_apply,
        SampledSineNestedCPPInstruction.schedule, SampledSineNestedCPPInstruction.recordIndex,
        dite_eq_left hj', Sum.elim_inr, raw, htag]


end
end
end QuantumMachineLearning.Papers.MassiveData26
