module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSampledSineWord

/-!

# Chronological records for nested sampled sine words

An outer forward query reuses the chronological local indices of the actual
inner sampled word. An outer backward query reverses the whole inner word,
adjoints each inner factor, and changes a local record `j` to `W - 1 - j`.
The resulting global chronological records cover consecutive width-`W` blocks.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.QsvtCore.QsVtMain

noncomputable section
@[expose] public section

/-- The number of phase records consumed by one inner sampled sine word. -/
def sampledSineNestedRecordWidth {J : Type} (inner : List (CPPStep J)) : ℕ :=
  2 * (cppCounts inner).1

/-- A nested instruction carrying the outer direction and its global record. -/
inductive SampledSineNestedCPPInstruction (J : Type)
  | outerFixed : CPPStep J → SampledSineNestedCPPInstruction J
  | innerFixed : (outerAdjoint : Bool) → CPPStep J → SampledSineNestedCPPInstruction J
  | query : (outerAdjoint innerAdjoint second : Bool) → ℕ →
    SampledSineNestedCPPInstruction J

/-- Only nested phase queries consume global records. -/
def SampledSineNestedCPPInstruction.recordIndex {J : Type} :
    SampledSineNestedCPPInstruction J → Option ℕ
  | .outerFixed _ | .innerFixed _ _ => none
  | .query _ _ _ j => some j

/-- An outer forward call preserves the inner factor and local record. -/
def sampledSineNestedForwardInstruction {J : Type} (offset : ℕ) :
    SampledSineCPPInstruction J → SampledSineNestedCPPInstruction J
  | .fixed step => .innerFixed false step
  | .query innerAdjoint second j =>
      .query false innerAdjoint second (offset + j)

/-- An outer backward call reverses the inner word factor by factor. -/
def sampledSineNestedBackwardInstruction {J : Type} (offset width : ℕ) :
    SampledSineCPPInstruction J → SampledSineNestedCPPInstruction J
  | .fixed step => .innerFixed true step
  | .query innerAdjoint second j =>
      .query true innerAdjoint second (offset + (width - 1 - j))

/-- Expand the outer CPP word using the actual inner sampled instructions.
The result is in matrix-product order; reversing it gives execution order. -/
def sampledSineNestedCPPInstructions {J : Type} :
    (inner outer : List (CPPStep J)) → List (SampledSineNestedCPPInstruction J)
  | _, [] => []
  | inner, .forward :: outer =>
      (sampledSineCPPInstructions inner).map
        (sampledSineNestedForwardInstruction
          (sampledSineNestedRecordWidth inner * (cppCounts outer).1)) ++
      sampledSineNestedCPPInstructions inner outer
  | inner, .backward :: outer =>
      (sampledSineCPPInstructions inner).reverse.map
        (sampledSineNestedBackwardInstruction
          (sampledSineNestedRecordWidth inner * (cppCounts outer).1)
          (sampledSineNestedRecordWidth inner)) ++
      sampledSineNestedCPPInstructions inner outer
  | inner, outerStep :: outer =>
      .outerFixed outerStep :: sampledSineNestedCPPInstructions inner outer

private theorem sampledSineCPPInstructions_filterMap {J : Type}
    (inner : List (CPPStep J)) :
    (sampledSineCPPInstructions inner).filterMap
        SampledSineCPPInstruction.recordIndex =
      (List.range (sampledSineNestedRecordWidth inner)).reverse := by
  have h := congrArg List.reverse (sampledSineCPPInstructions_recordOrder inner)
  simpa only [List.reverse_reverse, sampledSineNestedRecordWidth] using h

private theorem sampledSineCPPInstructions_reverse_filterMap {J : Type}
    (inner : List (CPPStep J)) :
    (sampledSineCPPInstructions inner).reverse.filterMap
        SampledSineCPPInstruction.recordIndex =
      List.range (sampledSineNestedRecordWidth inner) := by
  rw [List.filterMap_reverse, sampledSineCPPInstructions_filterMap,
    List.reverse_reverse]

private theorem sampledSineNestedForwardInstruction_filterMap {J : Type}
    (offset : ℕ) (instructions : List (SampledSineCPPInstruction J)) :
    (instructions.map (sampledSineNestedForwardInstruction offset)).filterMap
        SampledSineNestedCPPInstruction.recordIndex =
      (instructions.filterMap SampledSineCPPInstruction.recordIndex).map
        (offset + ·) := by
  rw [List.filterMap_map, List.map_filterMap]
  apply congrArg (fun f => instructions.filterMap f)
  funext instruction
  cases instruction <;> rfl

private theorem sampledSineNestedBackwardInstruction_filterMap {J : Type}
    (offset width : ℕ) (instructions : List (SampledSineCPPInstruction J)) :
    (instructions.map (sampledSineNestedBackwardInstruction offset width)).filterMap
        SampledSineNestedCPPInstruction.recordIndex =
      (instructions.filterMap SampledSineCPPInstruction.recordIndex).map
        (fun j => offset + (width - 1 - j)) := by
  rw [List.filterMap_map, List.map_filterMap]
  apply congrArg (fun f => instructions.filterMap f)
  funext instruction
  cases instruction <;> rfl

private theorem reverse_descending_range_map (base width : ℕ) :
    ((List.range width).map (fun j => base + (width - 1 - j))).reverse =
      (List.range width).map (fun j => base + j) := by
  have hrev : (List.range width).reverse =
      (List.range width).map (fun j => width - 1 - j) := by
    simpa only [List.range_eq_range', Nat.zero_add] using
      List.reverse_range' (s := 0) (n := width)
  have h : (List.range width).map (fun j => base + (width - 1 - j)) =
      (List.range width).reverse.map (fun j => base + j) := by
    rw [hrev, List.map_map, Function.comp_def]
  rw [h, List.map_reverse, List.reverse_reverse]

private theorem sampledSineNestedForwardRecords {J : Type}
    (inner : List (CPPStep J)) (offset : ℕ) :
    ((sampledSineCPPInstructions inner).map
        (sampledSineNestedForwardInstruction offset)).filterMap
        SampledSineNestedCPPInstruction.recordIndex =
      (List.range (sampledSineNestedRecordWidth inner)).reverse.map
        (offset + ·) := by
  rw [sampledSineNestedForwardInstruction_filterMap,
    sampledSineCPPInstructions_filterMap]

private theorem sampledSineNestedBackwardRecords {J : Type}
    (inner : List (CPPStep J)) (offset : ℕ) :
    ((sampledSineCPPInstructions inner).reverse.map
        (sampledSineNestedBackwardInstruction offset
          (sampledSineNestedRecordWidth inner))).filterMap
        SampledSineNestedCPPInstruction.recordIndex =
      (List.range (sampledSineNestedRecordWidth inner)).map
        (fun j => offset + (sampledSineNestedRecordWidth inner - 1 - j)) := by
  rw [sampledSineNestedBackwardInstruction_filterMap,
    sampledSineCPPInstructions_reverse_filterMap]

private theorem sampledSineNestedForwardRecordsReverse {J : Type}
    (inner : List (CPPStep J)) (offset : ℕ) :
    (((sampledSineCPPInstructions inner).map
        (sampledSineNestedForwardInstruction offset)).filterMap
        SampledSineNestedCPPInstruction.recordIndex).reverse =
      (List.range (sampledSineNestedRecordWidth inner)).map
        (offset + ·) := by
  rw [sampledSineNestedForwardRecords, List.map_reverse,
    List.reverse_reverse]

private theorem sampledSineNestedBackwardRecordsReverse {J : Type}
    (inner : List (CPPStep J)) (offset : ℕ) :
    (((sampledSineCPPInstructions inner).reverse.map
        (sampledSineNestedBackwardInstruction offset
          (sampledSineNestedRecordWidth inner))).filterMap
        SampledSineNestedCPPInstruction.recordIndex).reverse =
      (List.range (sampledSineNestedRecordWidth inner)).map
        (offset + ·) := by
  rw [sampledSineNestedBackwardRecords, reverse_descending_range_map]

private theorem range_mul_succ (width queryCount : ℕ) :
    List.range (width * (queryCount + 1)) =
      List.range (width * queryCount) ++
      (List.range width).map (width * queryCount + ·) := by
  rw [Nat.mul_add, Nat.mul_one, List.range_add]

/-- The records read in actual execution order are exactly the initial global
interval of length the inner width times the outer query count. -/
theorem sampledSineNestedCPPInstructions_recordOrder {J : Type}
    (inner outer : List (CPPStep J)) :
    ((sampledSineNestedCPPInstructions inner outer).filterMap
        SampledSineNestedCPPInstruction.recordIndex).reverse =
      List.range
        (sampledSineNestedRecordWidth inner * (cppCounts outer).1) := by
  induction outer with
  | nil => rfl
  | cons outerStep outer ih =>
    cases outerStep with
    | forward =>
      simp only [sampledSineNestedCPPInstructions, List.filterMap_append,
        List.reverse_append, cppCounts]
      rw [sampledSineNestedForwardRecordsReverse, ih, range_mul_succ]
    | backward =>
      simp only [sampledSineNestedCPPInstructions, List.filterMap_append,
        List.reverse_append, cppCounts]
      rw [sampledSineNestedBackwardRecordsReverse, ih, range_mul_succ]
    | projectorP =>
      simpa only [sampledSineNestedCPPInstructions, List.filterMap_cons,
        SampledSineNestedCPPInstruction.recordIndex, cppCounts] using ih
    | projectorQ =>
      simpa only [sampledSineNestedCPPInstructions, List.filterMap_cons,
        SampledSineNestedCPPInstruction.recordIndex, cppCounts] using ih
    | phase _ =>
      simpa only [sampledSineNestedCPPInstructions, List.filterMap_cons,
        SampledSineNestedCPPInstruction.recordIndex, cppCounts] using ih

/-- The actual phase instructions in execution order, retaining their sign
flags together with the global record number. -/
def sampledSineNestedPhaseTags {J : Type} (inner outer : List (CPPStep J)) :
    List ((Bool × Bool × Bool) × ℕ) :=
  (sampledSineNestedCPPInstructions inner outer).reverse.filterMap fun
    | .outerFixed _ | .innerFixed _ _ => none
    | .query out inn second j => some ((out, inn, second), j)

/-- Each chronological phase tag carries exactly its position as the record
number. The tag still contains the actual directions of both CPP layers. -/
theorem sampledSineNestedPhaseTags_recordOrder {J : Type} (inner outer : List (CPPStep J)) :
    (sampledSineNestedPhaseTags inner outer).map Prod.snd =
      List.range (sampledSineNestedRecordWidth inner * (cppCounts outer).1) := by
  rw [sampledSineNestedPhaseTags, List.map_filterMap, List.filterMap_reverse,
    ← sampledSineNestedCPPInstructions_recordOrder inner outer]
  apply congrArg List.reverse
  apply congrArg (fun f => (sampledSineNestedCPPInstructions inner outer).filterMap f)
  funext i
  cases i <;> rfl

/-- Read the directions and phase position of the actual query at a finite
chronological index. -/
def sampledSineNestedPhaseTagAt {J : Type} (inner outer : List (CPPStep J))
    (q : Fin (sampledSineNestedRecordWidth inner * (cppCounts outer).1)) :
    Bool × Bool × Bool :=
  let tags := sampledSineNestedPhaseTags inner outer
  have hlen : tags.length = sampledSineNestedRecordWidth inner * (cppCounts outer).1 := by
    have h := congrArg List.length (sampledSineNestedPhaseTags_recordOrder inner outer)
    simpa only [tags, List.length_map, List.length_range] using h
  (tags.get ⟨q.val, by rw [hlen]; exact q.isLt⟩).1

/-- Looking up the label of an actual query recovers its original flags. -/
theorem sampledSineNestedPhaseTagAt_of_mem_query {J : Type} (inner outer : List (CPPStep J))
    (q : Fin (sampledSineNestedRecordWidth inner * (cppCounts outer).1)) (out inn second : Bool)
    (h : SampledSineNestedCPPInstruction.query out inn second q.val ∈
      (sampledSineNestedCPPInstructions inner outer).reverse) :
    sampledSineNestedPhaseTagAt inner outer q = (out, inn, second) := by
  let tags := sampledSineNestedPhaseTags inner outer
  have ho : tags.map Prod.snd =
      List.range (sampledSineNestedRecordWidth inner * (cppCounts outer).1) :=
    sampledSineNestedPhaseTags_recordOrder inner outer
  have hlen : tags.length = sampledSineNestedRecordWidth inner * (cppCounts outer).1 := by
    simpa only [List.length_map, List.length_range] using congrArg List.length ho
  have hm : ((out, inn, second), q.val) ∈ tags :=
    List.mem_filterMap.mpr ⟨.query out inn second q.val, h, rfl⟩
  obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.mp hget
  have hpos := congrArg (fun values : List ℕ => values[k]?) ho
  rw [List.getElem?_map, hget, List.getElem?_range (by simpa only [hlen] using hk)] at hpos
  have he : q.val = k := Option.some.inj hpos
  change (tags.get ⟨q.val, by rw [hlen]; exact q.isLt⟩).1 = _
  cases he
  exact congrArg Prod.fst hval

/-- A zero-width inner word consumes no records for any outer word. -/
theorem sampledSineNestedCPPInstructions_recordOrder_zeroWidth {J : Type}
    (inner outer : List (CPPStep J))
    (h : sampledSineNestedRecordWidth inner = 0) :
    ((sampledSineNestedCPPInstructions inner outer).filterMap
        SampledSineNestedCPPInstruction.recordIndex).reverse = [] := by
  simp [sampledSineNestedCPPInstructions_recordOrder, h]

/-- The empty outer word has no nested instructions. -/
theorem sampledSineNestedCPPInstructions_nil {J : Type}
    (inner : List (CPPStep J)) :
    sampledSineNestedCPPInstructions inner [] = [] := rfl

/-- After all earlier outer queries, one backward call consumes exactly its
contiguous global interval, despite reversing and adjointing the inner word. -/
theorem sampledSineNestedCPPInstructions_recordOrder_backward {J : Type}
    (inner outer : List (CPPStep J)) :
    ((sampledSineNestedCPPInstructions inner (.backward :: outer)).filterMap
        SampledSineNestedCPPInstruction.recordIndex).reverse =
      List.range (sampledSineNestedRecordWidth inner * (cppCounts outer).1) ++
      (List.range (sampledSineNestedRecordWidth inner)).map
        (sampledSineNestedRecordWidth inner * (cppCounts outer).1 + ·) := by
  simp only [sampledSineNestedCPPInstructions, List.filterMap_append,
    List.reverse_append]
  rw [sampledSineNestedBackwardRecordsReverse,
    sampledSineNestedCPPInstructions_recordOrder]

end
end
end QuantumMachineLearning.Papers.MassiveData26
