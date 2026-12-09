module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedNumberedWord
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedSchedule
public import QuantumMachineLearning.Papers.MassiveData26.StreamQueryComposition
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPhase
public import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm

/-!

# Channels of the numbered nested CPP word

All indexed phase and fixed matrices act as single-unitary channels.
The channel run executes the matrix factors in the opposite order to
their multiplication, preserving the action on an arbitrary input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate l2_norm_relabelGate_sub)
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run run_append)
open Qatlib.Concepts.QsvtCore.QsVtMain (CPPStep)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)

noncomputable section
@[expose] public section

theorem stateSketch_relabel_mem_unitaryGroup {H : Type} [Fintype H] [DecidableEq H] {D : ℕ}
    (number : H ≃ Fin D) (U : Matrix H H ℂ) (hU : U ∈ unitaryGroup H ℂ) :
    U.submatrix number.symm number.symm ∈ unitaryGroup (Fin D) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU ⊢
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hU, submatrix_one_equiv]

/-- Conjugation by a unitary on a finite workspace using its numbered
matrix coordinates. -/
def stateSketchNumberedUnitaryChannel {H : Type} [Fintype H] [DecidableEq H] {D : ℕ}
    (number : H ≃ Fin D) (U : Matrix H H ℂ) (hU : U ∈ unitaryGroup H ℂ) :
    QuantumChannel D D :=
  let A := U.submatrix number.symm number.symm
  have hA : A ∈ unitaryGroup (Fin D) ℂ := stateSketch_relabel_mem_unitaryGroup number U hU
  ⟨conjBranch A, completelyPositive_conjBranch A, trace_conjBranch_unitary A hA⟩

/-- Numbering the full workspace preserves the operator-distance estimate
used to compare two unitary channels. -/
theorem stateSketch_numbered_unitary_diamond_le {H : Type} [Fintype H] [DecidableEq H] {D : ℕ}
    (number : H ≃ Fin D) (A C : Matrix H H ℂ)
    (hA : A ∈ unitaryGroup H ℂ) (hC : C ∈ unitaryGroup H ℂ)
    {d : ℝ} (hd : 0 ≤ d) (hop : ‖A - C‖ ≤ d) :
    finiteDiamondNorm ((stateSketchNumberedUnitaryChannel number A hA).map -
      (stateSketchNumberedUnitaryChannel number C hC).map) ≤ ENNReal.ofReal (2 * d) := by
  apply state_sketch_unitary_diamond_le _ _ (stateSketch_relabel_mem_unitaryGroup number A hA)
    (stateSketch_relabel_mem_unitaryGroup number C hC) hd
  change ‖relabelGate number A - relabelGate number C‖ ≤ d
  rw [l2_norm_relabelGate_sub]
  exact hop

/-- Compose the numbered unitary channels in chronological order. The
resulting map is conjugation by the product of the matrix-ordered factors. -/
theorem stateSketch_numberedUnitaryChannel_word_map {H : Type}
    [Fintype H] [DecidableEq H] {D : ℕ}
    (number : H ≃ Fin D) (W : List (unitaryGroup H ℂ)) :
    (run (W.reverse.map fun U => stateSketchNumberedUnitaryChannel number U.val U.property)).map =
      conjBranch ((W.map Subtype.val).prod.submatrix number.symm number.symm) := by
  induction W with
  | nil =>
      simp only [List.reverse_nil, List.map_nil, List.prod_nil, run,
        submatrix_one_equiv, QuantumChannel.id]
      apply LinearMap.ext
      intro ρ
      simp
  | cons U W ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [run_append]
      change ((run [stateSketchNumberedUnitaryChannel number U.val U.property]).map).comp
          ((run (W.reverse.map fun V =>
            stateSketchNumberedUnitaryChannel number V.val V.property)).map) = _
      rw [ih]
      simp only [run, QuantumChannel.comp, QuantumChannel.id, LinearMap.id_comp,
        stateSketchNumberedUnitaryChannel, List.prod_cons, conjBranch_comp, submatrix_mul_equiv]

variable {J α : Type} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]

local notation "Inner" => J × (Bool × (Bool × α))
local notation "Outer" => J × (Bool × Inner)

/-- The actual nested circuit as a chronological list of CPTP channels on
the same numbered workspace. -/
def sampledSineNestedChannels {D : ℕ} (number : Outer ≃ Fin D)
    {P Q : Matrix (Bool × α) (Bool × α) ℂ} {Pouter Qouter : Matrix Inner Inner ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    {primitive : Bool → Bool → Bool → ℕ → Matrix Inner Inner ℂ}
    (hPrimitive : ∀ out inn second q, primitive out inn second q ∈ unitaryGroup Inner ℂ)
    (inner outer : List (CPPStep J)) : List (QuantumChannel D D) :=
  (sampledSineNestedCPPInstructions inner outer).reverse.map fun i =>
    stateSketchNumberedUnitaryChannel number (i.matrix P Q Pouter Qouter primitive)
      (i.matrix_unitary hP hQ hPo hQo hPrimitive)

/-- The chronological CPTP execution implements the numbered nested CPP
word on every input operator. -/
theorem sampledSineNestedChannels_run_map {D : ℕ} (number : Outer ≃ Fin D)
    {P Q : Matrix (Bool × α) (Bool × α) ℂ} {Pouter Qouter : Matrix Inner Inner ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    {primitive : Bool → Bool → Bool → ℕ → Matrix Inner Inner ℂ}
    (hPrimitive : ∀ out inn second q, primitive out inn second q ∈ unitaryGroup Inner ℂ)
    (inner outer : List (CPPStep J)) :
    (run (sampledSineNestedChannels number hP hQ hPo hQo hPrimitive inner outer)).map =
      conjBranch ((sampledSineNestedEvaluate P Q Pouter Qouter primitive inner outer).submatrix
        number.symm number.symm) := by
  let U (i : SampledSineNestedCPPInstruction J) : unitaryGroup Outer ℂ :=
    ⟨i.matrix P Q Pouter Qouter primitive, i.matrix_unitary hP hQ hPo hQo hPrimitive⟩
  have h := stateSketch_numberedUnitaryChannel_word_map number
    ((sampledSineNestedCPPInstructions inner outer).map U)
  simpa only [sampledSineNestedChannels, sampledSineNestedEvaluate, List.map_reverse,
    List.map_map, Function.comp_def, U] using h


private theorem channel_eq_of_map {D : ℕ} {A B : QuantumChannel D D}
    (h : A.map = B.map) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- The actual fixed matrices, independent of the realization chosen for each phase. -/
def sampledSineNestedFixedChannels {D : ℕ} (number : Outer ≃ Fin D)
    {P Q : Matrix (Bool × α) (Bool × α) ℂ} {Pouter Qouter : Matrix Inner Inner ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (i : SampledSineNestedCPPInstruction J) : QuantumChannel D D :=
  stateSketchNumberedUnitaryChannel number (i.matrix P Q Pouter Qouter (fun _ _ _ _ => 1))
    (i.matrix_unitary hP hQ hPo hQo (fun _ _ _ _ => (unitaryGroup Inner ℂ).one_mem))

/-- The chronological grouping uses exactly the source fixed matrices. The
query realization can be changed using its channel map on the same workspace. -/
theorem sampledSineNestedChannels_scheduled_map {D : ℕ} (number : Outer ≃ Fin D)
    {P Q : Matrix (Bool × α) (Bool × α) ℂ} {Pouter Qouter : Matrix Inner Inner ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    {primitive : Bool → Bool → Bool → ℕ → Matrix Inner Inner ℂ}
    (hPrimitive : ∀ out inn second q, primitive out inn second q ∈ unitaryGroup Inner ℂ)
    (phase : Bool → Bool → Bool → ℕ → QuantumChannel D D)
    (inner outer : List (CPPStep J))
    (hPhase : ∀ out inn second j,
      SampledSineNestedCPPInstruction.query out inn second j ∈
        sampledSineNestedCPPInstructions inner outer →
      let U := nestedSampledSineLift (J := J) (primitive out inn second j)
      (phase out inn second j).map = conjBranch (U.submatrix number.symm number.symm)) :
    let fixed := sampledSineNestedFixedChannels number hP hQ hPo hQo
    (run (sampledSineNestedChannels number hP hQ hPo hQo hPrimitive inner outer)).map =
    (stateSketchFixedQueryWord
      (stateSketchFixedQuerySegments (sampledSineNestedSchedule fixed inner outer)
        (sampledSineNestedSchedule_queries fixed inner outer))
      (fun q =>
        let tag := sampledSineNestedPhaseTagAt inner outer q
        phase tag.1 tag.2.1 tag.2.2 q.val)).map := by
  let fixed := sampledSineNestedFixedChannels number hP hQ hPo hQo
  change (run (sampledSineNestedChannels number hP hQ hPo hQo hPrimitive inner outer)).map =
    (stateSketchFixedQueryWord
      (stateSketchFixedQuerySegments (sampledSineNestedSchedule fixed inner outer)
        (sampledSineNestedSchedule_queries fixed inner outer)) _).map
  rw [← sampledSineNestedSchedule_execute_map fixed phase inner outer]
  apply congrArg (fun word => (run word).map)
  unfold sampledSineNestedChannels
  apply List.map_congr_left
  intro i hi
  have hmem := List.mem_reverse.mp hi
  cases i with
  | innerFixed out s => rfl
  | outerFixed s => rfl
  | query out inn second j =>
      apply channel_eq_of_map
      exact (hPhase out inn second j hmem).symm

end
end
end QuantumMachineLearning.Papers.MassiveData26
