module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessParityFanIn
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchControlledPhaseGates

/-!

# Controlled Pauli parity phases

The phase is applied between a CNOT parity computation and its uncomputation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (GateCount)
open QuantumMachineLearning.Papers.LearningExperiments21
  (cnotProcessGate cnotProcessGate_matrix parityFanInPermutation
    parityFanInValue parityFanInWord parityFanInWord_matrix twoQubitProcessWord)

noncomputable section
@[expose] public section

/-- The CNOTs that collect the support parity on the pivot wire. -/
def stateSketchParityFanIn {n : ℕ} (pivot : Fin n)
    (wires : List {j : Fin n // j ≠ pivot}) : List (ReflectionGate n) :=
  wires.map fun j => .inr (j.val, pivot)

private theorem stateSketchParityFanIn_matrix {n : ℕ} (pivot : Fin n)
    (wires : List {j : Fin n // j ≠ pivot}) :
    reflectionProgramMatrix (stateSketchParityFanIn pivot wires) =
      twoQubitProcessWord (parityFanInWord pivot wires) := by
  induction wires with
  | nil => rfl
  | cons j js ih =>
    change reflectionProgramMatrix (stateSketchParityFanIn pivot js) * cnotGate n j.val pivot =
      twoQubitProcessWord (parityFanInWord pivot js) * (cnotProcessGate j.val pivot j.property).matrix
    rw [ih, cnotProcessGate_matrix]
    rfl

private theorem stateSketchParityFanIn_ket {n : ℕ} (pivot : Fin n)
    (wires : List {j : Fin n // j ≠ pivot}) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix (stateSketchParityFanIn pivot wires)) (Ket x) =
      Ket (parityFanInPermutation pivot wires x) := by
  rw [stateSketchParityFanIn_matrix, parityFanInWord_matrix]
  let e := parityFanInPermutation pivot wires
  have he : Function.Involutive e := fun z => e.symm_apply_apply z
  exact applyGate_permMatrix_ket he x

/-- Compute the support parity onto its pivot, apply the controlled phase,
then undo the parity computation. The pivot is included in the support. -/
def stateSketchControlledParityWord {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (wires : List {j : Fin n // j ≠ pivot}) : List (ReflectionGate n) :=
  stateSketchParityFanIn pivot wires ++ stateSketchControlledPivotWord θ control pivot ++
    stateSketchParityFanIn pivot wires

private theorem stateSketchParityFanIn_legal {n : ℕ} (pivot : Fin n)
    (wires : List {j : Fin n // j ≠ pivot}) :
    reflectionLegal (stateSketchParityFanIn pivot wires) := by
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact j.property

/-- The given word uses only legal CNOTs and single-qubit rotations. -/
theorem stateSketchControlledParityWord_legal {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (h : control ≠ pivot) (wires : List {j : Fin n // j ≠ pivot}) :
    reflectionLegal (stateSketchControlledParityWord θ control pivot wires) := by
  simp [stateSketchControlledParityWord, reflectionLegal_append, stateSketchParityFanIn_legal,
    stateSketchControlledPivotWord_legal θ control pivot h]

/-- There are two CNOTs per non-pivot wire in addition to the four pivot gates. -/
theorem stateSketchControlledParityWord_gateCount {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (wires : List {j : Fin n // j ≠ pivot}) :
    GateCount (reflectionCompile (stateSketchControlledParityWord θ control pivot wires)) =
      2 * wires.length + 4 := by
  simp only [gateCount_reflectionCompile, stateSketchControlledParityWord, List.length_append,
    stateSketchParityFanIn, List.length_map, stateSketchControlledPivotWord, List.length_cons,
    List.length_nil]
  omega

/-- The whole word preserves the register basis state and rotates by the
signed support parity when the control wire is true. -/
theorem stateSketchControlledParityWord_ket {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (h : control ≠ pivot) (wires : List {j : Fin n // j ≠ pivot}) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix (stateSketchControlledParityWord θ control pivot wires)) (Ket x) =
      (if x control then
        if x pivot ^^ parityFanInValue x wires then Complex.exp (-(θ : ℂ) * Complex.I)
        else Complex.exp ((θ : ℂ) * Complex.I)
      else 1) • Ket x := by
  let e := parityFanInPermutation pivot wires
  have he : e (e x) = x := e.symm_apply_apply x
  have hc : e x control = x control := Function.update_of_ne h _ _
  have hp : e x pivot = (x pivot ^^ parityFanInValue x wires) := Function.update_self _ _ _
  simp only [stateSketchControlledParityWord, reflectionProgramMatrix_append,
    applyGate_mul, stateSketchParityFanIn_ket, stateSketchControlledPivotWord_ket θ control pivot h,
    reflectionApplyGate_smul]
  change stateSketchControlledPivotEntry θ control pivot (e x) • Ket (e (e x)) = _
  rw [he]
  simp only [stateSketchControlledPivotEntry, hc, hp]

/-- The one-qubit diagonal phase that is nontrivial on the requested Boolean polarity. -/
def stateSketchPolarityPhase (θ : ℝ) (active : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b =>
    if b = active then Complex.exp ((θ : ℂ) * Complex.I) else 1

/-- Surround the true-polarity controlled word by Pauli X on the control wire. -/
def stateSketchInactiveControlledParityWord {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (wires : List {j : Fin n // j ≠ pivot}) : List (ReflectionGate n) :=
  [.inl (control, PauliX)] ++ stateSketchControlledParityWord θ control pivot wires ++
    [.inl (control, PauliX)]

/-- Select the controlled word for the requested Boolean polarity. -/
def stateSketchControlledParityPolarityWord {n : ℕ} (θ : ℝ) (active : Bool)
    (control pivot : Fin n) (wires : List {j : Fin n // j ≠ pivot}) :
    List (ReflectionGate n) :=
  if active then stateSketchControlledParityWord θ control pivot wires
  else stateSketchInactiveControlledParityWord θ control pivot wires

/-- A one-gate diagonal implementation of the empty parity support. -/
def stateSketchEmptyControlledParityWord {n : ℕ} (θ : ℝ) (active : Bool)
    (control : Fin n) : List (ReflectionGate n) :=
  [.inl (control, stateSketchPolarityPhase θ active)]

/-- The requested polarity phase is a unitary diagonal matrix. -/
private theorem stateSketchPolarityPhase_unitary (θ : ℝ) (active : Bool) :
    stateSketchPolarityPhase θ active ∈ Matrix.unitaryGroup Bool ℂ := by
  apply diagonal_mem_unitaryGroup
  intro b
  by_cases hb : b = active
  · simpa only [hb, ite_true] using Complex.norm_exp_ofReal_mul_I θ
  · simp [hb]

/-- A one-wire Pauli X gate is legal. -/
private theorem stateSketchXGate_legal {n : ℕ} (control : Fin n) :
    reflectionGateLegal (.inl (control, PauliX)) :=
  pauliX_unitary

/-- The singleton Pauli X word is legal. -/
private theorem stateSketchXWord_legal {n : ℕ} (control : Fin n) :
    reflectionLegal [.inl (control, PauliX)] := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl
  exact stateSketchXGate_legal control

/-- A one-wire Pauli X gate flips the control bit of a basis ket. -/
private theorem stateSketchXGate_ket {n : ℕ} (control : Fin n) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix [.inl (control, PauliX)]) (Ket x) =
      Ket (Function.update x control (!(x control))) := by
  simp only [reflectionProgramMatrix, reflectionGateMatrix, one_mul]
  rw [applyGate_wireGate_ket]
  cases hx : x control <;> simp [PauliX, permMatrix, Matrix.of_apply]

/-- The one-wire polarity phase acts diagonally on a basis ket. -/
private theorem stateSketchPolarityWirePhase_ket {n : ℕ} (θ : ℝ) (active : Bool)
    (control : Fin n) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix
      [.inl (control, stateSketchPolarityPhase θ active)]) (Ket x) =
      (if x control = active then Complex.exp ((θ : ℂ) * Complex.I) else 1) • Ket x := by
  simp only [reflectionProgramMatrix, reflectionGateMatrix, one_mul]
  rw [applyGate_wireGate_ket]
  have hu := Function.update_eq_self control x
  cases hx : x control <;> cases active <;> simp [stateSketchPolarityPhase, hx ▸ hu]

/-- Flipping the control bit does not change a parity supported away from that control. -/
private theorem parityFanInValue_update_control {n : ℕ} (pivot control : Fin n)
    (wires : List {j : Fin n // j ≠ pivot})
    (h : ∀ j ∈ wires, j.val ≠ control) (x : Reg n) :
    parityFanInValue (Function.update x control (!(x control))) wires =
      parityFanInValue x wires := by
  induction wires with
  | nil => rfl
  | cons j js ih =>
    simp only [parityFanInValue, Function.update_of_ne (h j (by simp)),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- The X-conjugated word uses only legal CNOTs and single-qubit gates. -/
theorem stateSketchInactiveControlledParityWord_legal {n : ℕ} (θ : ℝ)
    (control pivot : Fin n) (h : control ≠ pivot)
    (wires : List {j : Fin n // j ≠ pivot}) :
    reflectionLegal (stateSketchInactiveControlledParityWord θ control pivot wires) := by
  rw [stateSketchInactiveControlledParityWord, reflectionLegal_append,
    reflectionLegal_append]
  exact ⟨⟨stateSketchXWord_legal control,
    stateSketchControlledParityWord_legal θ control pivot h wires⟩,
    stateSketchXWord_legal control⟩

/-- The false-polarity word uses two Pauli X gates in addition to the true-polarity word. -/
theorem stateSketchInactiveControlledParityWord_gateCount {n : ℕ} (θ : ℝ)
    (control pivot : Fin n) (wires : List {j : Fin n // j ≠ pivot}) :
    GateCount (reflectionCompile
      (stateSketchInactiveControlledParityWord θ control pivot wires)) =
      2 * wires.length + 6 := by
  simp only [gateCount_reflectionCompile, stateSketchInactiveControlledParityWord,
    stateSketchControlledParityWord, stateSketchParityFanIn, stateSketchControlledPivotWord,
    List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

/-- The false-polarity word acts on the support parity exactly when the control is false,
provided every non-pivot support wire is also distinct from the control. -/
theorem stateSketchInactiveControlledParityWord_ket {n : ℕ} (θ : ℝ)
    (control pivot : Fin n) (h : control ≠ pivot)
    (wires : List {j : Fin n // j ≠ pivot})
    (hw : ∀ j ∈ wires, j.val ≠ control) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix
      (stateSketchInactiveControlledParityWord θ control pivot wires)) (Ket x) =
      (if x control = false then
        if x pivot ^^ parityFanInValue x wires then Complex.exp (-(θ : ℂ) * Complex.I)
        else Complex.exp ((θ : ℂ) * Complex.I)
      else 1) • Ket x := by
  rw [stateSketchInactiveControlledParityWord, reflectionProgramMatrix_append,
    reflectionProgramMatrix_append, applyGate_mul, applyGate_mul, stateSketchXGate_ket,
    stateSketchControlledParityWord_ket θ control pivot h, reflectionApplyGate_smul,
    stateSketchXGate_ket]
  have hx' : Function.update x control (!(x control)) control = !(x control) :=
    Function.update_self _ _ _
  have hp : Function.update x control (!(x control)) pivot = x pivot :=
    Function.update_of_ne (Ne.symm h) _ _
  have hpar : parityFanInValue (Function.update x control (!(x control))) wires =
      parityFanInValue x wires :=
    parityFanInValue_update_control pivot control wires hw x
  have hinv :
      Function.update (Function.update x control (!(x control))) control
        (!(Function.update x control (!(x control)) control)) = x := by
    simp only [hx', Bool.not_not, Function.update_idem, Function.update_eq_self]
  rw [hinv, hx', hp, hpar]
  cases x control <;> simp

/-- Every gate in the nonempty polarity selector is legal. -/
theorem stateSketchControlledParityPolarityWord_legal {n : ℕ} (θ : ℝ) (active : Bool)
    (control pivot : Fin n) (h : control ≠ pivot)
    (wires : List {j : Fin n // j ≠ pivot}) :
    reflectionLegal (stateSketchControlledParityPolarityWord θ active control pivot wires) := by
  cases active with
  | true => simpa [stateSketchControlledParityPolarityWord] using
      stateSketchControlledParityWord_legal θ control pivot h wires
  | false => simpa [stateSketchControlledParityPolarityWord] using
      stateSketchInactiveControlledParityWord_legal θ control pivot h wires

/-- The nonempty polarity word uses four pivot gates, two CNOTs per non-pivot support wire,
and two additional X gates only for the false polarity. -/
theorem stateSketchControlledParityPolarityWord_gateCount {n : ℕ} (θ : ℝ) (active : Bool)
    (control pivot : Fin n) (wires : List {j : Fin n // j ≠ pivot}) :
    GateCount (reflectionCompile
      (stateSketchControlledParityPolarityWord θ active control pivot wires)) =
      2 * wires.length + 4 + (if active then 0 else 2) := by
  cases active with
  | true => simpa [stateSketchControlledParityPolarityWord] using
      stateSketchControlledParityWord_gateCount θ control pivot wires
  | false => simpa [stateSketchControlledParityPolarityWord, Nat.add_assoc] using
      stateSketchInactiveControlledParityWord_gateCount θ control pivot wires

/-- The nonempty polarity word acts on the support parity exactly when the control bit
equals the requested polarity, assuming all non-pivot support wires avoid the control. -/
theorem stateSketchControlledParityPolarityWord_ket {n : ℕ} (θ : ℝ) (active : Bool)
    (control pivot : Fin n) (h : control ≠ pivot)
    (wires : List {j : Fin n // j ≠ pivot})
    (hw : ∀ j ∈ wires, j.val ≠ control) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix
      (stateSketchControlledParityPolarityWord θ active control pivot wires)) (Ket x) =
      (if x control = active then
        if x pivot ^^ parityFanInValue x wires then Complex.exp (-(θ : ℂ) * Complex.I)
        else Complex.exp ((θ : ℂ) * Complex.I)
      else 1) • Ket x := by
  cases active with
  | true =>
      simpa [stateSketchControlledParityPolarityWord] using
        stateSketchControlledParityWord_ket θ control pivot h wires x
  | false =>
      simpa [stateSketchControlledParityPolarityWord] using
        stateSketchInactiveControlledParityWord_ket θ control pivot h wires hw x

/-- The one-gate empty-support word is legal for either polarity. -/
theorem stateSketchEmptyControlledParityWord_legal {n : ℕ} (θ : ℝ) (active : Bool)
    (control : Fin n) :
    reflectionLegal (stateSketchEmptyControlledParityWord θ active control) := by
  intro g hg
  simp only [stateSketchEmptyControlledParityWord, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl
  exact stateSketchPolarityPhase_unitary θ active

/-- The one-gate empty-support word has exactly one gate for either polarity. -/
theorem stateSketchEmptyControlledParityWord_gateCount {n : ℕ} (θ : ℝ) (active : Bool)
    (control : Fin n) :
    GateCount (reflectionCompile
      (stateSketchEmptyControlledParityWord θ active control)) = 1 := by
  rw [gateCount_reflectionCompile]
  rfl

/-- The one-gate empty-support word gives the signed phase exactly on the requested control
polarity. -/
theorem stateSketchEmptyControlledParityWord_ket {n : ℕ} (θ : ℝ) (active : Bool)
    (control : Fin n) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix
      (stateSketchEmptyControlledParityWord θ active control)) (Ket x) =
      (if x control = active then Complex.exp ((θ : ℂ) * Complex.I) else 1) • Ket x := by
  rw [stateSketchEmptyControlledParityWord]
  exact stateSketchPolarityWirePhase_ket θ active control x

end
end
end QuantumMachineLearning.Papers.MassiveData26
