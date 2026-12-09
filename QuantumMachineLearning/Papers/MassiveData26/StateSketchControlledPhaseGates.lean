module

public import Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!

# Controlled phase on the parity wire

After computing the Pauli parity into a pivot wire, two one-wire phases and
two CNOTs apply the corresponding phase conditioned on a distinct wire.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (GateCount)

noncomputable section
@[expose] public section

/-- The chronological gate word for a phase controlled on the true value. -/
def stateSketchControlledPivotWord {n : ℕ} (θ : ℝ) (control pivot : Fin n) :
    List (ReflectionGate n) :=
  [.inl (pivot, Rz (-θ)), .inr (control, pivot),
    .inl (pivot, Rz θ), .inr (control, pivot)]

/-- The phase conditional on the control wire, with the sign given by the pivot. -/
def stateSketchControlledPivotEntry {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (x : Reg n) : ℂ :=
  if x control then
    if x pivot then Complex.exp (-(θ : ℂ) * Complex.I)
    else Complex.exp ((θ : ℂ) * Complex.I)
  else 1

/-- Every gate is legal if the control and pivot are distinct. -/
theorem stateSketchControlledPivotWord_legal {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (h : control ≠ pivot) : reflectionLegal (stateSketchControlledPivotWord θ control pivot) := by
  intro g hg
  simp only [stateSketchControlledPivotWord, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact rz_unitary (-θ)
  · exact h
  · exact rz_unitary θ
  · exact h

/-- The controlled pivot word uses four elementary gates. -/
theorem stateSketchControlledPivotWord_gateCount {n : ℕ} (θ : ℝ) (control pivot : Fin n) :
    GateCount (reflectionCompile (stateSketchControlledPivotWord θ control pivot)) = 4 := by
  rw [gateCount_reflectionCompile]
  rfl

private theorem applyGate_wireRz_ket {n : ℕ} (θ : ℝ) (pivot : Fin n) (x : Reg n) :
    ApplyGate (wireGate n pivot (Rz θ)) (Ket x) =
      (if x pivot then Complex.exp ((θ : ℂ) * Complex.I) else 1) • Ket x := by
  rw [applyGate_wireGate_ket]
  have hu := Function.update_eq_self pivot x
  cases hp : x pivot <;> simp [Rz, hp ▸ hu]

/-- The four-gate word acts by the intended phase on each basis state. -/
theorem stateSketchControlledPivotWord_ket {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (h : control ≠ pivot) (x : Reg n) :
    ApplyGate (reflectionProgramMatrix (stateSketchControlledPivotWord θ control pivot)) (Ket x) =
      stateSketchControlledPivotEntry θ control pivot x • Ket x := by
  simp only [stateSketchControlledPivotWord, reflectionProgramMatrix, reflectionGateMatrix, one_mul,
    applyGate_mul, applyGate_wireRz_ket, applyGate_cnotGate_ket n control pivot h,
    reflectionApplyGate_smul]
  have hflip := cnotUpdate_involutive n control pivot h x
  dsimp only at hflip
  rw [hflip, Function.update_self]
  cases hc : x control <;> cases hp : x pivot <;>
    simp [stateSketchControlledPivotEntry, hc, hp, smul_smul, ← Complex.exp_add]

/-- The full program matrix is the intended conditional diagonal phase. -/
theorem stateSketchControlledPivotWord_matrix {n : ℕ} (θ : ℝ) (control pivot : Fin n)
    (h : control ≠ pivot) :
    reflectionProgramMatrix (stateSketchControlledPivotWord θ control pivot) =
      Matrix.diagonal (stateSketchControlledPivotEntry θ control pivot) := by
  apply Matrix.ext
  intro i j
  rw [← applyGate_eq_mulVec_ket (reflectionProgramMatrix (stateSketchControlledPivotWord θ control pivot)) j i,
    stateSketchControlledPivotWord_ket θ control pivot h]
  by_cases hij : i = j
  · subst j
    simp [Qatlib.Foundations.PureStateMath.Ket]
  · simp [Qatlib.Foundations.PureStateMath.Ket, hij]

end
end
end QuantumMachineLearning.Papers.MassiveData26
