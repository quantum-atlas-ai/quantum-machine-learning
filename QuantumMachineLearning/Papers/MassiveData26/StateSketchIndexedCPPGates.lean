module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSamplePauliTransport

/-!

# Fixed indexed phase gates of the nested CPP compilation

The family wire chooses the angle and the CPP signal wire chooses its sign.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.PhaseGeometry.Phase (anglePhase)
open Qatlib.Concepts.QsvtCore.QsVtMain (CPPStep cppInstruction cppBitPhase)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (GateCount)
open QuantumMachineLearning.Papers.LearningExperiments21 (parityFanInValue)
open scoped Kronecker

noncomputable section
@[expose] public section

private theorem stateSketch_anglePhase_exp (t : ℝ) :
    anglePhase t = Complex.exp ((t : ℂ) * Complex.I) :=
  Complex.ext (Complex.exp_ofReal_mul_I_re t).symm (Complex.exp_ofReal_mul_I_im t).symm

private theorem stateSketch_anglePhase_star (t : ℝ) :
    star (anglePhase t) = Complex.exp (-(t : ℂ) * Complex.I) := by
  rw [stateSketch_anglePhase_exp, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

/-- Use the two disjoint control polarities to choose the CPP angle and
rotate the signal wire. The action is exact on the whole register. -/
theorem stateSketch_indexed_cpp_phase_gates {width : ℕ} (family signal : Fin width)
    (hne : family ≠ signal) (f : Bool → ℝ) :
    ∃ word : List (ReflectionGate width), reflectionLegal word ∧
      GateCount (reflectionCompile word) = 10 ∧
      reflectionProgramMatrix word = Matrix.diagonal (fun x : Reg width =>
        if x signal then anglePhase (f (x family)) else star (anglePhase (f (x family)))) := by
  let wf := stateSketchControlledParityPolarityWord (-f false) false family signal []
  let wt := stateSketchControlledParityPolarityWord (-f true) true family signal []
  have hf := stateSketchControlledParityPolarityWord_legal (-f false) false family signal hne []
  have ht := stateSketchControlledParityPolarityWord_legal (-f true) true family signal hne []
  refine ⟨wf ++ wt, (reflectionLegal_append wf wt).2 ⟨hf, ht⟩, ?_, ?_⟩
  · have hcf := stateSketchControlledParityPolarityWord_gateCount (-f false) false family signal []
    have hct := stateSketchControlledParityPolarityWord_gateCount (-f true) true family signal []
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero] at hcf hct
    rw [gateCount_reflectionCompile, List.length_append, ← gateCount_reflectionCompile,
      ← gateCount_reflectionCompile]
    exact congrArg₂ (· + ·) hcf hct
  · have hket (x : Reg width) : ApplyGate (reflectionProgramMatrix (wf ++ wt)) (Ket x) =
        (if x signal then anglePhase (f (x family))
          else star (anglePhase (f (x family)))) • Ket x := by
      have hnone : ∀ j : {j : Fin width // j ≠ signal}, j ∈ ([] : List _) → j.val ≠ family :=
        by simp
      rw [reflectionProgramMatrix_append, applyGate_mul]
      rw [show ApplyGate (reflectionProgramMatrix wf) (Ket x) = _ from
        stateSketchControlledParityPolarityWord_ket (-f false) false family signal hne [] hnone x]
      rw [reflectionApplyGate_smul]
      rw [show ApplyGate (reflectionProgramMatrix wt) (Ket x) = _ from
        stateSketchControlledParityPolarityWord_ket (-f true) true family signal hne [] hnone x]
      have hstar (a : ℝ) : (starRingEnd ℂ) (Complex.exp ((a : ℂ) * Complex.I)) =
          Complex.exp (-((a : ℂ) * Complex.I)) := by
        simpa only [starRingEnd_apply, stateSketch_anglePhase_exp, neg_mul] using stateSketch_anglePhase_star a
      simp only [stateSketch_anglePhase_exp]
      cases x family <;> cases x signal <;> simp [parityFanInValue, smul_smul] <;> rw [hstar]
    apply Matrix.ext
    intro i j
    rw [← applyGate_eq_mulVec_ket (reflectionProgramMatrix (wf ++ wt)) j i, hket j]
    by_cases hij : i = j
    · subst j
      simp [Qatlib.Foundations.PureStateMath.Ket]
    · simp [Qatlib.Foundations.PureStateMath.Ket, hij]


private theorem stateSketch_cpp_phase_diagonal {H : Type} [DecidableEq H]
    (f : Bool → ℝ) (P Q : Matrix H H ℂ) :
    cppInstruction 1 P Q (.phase f) =
      Matrix.diagonal (fun x : Bool × (Bool × H) =>
        if x.2.1 then anglePhase (f x.1) else star (anglePhase (f x.1))) := by
  ext ⟨a, b, i⟩ ⟨c, d, j⟩
  by_cases ha : a = c <;> by_cases hb : b = d <;> by_cases hi : i = j <;>
    simp [cppInstruction, cppBitPhase, select, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ha, hb, hi]

local notation "Inner(" n ")" => (Bool × (Bool × (Bool × Fin (2 ^ n))))
local notation "Workspace(" n ")" => (Bool × (Bool × Inner(n)))

private def stateSketchCPPFamilyWire (n : ℕ) (inner : Bool) : Fin (n + 5) :=
  ⟨if inner then n + 2 else n + 4, by split <;> omega⟩

private def stateSketchCPPSignalWire (n : ℕ) (inner : Bool) : Fin (n + 5) :=
  ⟨if inner then n + 1 else n + 3, by split <;> omega⟩

/-- The actual outer or inner indexed phase instruction, including the
adjoint orientation of an inner instruction, uses ten elementary gates. -/
theorem stateSketch_nested_cpp_indexed_phase_gates (n : ℕ) (inner adjoint : Bool)
    (f : Bool → ℝ) (P Q : Matrix (Bool × Fin (2 ^ n)) (Bool × Fin (2 ^ n)) ℂ)
    (Po Qo : Matrix (Inner(n)) (Inner(n)) ℂ) :
    let layout := stateSketchPhysicalWorkspaceLayout n
    let U : Matrix (Workspace(n)) (Workspace(n)) ℂ :=
      if inner then
        let G := cppInstruction 1 P Q (.phase f)
        nestedSampledSineLift (J := Bool) (if adjoint then Gᴴ else G)
      else cppInstruction 1 Po Qo (.phase f)
    ∃ word : List (ReflectionGate (n + 5)), reflectionLegal word ∧
      GateCount (reflectionCompile word) = 10 ∧ reflectionProgramMatrix word = U.submatrix layout layout := by
  let layout := stateSketchPhysicalWorkspaceLayout n
  let c := stateSketchCPPFamilyWire n inner
  let t := stateSketchCPPSignalWire n inner
  let g (a : Bool) := if inner && adjoint then -f a else f a
  have hct : c ≠ t := by
    intro h
    have hv := congrArg Fin.val h
    cases inner <;> simp [c, t, stateSketchCPPFamilyWire, stateSketchCPPSignalWire] at hv
  obtain ⟨word, hlegal, hcount, hmatrix⟩ := stateSketch_indexed_cpp_phase_gates c t hct g
  refine ⟨word, hlegal, hcount, ?_⟩
  have hneg (a : ℝ) : anglePhase (-a) = star (anglePhase a) := by
    rw [stateSketch_anglePhase_star, stateSketch_anglePhase_exp, Complex.ofReal_neg]
  dsimp only
  rw [hmatrix]
  cases inner <;> cases adjoint
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true, stateSketch_cpp_phase_diagonal]
  · rw [Matrix.submatrix_diagonal_equiv]
    rfl
  · rw [Matrix.submatrix_diagonal_equiv]
    rfl
  · simp only [nestedSampledSineLift, sampledSine_select_const_kronecker, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, one_mul, Matrix.submatrix_diagonal_equiv]
    rfl
  · simp only [Matrix.diagonal_conjTranspose, nestedSampledSineLift,
      sampledSine_select_const_kronecker, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, one_mul, Matrix.submatrix_diagonal_equiv,
      Matrix.diagonal_eq_diagonal_iff]
    intro x
    change (if x t then anglePhase (-f (x c)) else star (anglePhase (-f (x c)))) =
      star (if x t then anglePhase (f (x c)) else star (anglePhase (f (x c))))
    by_cases hx : x t <;> simp [hx, hneg]

end
end
end QuantumMachineLearning.Papers.MassiveData26
