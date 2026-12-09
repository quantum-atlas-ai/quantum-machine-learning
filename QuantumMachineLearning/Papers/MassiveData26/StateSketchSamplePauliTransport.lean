module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSamplePauliGates
public import Qatlib.Papers.ManyBodySim96.MainResults.WireTransport

/-!

# Transport of a sampled phase to the workspace

The address and native control wires can be selected inside a larger
register without changing the gate bound or the other wires.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth (knownWireGateMap)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist.avg)
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (GateCount)
open Qatlib.Papers.ManyBodySim96.MainResults
  (wireFill_self wireFiber wireFiber_ket wireFiber_smul wireProgram_fiber wireProgram_resources)

noncomputable section
@[expose] public section

/-- A sampled query acts on exactly the selected address and control wires.
This matrix identity applies to arbitrary states on the workspace. -/
theorem stateSketch_sampled_window_selected_wires {n M width : ℕ}
    (wires : Fin (n + 1) ↪ Fin width) (b : Fin (2 ^ n) → ℝ)
    (hash : SignCube (Fin (2 ^ n))) (time : ℝ) (record : Fin M → Fin (2 ^ n))
    (active : Bool) :
    ∃ word : List (ReflectionGate width), reflectionLegal word ∧
      GateCount (reflectionCompile word) ≤ M * (2 * n + 6) ∧
      reflectionProgramMatrix word = Matrix.diagonal (fun x : Reg width =>
        if x (wires (Fin.last n)) = active then
          Complex.exp ((FinDist.avg (fun j => stateSketchPhasePayoff n b hash time j
            (stateSketchAddressFromWires (fun i => x (wires i)))) record : ℂ) * Complex.I)
        else 1) := by
  obtain ⟨localWord, hlegal, hcount, hket⟩ :=
    stateSketch_sampled_window_controlled_phase_gates b hash time record active
  let word := localWord.map (knownWireGateMap wires)
  have hresources := wireProgram_resources wires localWord hlegal
  refine ⟨word, hresources.1, ?_, ?_⟩
  · rw [show GateCount (reflectionCompile word) = localWord.length from hresources.2.1,
      ← gateCount_reflectionCompile]
    exact hcount
  · let angle (x : Reg width) : ℂ :=
      if x (wires (Fin.last n)) = active then
        Complex.exp ((FinDist.avg (fun j => stateSketchPhasePayoff n b hash time j
          (stateSketchAddressFromWires (fun i => x (wires i)))) record : ℂ) * Complex.I)
      else 1
    change reflectionProgramMatrix word = Matrix.diagonal angle
    have hstate (x : Reg width) : ApplyGate (reflectionProgramMatrix word) (Ket x) =
        angle x • Ket x := by
      let z : Reg (n + 1) := fun i => x (wires i)
      have hfiber : wireFiber wires x (Ket z) = Ket x := by
        rw [wireFiber_ket]
        exact congrArg Ket (wireFill_self wires x)
      calc
        ApplyGate (reflectionProgramMatrix word) (Ket x) =
            wireFiber wires x (ApplyGate (reflectionProgramMatrix localWord) (Ket z)) := by
          rw [← run_reflectionCompile, ← run_reflectionCompile, ← hfiber]
          exact wireProgram_fiber wires x localWord hlegal _
        _ = angle x • Ket x := by
          rw [hket, wireFiber_smul, hfiber]
    apply Matrix.ext
    intro i j
    rw [← applyGate_eq_mulVec_ket (reflectionProgramMatrix word) j i, hstate j]
    by_cases h : i = j
    · subst j
      simp [Qatlib.Foundations.PureStateMath.Ket]
    · simp [Qatlib.Foundations.PureStateMath.Ket, h]


local notation "Workspace(" n ")" => (Bool × (Bool × (Bool × (Bool × (Bool × Fin (2 ^ n))))))

/-- The same count implements the actual signed nested CPP query on any
workspace layout that reads the selected native control and address wires. -/
theorem stateSketch_nested_sampled_query_selected_wires {n M width : ℕ}
    (wires : Fin (n + 1) ↪ Fin width) (layout : Reg width ≃ Workspace(n))
    (hcontrol : ∀ x, (layout x).2.2.2.2.1 = x (wires (Fin.last n)))
    (hdata : ∀ x, (layout x).2.2.2.2.2 = stateSketchAddressFromWires (fun i => x (wires i)))
    (b : Fin (2 ^ n) → ℝ) (hash : SignCube (Fin (2 ^ n))) (time : ℝ)
    (record : Fin M → Fin (2 ^ n)) (out inn second : Bool) (q : ℕ) :
    let U := nestedSampledSineLift (J := Bool) (sampledSineNestedIdealPrimitive (J := Bool)
      (fun u => FinDist.avg (fun j => stateSketchPhasePayoff n b hash time j u) record)
      out inn second q)
    ∃ word : List (ReflectionGate width), reflectionLegal word ∧
      GateCount (reflectionCompile word) ≤ M * (2 * n + 6) ∧
      reflectionProgramMatrix word = U.submatrix layout layout := by
  let avg (t : ℝ) (u : Fin (2 ^ n)) :=
    FinDist.avg (fun j => stateSketchPhasePayoff n b hash t j u) record
  obtain ⟨word, hlegal, hcount, hword⟩ :=
    stateSketch_sampled_window_selected_wires wires b hash (sampledSineNestedTime out second time)
      record (Bool.xor inn second)
  refine ⟨word, hlegal, hcount, ?_⟩
  have htime (u : Fin (2 ^ n)) :
      (if second then (if out then -avg time u else avg time u)
        else -(if out then -avg time u else avg time u)) =
      avg (sampledSineNestedTime out second time) u := by
    cases out <;> cases second <;>
      simp [avg, sampledSineNestedTime, stateSketchPhasePayoff, FinDist.avg,
        Finset.sum_neg_distrib, neg_div]
  change reflectionProgramMatrix word = (nestedSampledSineLift (J := Bool)
    (sampledSineNestedIdealPrimitive (J := Bool) (avg time) out inn second q)).submatrix layout layout
  rw [hword, sampledSineNestedIdealPrimitive_eq_signed, sampledSineIdealPrimitive_eq_singleControl]
  simp only [nestedSampledSineLift, sampledSineCPPLift, sampledSine_select_const_kronecker,
    sampledSineSingleControlPhase, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    one_mul, Matrix.submatrix_diagonal_equiv, Matrix.diagonal_eq_diagonal_iff]
  intro x
  simp only [Function.comp_apply, sampledSineSingleControlAngle, htime, hcontrol, hdata]
  split
  · simp [phase, avg, mul_comm]
  · simp

/-- Put the data on the first n wires and the five workspace flags on the
successive wires, with the native query flag adjacent to the data. -/
def stateSketchPhysicalWorkspaceLayout (n : ℕ) : Reg (n + 5) ≃ Workspace(n) :=
  let push {a : ℕ} {H : Type} (e : Reg a ≃ H) : Reg (a + 1) ≃ Bool × H :=
    (regSuccEquiv a).trans ((Equiv.prodCongr e (Equiv.refl Bool)).trans (Equiv.prodComm H Bool))
  push (push (push (push (push (forrelationAddressEquiv n).symm))))

private def stateSketchPhysicalQueryWires (n : ℕ) : Fin (n + 1) ↪ Fin (n + 5) :=
  Fin.castLEEmb (by omega)

/-- In the physical n+5 wire register, each scheduled primitive has a legal
implementation of at most M(2n+6) gates for its actual record and polarity. -/
theorem stateSketch_nested_sampled_query_gates {n M : ℕ}
    (b : Fin (2 ^ n) → ℝ) (hash : SignCube (Fin (2 ^ n))) (time : ℝ)
    (record : Fin M → Fin (2 ^ n)) (out inn second : Bool) (q : ℕ) :
    let layout := stateSketchPhysicalWorkspaceLayout n
    let U := nestedSampledSineLift (J := Bool) (sampledSineNestedIdealPrimitive (J := Bool)
      (fun u => FinDist.avg (fun j => stateSketchPhasePayoff n b hash time j u) record)
      out inn second q)
    ∃ word : List (ReflectionGate (n + 5)), reflectionLegal word ∧
      GateCount (reflectionCompile word) ≤ M * (2 * n + 6) ∧
      reflectionProgramMatrix word = U.submatrix layout layout :=
  stateSketch_nested_sampled_query_selected_wires (stateSketchPhysicalQueryWires n)
    (stateSketchPhysicalWorkspaceLayout n) (fun _ => rfl) (fun _ => rfl)
    b hash time record out inn second q

end
end
end QuantumMachineLearning.Papers.MassiveData26
