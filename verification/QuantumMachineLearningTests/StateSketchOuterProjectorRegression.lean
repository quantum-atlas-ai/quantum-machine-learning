module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchComputationalFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.StateSketchOuterProjectorRegression

open Matrix
open QuantumMachineLearning.Papers.MassiveData26
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.Execution.WorkspaceCP (rangeProjector)
open Qatlib.Concepts.QsvtCore.QsVtMain (sourceAverageClean cppNot cppInstruction)
open Qatlib.Foundations.PureStateMath
open scoped Classical Kronecker

noncomputable section

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Inner(" n ")" => (Bool × (Bool × (Bool × Data(n))))
local notation "Workspace(" n ")" => (Bool × (Bool × (Bool × (Bool × (Bool × Data(n))))))

/-- Independently consume the full public unitary statement for the outer frame. -/
example (n : ℕ) (right : Bool) :
    stateSketchOuterFrameGate n right ∈ Matrix.unitaryGroup (Inner(n)) ℂ :=
  stateSketchOuterFrameGate_unitary n right

/-- Independently restate both outer source range projectors as conjugated basis tests. -/
example (n : ℕ) (right : Bool) :
    (if right then
      rangeProjector (sourceAverageClean
        (stateSketchSineRightFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ) * stateSketchUniformColumn n)
    else
      rangeProjector (sourceAverageClean
        (stateSketchSineLeftFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ))) =
      stateSketchOuterFrameGate n right * stateSketchOuterBasisProjector n right *
        (stateSketchOuterFrameGate n right)ᴴ :=
  stateSketch_outer_rangeProjector_basis n right

/-- Independently restate the outer CPP instruction in the computational basis. -/
example (n : ℕ) (right : Bool)
    (other : Matrix (Inner(n)) (Inner(n)) ℂ) :
    let A : Matrix (Workspace(n)) (Workspace(n)) ℂ :=
      TensorGate 1 (TensorGate 1 (stateSketchOuterFrameGate n right))
    (if right then cppInstruction 1
      (rangeProjector (sourceAverageClean
        (stateSketchSineRightFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ) * stateSketchUniformColumn n))
      other .projectorP
    else cppInstruction 1 other
      (rangeProjector (sourceAverageClean
        (stateSketchSineLeftFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ))) .projectorQ) =
    A * select (fun _ : Bool => cppNot (stateSketchOuterBasisProjector n right)) * Aᴴ :=
  stateSketch_outer_cpp_projector_basis n right other

end
end QuantumMachineLearningTests.StateSketchOuterProjectorRegression
