module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryCompilation
public import Qatlib.Concepts.QsvtCore.QsVtMain.CPPPhaseCompiler

/-!
# A designated output bit for the compiled E.39 schedule

Coherently copy the terminal projective outcome into an output bit.
The literal Born event on that bit has the exact projective probability
proved for the work-qubit circuit.
-/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 4096

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QsVtMain (cppNot cppNot_unitary)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (phaseLiftWord phaseLiftWord_counts phaseLiftWord_evaluate
  phaseLiftWord_wellFormed)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- The leading bit is a designated output. The remaining data include
the reusable work bit of the compiled amplifier. -/
abbrev ForrelationOutputWorkspace (n k : ℕ) := Bool × ForrelationCompiledWorkspace n k

/-- Read only the designated output bit. -/
def forrelationOutputTrue (n k : ℕ) : Finset (ForrelationOutputWorkspace n k) :=
  {true} ×ˢ Finset.univ

private theorem cpp_flag_true_apply {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (ψ : QState I) (i : I) :
    ApplyGate (cppNot P) (TensorState (Ket false) ψ) (true, i) = ApplyGate P ψ i := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cppNot,
    tensorState_apply, Qatlib.Foundations.PureStateMath.Ket]

/-- A clean output bit copies the exact projective outcome probability
without a measurement of the workspace. -/
theorem forrelation_cpp_flag_probability {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (ψ : QState I) :
    MeasureProb (ApplyGate (cppNot P) (TensorState (Ket false) ψ)) ({true} ×ˢ Finset.univ) =
      ProjectiveBranchMass P true ψ := by
  simp only [MeasureProb, Finset.sum_product, Finset.sum_singleton, BornProb, cpp_flag_true_apply,
    ProjectiveBranchMass, ProjectiveBranch, ite_true]

/-- The accepting observable on the compiled workspace is an orthogonal projector. -/
theorem forrelation_compiled_accept_projector (n k : ℕ) :
    IsOrthogonalProjector (forrelationCompiledAccept n k) := by
  let P := rangeProjector (averageFrame (eventInputColumn (forrelationBinaryInput n k)))
  have hP : IsOrthogonalProjector P :=
    rangeProjector_isOrthogonalProjector (averageFrame_isIsometry (eventInputColumn_isometry _))
  let V := TensorGate P (1 : Matrix (Reg 1) _ ℂ)
  change IsOrthogonalProjector V
  constructor
  · change V * V = V
    dsimp only [V]
    rw [tensorGate_mul, show P * P = P from hP.1, Matrix.one_mul]
  · change Vᴴ = V
    dsimp only [V]
    rw [tensorGate_conjTranspose, show Pᴴ = P from hP.2, Matrix.conjTranspose_one]

/-- The source promise is decided on a designated output bit of a uniform
word, adding one terminal projector-controlled matrix instruction. -/
theorem forrelation_binary_output_word (n k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    ∃ word : List (AdjointStep (ForrelationOutputWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ 1 + forrelationCompiledGateBudget n k m ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := parallelOracle (forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o)))
        let probability := MeasureProb
          (ApplyGate (evaluate oracle word) (TensorState (Ket false) (forrelationCompiledInput n k)))
          (forrelationOutputTrue n k)
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨body, hw, hq, hg, hr⟩ := forrelation_binary_compiled_source_gap n k hη hη₁
  let lift := phaseLiftWord (parallelOracle (J := Bool)) body
  let flag := cppNot (forrelationCompiledAccept n k)
  have hflag := cppNot_unitary (forrelation_compiled_accept_projector n k)
  have hl := phaseLiftWord_wellFormed (parallelOracle (J := Bool)) (fun _ h => parallelOracle_unitary h) hw
  have hc := phaseLiftWord_counts (parallelOracle (J := Bool)) body
  refine ⟨.gate flag :: lift, WellFormedAdjointCircuit.gate_cons_iff _ _ |>.mpr ⟨hflag, hl⟩, ?_, ?_, ?_⟩
  · exact hc.1.trans hq
  · exact (Nat.add_le_add_right (hc.2.le.trans hg) 1).trans_eq (Nat.add_comm _ _)
  · intro o ho
    let O := forrelationWorkLift (parallelOracle (J := Bool) (forrelationBinaryOracle n k o))
    have he : evaluate (parallelOracle (J := Bool) O) lift = parallelOracle (evaluate O body) := by
      unfold lift
      exact phaseLiftWord_evaluate (parallelOracle (J := Bool)) parallel_select_one
        (fun _ _ => (parallel_select_mul _ _).symm) (fun A => (parallelOracle_adjoint A).symm) O body
    dsimp only
    rw [evaluate, instructionMatrix, applyGate_mul, he, parallelOracle_eq_kronecker]
    let probability := MeasureProb
      (ApplyGate flag (ApplyGate (TensorGate (1 : Matrix Bool Bool ℂ) (evaluate O body))
        (TensorState (Ket false) (forrelationCompiledInput n k)))) (forrelationOutputTrue n k)
    change (_ → probability ≤ η) ∧ (_ → 1 - η ≤ probability)
    have hp : probability = ProjectiveBranchMass (forrelationCompiledAccept n k) true
        (ApplyGate (evaluate O body) (forrelationCompiledInput n k)) := by
      dsimp only [probability]
      rw [applyGate_tensorGate, applyGate_one, forrelationOutputTrue, forrelation_cpp_flag_probability]
    rw [hp]
    exact hr o ho

end
end
end QuantumMachineLearning.Papers.MassiveData26
