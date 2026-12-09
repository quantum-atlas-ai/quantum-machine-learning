module

public import QuantumMachineLearning.Papers.MassiveData26.ThresholdApproximation
public import Qatlib.Concepts.ChannelTheory.Naimark.ProjectionControl
public import Qatlib.Concepts.QsvtCore.QueryLowerBound.SubroutineExpansion
import Mathlib.Tactic.Linarith

/-!

# Coherent amplification of a circuit's acceptance event

The controlled-reflection circuit block encodes the event projector.
Conjugating it by the tested circuit gives a scalar signal equal to the
event's Born probability on the original basis input. Compiling the
threshold and expanding its signal calls yields one adjoint-query word.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.ChannelTheory.Naimark.ProjectionControl
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound (substituteAdjointCircuit substitute_adjoint_evaluate_cost)
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I]

private def eventProjection (S : Finset I) : Matrix I I ℂ :=
  diagonal fun i => if i ∈ S then 1 else 0

omit [Fintype I] in
private theorem eventProjection_adjoint (S : Finset I) : (eventProjection S)ᴴ = eventProjection S := by
  simp [eventProjection, Matrix.diagonal_conjTranspose]

private theorem eventProjection_square (S : Finset I) : eventProjection S * eventProjection S =
    eventProjection S := by
  rw [eventProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Apply the tested circuit on both branches of the event ancilla. -/
def eventTestOracle (U : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  fromBlocks U 0 0 U

private theorem eventTestOracle_unitary {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    eventTestOracle U ∈ Matrix.unitaryGroup (I ⊕ I) ℂ := by
  have he := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose] at he
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp [eventTestOracle, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, he]

private def eventSignal (U : Matrix I I ℂ) (S : Finset I) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  (eventTestOracle U)ᴴ * program (eventProjection S) * eventTestOracle U

/-- Embed the scalar input at the tested basis state and event ancilla zero. -/
def eventSignalFrame (i : I) : Matrix (I ⊕ I) (Fin 1) ℂ :=
  Matrix.of fun j _ => if j = Sum.inl i then 1 else 0

private theorem eventSignalFrame_isometry (i : I) : IsIsometry (eventSignalFrame i) := by
  unfold IsIsometry
  ext l r
  fin_cases l
  fin_cases r
  simp [eventSignalFrame, Matrix.conjTranspose_apply, Matrix.mul_apply]

private theorem eventSignalFrame_compress (i : I) (W : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    compress (eventSignalFrame i) W (eventSignalFrame i) =
      W (Sum.inl i) (Sum.inl i) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext l r
  fin_cases l
  fin_cases r
  simp [compress, eventSignalFrame, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_ite, ite_mul]

private theorem eventProjection_signal_entry (U : Matrix I I ℂ) (S : Finset I) (i : I) :
    (Uᴴ * eventProjection S * U) i i = (MeasureProb (ApplyGate U (Ket i)) S : ℂ) := by
  rw [Matrix.mul_apply, MeasureProb, Complex.ofReal_sum]
  have hS : (Finset.univ.filter (fun j => j ∈ S)) = S := by simp
  conv_rhs => rw [← hS, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [eventProjection, Matrix.mul_diagonal, Matrix.conjTranspose_apply, BornProb,
    applyGate_eq_mulVec_ket, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  by_cases hj : j ∈ S <;> simp [hj]

private theorem eventSignal_encoding (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (S : Finset I) (i : I) :
    ProjectedUnitaryEncoding ((MeasureProb (ApplyGate U (Ket i)) S : ℂ) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ)) (eventSignal U S) (eventSignalFrame i) (eventSignalFrame i) := by
  have hU' := eventTestOracle_unitary hU
  have hs := program_unitary (eventProjection S) (eventProjection_adjoint S) (eventProjection_square S)
  refine ⟨mul_mem (mul_mem (adjoint_unitary hU') hs) hU',
    eventSignalFrame_isometry i, eventSignalFrame_isometry i, ?_⟩
  rw [eventSignalFrame_compress]
  congr 1
  unfold eventSignal eventTestOracle
  rw [program_blocks]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  exact eventProjection_signal_entry U S i

private theorem eventSignal_adjoint (U : Matrix I I ℂ) (S : Finset I) :
    (eventSignal U S)ᴴ = eventSignal U S := by
  have hp : (program (eventProjection S))ᴴ = program (eventProjection S) := by
    rw [program_blocks]
    simp [Matrix.fromBlocks_conjTranspose, eventProjection_adjoint]
  simp [eventSignal, Matrix.conjTranspose_mul, hp, Matrix.mul_assoc]

private def eventSignalWord (S : Finset I) : List (AdjointStep (Bool × (I ⊕ I))) :=
  [.backward, .gate (parallelOracle (program (eventProjection S))), .forward]

private theorem eventSignalWord_eval (U : Matrix I I ℂ) (S : Finset I) :
    evaluate (parallelOracle (eventTestOracle U)) (eventSignalWord S) =
      parallelOracle (eventSignal U S)ᴴ := by
  rw [eventSignal_adjoint]
  simp only [eventSignalWord, evaluate, instructionMatrix, Matrix.mul_one]
  rw [parallelOracle_adjoint]
  simp only [eventSignal, parallelOracle, parallel_select_mul, Matrix.mul_assoc]

private theorem eventSignalWord_wellFormed (S : Finset I) :
    WellFormedAdjointCircuit (eventSignalWord (I := I) S) := by
  intro V hV
  have he : V = parallelOracle (program (eventProjection S)) := by
    simpa [eventSignalWord] using hV
  rw [he]
  exact parallelOracle_unitary (program_unitary _ (eventProjection_adjoint S) (eventProjection_square S))

/-- On a fixed basis input, an event with probability at most (1/6) or
at least (5/6) can be read with error at most η using a single coherent
word. Each signal call uses one original circuit and one adjoint call.
The counts treat the event's controlled reflection as a fixed matrix gate. -/
theorem coherent_event_threshold {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3)
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (S : Finset I) (i : I) :
    let x := MeasureProb (ApplyGate U (Ket i)) S
    ∃ word : List (AdjointStep (Bool × (I ⊕ I))),
      WellFormedAdjointCircuit word ∧
      (adjointQueryCount word : ℝ) ≤ 2 * (144 * Real.log (6 / η) + 6) ∧
      adjointGateCount word = adjointQueryCount word + 1 ∧
      let probability := postselectionProbability (evaluate (parallelOracle (eventTestOracle U)) word)
        (averageFrame (eventSignalFrame i)) (averageFrame (eventSignalFrame i)) (Ket (0 : Fin 1))
      (x ≤ 1 / 6 → probability ≤ η) ∧ (5 / 6 ≤ x → 1 - η ≤ probability) := by
  let x := MeasureProb (ApplyGate U (Ket i)) S
  have hx0 : 0 ≤ x := measureProb_nonneg _ _
  have hx1 : x ≤ 1 := by
    have hn := normalized_applyGate hU (normalized_ket i)
    calc
      _ ≤ MeasureProb (ApplyGate U (Ket i)) Finset.univ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => bornProb_nonneg _ _)
      _ = 1 := measureProb_univ hn
  obtain ⟨outer, hwf, hcost, hgate, hprob⟩ := forrelation_threshold_scalar_readout
    (eventSignal_encoding U hU S i) ⟨hx0, hx1⟩ hη hη₁
  let body := eventSignalWord (I := I) S
  let oracle := parallelOracle (J := Bool) (eventTestOracle U)
  let word := substituteAdjointCircuit body outer
  have hsub := substitute_adjoint_evaluate_cost oracle body outer
  have hq : adjointQueryCount word = adjointQueryCount outer * 2 := hsub.2.1
  have hg : adjointGateCount word = adjointGateCount outer + adjointQueryCount outer * 1 :=
    hsub.2.2.1
  have he : evaluate oracle word = evaluate (parallelOracle (eventSignal U S)ᴴ) outer :=
    hsub.1.trans (congrArg (fun V => evaluate V outer) (eventSignalWord_eval U S))
  refine ⟨word, hsub.2.2.2 (eventSignalWord_wellFormed S) hwf, ?_, ?_, ?_⟩
  · rw [hq]
    push_cast
    linarith
  · rw [hg, hgate, hq]
    omega
  · dsimp only
    rw [show evaluate (parallelOracle (eventTestOracle U)) word =
      evaluate (parallelOracle (eventSignal U S)ᴴ) outer from he]
    exact ⟨fun hlo => hprob.1 (by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hlo)]),
      fun hhi => hprob.2 (by nlinarith [sq_nonneg (x - 5 / 6)])⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
