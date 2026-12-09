module

public import QuantumMachineLearning.Papers.MassiveData26.ThresholdApproximation
import Mathlib.Tactic.FinCases

/-!

# Uniform coherent amplification at the acceptance thresholds of E.39

Compress the tested circuit from its input basis state into the accepting
coordinate subspace. The squared singular value of that column is the
original Born probability. The fixed QSVT phases therefore work at the
source's thresholds of one third and two thirds.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The one-column frame of the tested input, in the original register. -/
def eventInputColumn (i : I) : Matrix I (Fin 1) ℂ :=
  Matrix.of fun j _ => if j = i then 1 else 0

/-- Embed each accepted basis state in the original output register. -/
def eventAcceptedColumns (S : Finset I) : Matrix I S ℂ :=
  Matrix.of fun j a => if j = a.val then 1 else 0

/-- The basis input column has unit norm. -/
theorem eventInputColumn_isometry (i : I) : IsIsometry (eventInputColumn i) := by
  unfold IsIsometry
  ext a b
  fin_cases a
  fin_cases b
  simp [eventInputColumn, Matrix.conjTranspose_apply, Matrix.mul_apply]

/-- The accepted basis columns are orthonormal, including for an empty event. -/
theorem eventAcceptedColumns_isometry (S : Finset I) : IsIsometry (eventAcceptedColumns S) := by
  unfold IsIsometry
  ext a b
  by_cases h : a = b
  · subst b
    simp [eventAcceptedColumns, Matrix.conjTranspose_apply, Matrix.mul_apply]
  · simp [eventAcceptedColumns, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_ite, h, Ne.symm h]

/-- The accepting compression keeps precisely the selected entries of the input column. -/
private theorem event_compress_entry (U : Matrix I I ℂ) (S : Finset I) (i : I)
    (a : S) (b : Fin 1) :
    compress (eventAcceptedColumns S) U (eventInputColumn i) a b = U a.val i := by
  simp [compress, eventAcceptedColumns, eventInputColumn, Matrix.conjTranspose_apply,
    Matrix.mul_apply, ite_mul, mul_ite]

/-- The Gram scalar is the original circuit's acceptance probability. -/
theorem event_compress_gram (U : Matrix I I ℂ) (S : Finset I) (i : I) :
    let A := compress (eventAcceptedColumns S) U (eventInputColumn i)
    Aᴴ * A = (MeasureProb (ApplyGate U (Ket i)) S : ℂ) • 1 := by
  dsimp only
  ext a b
  fin_cases a
  fin_cases b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, event_compress_entry,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [MeasureProb, Complex.ofReal_sum, Finset.univ_eq_attach]
  calc
    _ = ∑ j ∈ S, star (U j i) * U j i :=
      Finset.sum_attach S (fun j => star (U j i) * U j i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [BornProb, applyGate_eq_mulVec_ket, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      rfl

/-- A single word amplifies the accepting event of every tested unitary.
It needs one extra qubit, and it counts calls to the tested circuit and
its adjoint together. The two implications use E.39's original acceptance bands. -/
theorem coherent_event_amplitude_threshold {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3)
    (S : Finset I) (i : I) :
    ∃ word : List (AdjointStep (Bool × I)),
      WellFormedAdjointCircuit word ∧
      (adjointQueryCount word : ℝ) ≤ 144 * Real.log (6 / η) + 6 ∧
      adjointGateCount word = adjointQueryCount word + 1 ∧
      ∀ U : Matrix I I ℂ, U ∈ Matrix.unitaryGroup I ℂ →
        let p := MeasureProb (ApplyGate U (Ket i)) S
        let probability := postselectionProbability (evaluate (parallelOracle Uᴴ) word)
          (averageFrame (eventInputColumn i)) (averageFrame (eventInputColumn i)) (Ket (0 : Fin 1))
        (p ≤ 1 / 3 → probability ≤ η) ∧ (2 / 3 ≤ p → 1 - η ≤ probability) := by
  have hL := eventAcceptedColumns_isometry S
  have hR := eventInputColumn_isometry i
  obtain ⟨word, hwf, hcost, hgate, hread⟩ :=
    forrelation_threshold_uniform_column_readout hL hR hη hη₁
  refine ⟨word, hwf, hcost, hgate, ?_⟩
  intro U hU
  let p := MeasureProb (ApplyGate U (Ket i)) S
  have hp : p ∈ Set.Icc 0 1 := by
    refine ⟨measureProb_nonneg _ _, ?_⟩
    calc
      p ≤ MeasureProb (ApplyGate U (Ket i)) Finset.univ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => bornProb_nonneg _ _)
      _ = 1 := measureProb_univ (normalized_applyGate hU (normalized_ket i))
  exact hread ⟨hU, hL, hR, rfl⟩ (event_compress_gram U S i) hp

end
end
end QuantumMachineLearning.Papers.MassiveData26
