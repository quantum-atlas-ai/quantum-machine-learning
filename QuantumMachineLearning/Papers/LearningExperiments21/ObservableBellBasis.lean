module

public import QuantumMachineLearning.Papers.LearningExperiments21.ObservableMagnitude
public import Qatlib.Concepts.PauliClifford.PauliBasis

/-!
# The same Pauli observable in the conventional and Bell models

The paired Bell measurement uses finite two-element register indices. The
conventional hard states use the locked Boolean-register Pauli basis. This
reindexing identifies the observables and preserves each expectation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Foundations.PureStateMath (Reg boolEquivFin2)
open QuantumMachineLearning.Papers.InformationBounds21
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-- Coordinatewise passage from the Bell experiment's finite indices to Boolean labels. -/
def bellRegisterToBool (n : ℕ) : BellRegister n ≃ Reg n :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivFin2.symm

private theorem bellPauli_eq_bool (a : Fin 4) (i j : Fin 2) :
    bellPauli a i j = Qatlib.Concepts.GateVocabulary.GateVocab.pauliBool a
      (boolEquivFin2.symm i) (boolEquivFin2.symm j) := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl

private theorem bellPauliWord_eq_bool {n : ℕ} (a : Fin n → Fin 4) :
    pauliWord a = (Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord a).submatrix
      (bellRegisterToBool n) (bellRegisterToBool n) := by
  ext i j
  apply Finset.prod_congr rfl
  intro k _
  exact bellPauli_eq_bool (a k) (i k) (j k)

/-- The Bell measurement reindexed to the same Boolean states used in the hard family. -/
abbrev reindexForBell {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (BellRegister n) (BellRegister n) ℂ :=
  ρ.submatrix (bellRegisterToBool n) (bellRegisterToBool n)

theorem reindexForBell_trace {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ) :
    (reindexForBell ρ).trace = ρ.trace := by
  unfold reindexForBell Matrix.trace
  exact Equiv.sum_comp (bellRegisterToBool n) (fun i => ρ i i)

theorem reindexForBell_pauli_trace {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (a : Fin n → Fin 4) :
    (pauliWord a * reindexForBell ρ).trace =
      (Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord a * ρ).trace := by
  rw [bellPauliWord_eq_bool]
  change ((Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord a).submatrix
    (bellRegisterToBool n) (bellRegisterToBool n) *
      ρ.submatrix (bellRegisterToBool n) (bellRegisterToBool n)).trace = _
  rw [Matrix.submatrix_mul_equiv]
  exact reindexForBell_trace _

/-- The quantum upper bound of Appendix D.2 on the same states and observables as the
conventional model. One Bell record is made without access to the eventual Pauli label. -/
theorem bellObservableMagnitude_bool_quarter_tail {n : ℕ}
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (a : Fin n → Fin 4) :
    (bellWordLaw (reindexForBell ρ) (hρ.submatrix (bellRegisterToBool n))
      ((reindexForBell_trace ρ).trans htrace)).probEvent
      (fun record : Fin 5120 → (Fin n → Bool × Bool) =>
        (1 : ℝ) / 4 ≤ abs (Real.sqrt (max 0 (empiricalScore (bellWordScore a) record)) -
          abs (Matrix.trace (Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord a * ρ)).re)) ≤
      1 / 5 := by
  rw [← reindexForBell_pauli_trace ρ a]
  exact bellObservableMagnitude_quarter_tail _ _ _ a

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
