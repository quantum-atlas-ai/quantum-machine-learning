module

public import QuantumMachineLearning.Papers.InformationBounds21.SignReadoutTail
public import QuantumMachineLearning.Papers.InformationBounds21.SequentialBorn
import Mathlib.Tactic.Ring

/-!
# Sequential readout of multiple Pauli signs on the same copies

Appendix E.1(b) of arXiv:2101.02464v2 measures majority projectors in
sequence on a retained register. The probability of the all-correct
Born branch admits a bound in terms of the number of requested signs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint word_unitary)
open scoped BigOperators Classical ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- The projector for the requested majority sign on the retained copies. -/
def pauliSignBranch {n m : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ) (word : Fin n → Fin 4) :
    Matrix (Fin m → Reg n) (Fin m → Reg n) ℂ :=
  majorityProjector (signProjector (pauliWord word)) (decide (0 ≤ (trace (pauliWord word * ρ)).re))

private theorem pauliSignBranch_projection {n m : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (word : Fin n → Fin 4) :
    (pauliSignBranch (m := m) ρ word)ᴴ = pauliSignBranch ρ word ∧
      pauliSignBranch (m := m) ρ word * pauliSignBranch ρ word = pauliSignBranch ρ word := by
  have hu := word_unitary word
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
  have h := majorityProjector_word (m := m) (signProjector (pauliWord word))
    (signProjector_adjoint _ (word_adjoint word)) (signProjector_mul _ hu)
  exact ⟨h.1 _, by simp only [pauliSignBranch, h.2, ite_true]⟩

private theorem pauliSignBranch_complement {n m : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (word : Fin n → Fin 4) :
    1 - pauliSignBranch (m := m) ρ word =
      majorityProjector (signProjector (pauliWord word)) (!(decide (0 ≤ (trace (pauliWord word * ρ)).re))) := by
  have h := majorityProjector_sum (m := m) (signProjector (pauliWord word)) (signProjector_sum _)
  rw [Fintype.sum_bool] at h
  unfold pauliSignBranch
  cases hc : decide (0 ≤ (trace (pauliWord word * ρ)).re)
  · rw [Bool.not_false, ← h, add_sub_cancel_right]
  · rw [Bool.not_true, ← h, add_comm, add_sub_cancel_right]

/-- All the requested signs are correct with failure probability at most
8k exp(-m ε²/2). Every sign is read from the same m retained copies. -/
theorem sequential_pauli_sign_failure_le {n m k : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hm : 0 < m)
    (word : Fin k → Fin n → Fin 4) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ j, ε ≤ |(trace (pauliWord (word j) * ρ)).re|) :
    let steps := List.ofFn fun j => pauliSignBranch (m := m) ρ (word j)
    let density := copyTensor (m := m) fun _ => ρ
    let M := orderedProjectorProduct steps
    1 - (trace (M * density * Mᴴ)).re ≤ 8 * k * Real.exp (-(m : ℝ) * ε ^ 2 / 2) := by
  let steps := List.ofFn fun j => pauliSignBranch (m := m) ρ (word j)
  let density := copyTensor (m := m) fun _ => ρ
  have hstate : density.PosSemidef := copyTensor_pos _ (fun _ => hρ)
  have htrace : density.trace = 1 := by simp [density, copyTensor_trace, htr]
  have hstar P (hP : P ∈ steps) : Pᴴ = P := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hP
    exact (pauliSignBranch_projection (m := m) ρ (word j)).1
  have hid P (hP : P ∈ steps) : P * P = P := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hP
    exact (pauliSignBranch_projection (m := m) ρ (word j)).2
  have hb := sequential_born_loss_le steps density hstate htrace hstar hid
  have hsum : (steps.map fun P => (trace ((1 - P) * density)).re).sum ≤
      (k : ℝ) * (2 * Real.exp (-(m : ℝ) * ε ^ 2 / 2)) := by
    simp only [steps, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    calc
      _ ≤ ∑ _ : Fin k, 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 2) := by
        apply Finset.sum_le_sum
        intro j _
        rw [pauliSignBranch_complement]
        exact pauli_majority_wrong_sign_tail ρ hρ htr (word j) hm hε (hgap j)
      _ = _ := by simp
  calc
    _ ≤ _ := hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring

end
end
end QuantumMachineLearning.Papers.InformationBounds21
