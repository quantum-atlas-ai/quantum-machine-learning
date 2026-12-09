module

public import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
public import Qatlib.Concepts.PauliClifford.PauliBasis
import Mathlib.Tactic.Ring

/-!
# Pauli averaging for a rectangular memory edge

The squared trace of a Choi matrix is the Pauli average of the
quadratic traces of the outputs of the corresponding rectangular map.
This is the matrix identity underlying the Pauli averaging in equations
(135)–(136) of arXiv:2111.05881v2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Operator Reg)
open Qatlib.Concepts.ChannelTheory.Stinespring (ChoiMatrix apply_eq_choiSum)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_resolution)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- Pauli entry completeness with an arbitrary numbering of the input basis.
The second pair is the transpose of the first pair in the surviving term. -/
theorem pauli_numbered_entry_resolution {n : ℕ} (e : Reg n ≃ Fin (2 ^ n))
    (x y : Fin (2 ^ n) × Fin (2 ^ n)) :
    (∑ a : Fin n → Fin 4, (1 / 2 : ℂ) ^ n *
      pauliWord a (e.symm x.1) (e.symm x.2) *
      pauliWord a (e.symm y.1) (e.symm y.2)) =
      if y = x.swap then 1 else 0 := by
  rw [word_resolution]
  have hfirst : e.symm y.1 = e.symm x.2 ↔ y.1 = x.2 :=
    ⟨fun h => e.symm.injective h, fun h => congrArg e.symm h⟩
  have hsecond : e.symm y.2 = e.symm x.1 ↔ y.2 = x.1 :=
    ⟨fun h => e.symm.injective h, fun h => congrArg e.symm h⟩
  by_cases h₁ : y.1 = x.2 <;> by_cases h₂ : y.2 = x.1
  · have h : y = x.swap := Prod.ext h₁ h₂
    rw [ite_eq_left (hfirst.mpr h₁), ite_eq_left (hsecond.mpr h₂), ite_eq_left h, mul_one]
  · have h : y ≠ x.swap := fun h => h₂ (congrArg Prod.snd h)
    rw [ite_eq_left (hfirst.mpr h₁), ite_eq_right (fun h => h₂ (hsecond.mp h)),
      ite_eq_right h, mul_zero]
  · have h : y ≠ x.swap := fun h => h₁ (congrArg Prod.fst h)
    rw [ite_eq_right (fun h => h₁ (hfirst.mp h)), ite_eq_right h, zero_mul]
  · have h : y ≠ x.swap := fun h => h₁ (congrArg Prod.fst h)
    rw [ite_eq_right (fun h => h₁ (hfirst.mp h)), ite_eq_right h, zero_mul]

/-- Contracting two linear Pauli-entry sums selects transposed indices. -/
private theorem pauli_contract_entry_sums {n : ℕ} (e : Reg n ≃ Fin (2 ^ n))
    (f g : Fin (2 ^ n) × Fin (2 ^ n) → ℂ) :
    let p (a : Fin n → Fin 4) (x : Fin (2 ^ n) × Fin (2 ^ n)) :=
      pauliWord a (e.symm x.1) (e.symm x.2)
    (∑ a : Fin n → Fin 4, (1 / 2 : ℂ) ^ n * (∑ x, p a x * f x) * (∑ y, p a y * g y)) =
      ∑ x, f x * g x.swap := by
  let p (a : Fin n → Fin 4) (x : Fin (2 ^ n) × Fin (2 ^ n)) :=
    pauliWord a (e.symm x.1) (e.symm x.2)
  change (∑ a : Fin n → Fin 4,
    (1 / 2 : ℂ) ^ n * (∑ x, p a x * f x) * (∑ y, p a y * g y)) = _
  calc
    _ = ∑ x, ∑ y, f x * g y * (∑ a : Fin n → Fin 4,
        (1 / 2 : ℂ) ^ n * p a x * p a y) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [show ∀ y, (∑ a : Fin n → Fin 4, (1 / 2 : ℂ) ^ n * p a x * p a y) =
        if y = x.swap then 1 else 0 from pauli_numbered_entry_resolution e x]
      rw [Finset.sum_eq_single x.swap]
      · rw [ite_eq_left rfl, mul_one]
      · intro y _ hy
        rw [ite_eq_right hy, mul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim

/-- The sum with weight `2⁻ⁿ` of the output quadratic traces over all
Pauli words equals the quadratic trace of the Choi matrix. -/
theorem choi_pauli_quadratic_trace {n E : ℕ} (e : Reg n ≃ Fin (2 ^ n))
    (T : Operator (2 ^ n) →ₗ[ℂ] Operator E) :
    let P (a : Fin n → Fin 4) := Matrix.reindex e e (pauliWord a)
    (∑ a : Fin n → Fin 4, (1 / 2 : ℂ) ^ n * (T (P a) * T (P a)).trace) =
      (ChoiMatrix T * ChoiMatrix T).trace := by
  let p (a : Fin n → Fin 4) (x : Fin (2 ^ n) × Fin (2 ^ n)) :=
    pauliWord a (e.symm x.1) (e.symm x.2)
  let P (a : Fin n → Fin 4) := Matrix.reindex e e (pauliWord a)
  let J := ChoiMatrix T
  have hentry (a : Fin n → Fin 4) (u v : Fin E) :
      T (P a) u v = ∑ x, p a x * J (x.1, u) (x.2, v) := by
    simpa only [P, p, J, Matrix.reindex_apply, Matrix.submatrix_apply, Fintype.sum_prod_type] using
      apply_eq_choiSum T (P a) u v
  change (∑ a : Fin n → Fin 4, (1 / 2 : ℂ) ^ n * (T (P a) * T (P a)).trace) = (J * J).trace
  calc
    _ = ∑ u : Fin E, ∑ v : Fin E, ∑ a : Fin n → Fin 4,
        (1 / 2 : ℂ) ^ n * T (P a) u v * T (P a) v u := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ u : Fin E, ∑ v : Fin E, ∑ x : Fin (2 ^ n) × Fin (2 ^ n),
        J (x.1, u) (x.2, v) * J (x.2, v) (x.1, u) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      simp only [hentry]
      exact pauli_contract_entry_sums e (fun x => J (x.1, u) (x.2, v))
        (fun y => J (y.1, v) (y.2, u))
    _ = ∑ i : Fin (2 ^ n), ∑ u : Fin E, ∑ j : Fin (2 ^ n), ∑ v : Fin E,
        J (i, u) (j, v) * J (j, v) (i, u) := by
      simp only [Fintype.sum_prod_type]
      conv_lhs =>
        enter [2, u]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
