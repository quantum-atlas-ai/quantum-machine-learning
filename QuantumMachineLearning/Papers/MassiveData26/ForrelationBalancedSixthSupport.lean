module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTask
import Mathlib.Tactic.FinCases

/-!

# Balanced degree-six support for the Walsh Forrelation law

Two distinct bit directions give three two-element blocks whose adjacent
Walsh submatrices are constant and positive.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel walshKernel_comm)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The normalized Walsh entry of two disjoint bit supports is positive. -/
private theorem hadamard_of_disjoint {n : ℕ} (u v : BitString n)
    (h : ∀ i, (u i && v i) = false) :
    forrelationHadamard n ((forrelationAddressEquiv n).symm u)
      ((forrelationAddressEquiv n).symm v) = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  simp only [forrelationHadamard, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    innerProductMatrix, walshKernel, h, Bool.false_eq_true, ite_false, Finset.prod_const_one, one_div]

/-- For every Walsh dimension at least four, there are two coordinates per
block with all four cross entries positive on each of the two links. -/
theorem forrelation_hadamard_balanced_sixth_support {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Fin 3 → Finset (Fin (2 ^ n)),
      (∀ j, (S j).card = 2) ∧
        ∀ (q : Fin 2) (u : Fin (2 ^ n)), u ∈ S q.castSucc →
          ∀ (v : Fin (2 ^ n)), v ∈ S q.succ →
            forrelationHadamard n u v = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  let p : Fin n := ⟨0, by omega⟩
  let r : Fin n := ⟨1, by omega⟩
  have hpr : p ≠ r := by
    intro he
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
  let zero : BitString n := fun _ => false
  let left : BitString n := fun i => decide (i = p)
  let right : BitString n := fun i => decide (i = r)
  have hleft : left ≠ zero := by
    intro he
    have hbit := congrFun he p
    simp [left, zero] at hbit
  have hright : right ≠ zero := by
    intro he
    have hbit := congrFun he r
    simp [right, zero] at hbit
  let label := (forrelationAddressEquiv n).symm
  have hleft' : label left ≠ label zero := label.injective.ne hleft
  have hright' : label right ≠ label zero := label.injective.ne hright
  have hdis (a : BitString n) (ha : a ∈ ({left, zero} : Finset (BitString n)))
      (b : BitString n) (hb : b ∈ ({right, zero} : Finset (BitString n))) :
      ∀ i, (a i && b i) = false := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · by_cases hi : i = p
      · simp [left, right, hi, hpr]
      · simp [left, hi]
    all_goals simp [zero]
  have hforward (u : Fin (2 ^ n)) (hu : u ∈ ({label left, label zero} : Finset (Fin (2 ^ n))))
      (v : Fin (2 ^ n)) (hv : v ∈ ({label right, label zero} : Finset (Fin (2 ^ n)))) :
      forrelationHadamard n u v = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      apply hadamard_of_disjoint <;> apply hdis <;> simp
  have hsymm (u v : Fin (2 ^ n)) : forrelationHadamard n u v = forrelationHadamard n v u := by
    simp only [forrelationHadamard, Matrix.submatrix_apply, innerProductMatrix]
    rw [walshKernel_comm]
  let S : Fin 3 → Finset (Fin (2 ^ n)) :=
    ![{label left, label zero}, {label right, label zero}, {label left, label zero}]
  refine ⟨S, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact Finset.card_pair hleft'
    · exact Finset.card_pair hright'
    · exact Finset.card_pair hleft'
  · intro q u hu v hv
    fin_cases q
    · exact hforward u hu v hv
    · rw [hsymm u v]
      exact hforward v hv u hu

end
end
end QuantumMachineLearning.Papers.MassiveData26
