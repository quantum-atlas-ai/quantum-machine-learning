module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryEdgeNormalized
public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryTreePrunedError
import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalSampleBound
import Mathlib.Tactic.Positivity

/-!
# Retained Pauli paths in the physical memory tree

The Pauli alternative uses the reference tree's adaptive instrument policy and
root memory. A path is retained precisely when each of its observed edges
passes the discrepancy threshold. The threshold is expressed in units of the
reference edge probability, as in (144) of Chen et al. and (G5) of Huang et al.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Foundations.PureStateMath (Reg)
open MemoryLearningTree (freshInput)
open scoped BigOperators Classical ComplexOrder

noncomputable section
public section

/-- Replaying a reference learning tree on the positive Pauli alternative
retains both its initial memory and its entire adaptive policy. -/
@[expose] def MemoryLearningTree.pauliAlternative {O : Type*} [Fintype O] {n m : ℕ}
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (a : NonidentityPauli n) : MemoryLearningTree O (2 ^ n) m :=
  { T with
    rho := Matrix.reindex e e (pauliAlternativeState a 1)
    rho_density := by
      have hpos := pauliAlternativeState_pos a 1 (by norm_num)
      refine ⟨by rw [Matrix.reindex_apply]; exact hpos.submatrix e.symm, ?_⟩
      calc
        _ = (pauliAlternativeState a 1).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp e.symm (fun i => pauliAlternativeState a 1 i i)
        _ = 1 := pauliAlternativeState_trace a 1 }

/-- The discrepancy caused by switching fresh input on one edge, evaluated
at the reference parent's retained state. -/
@[expose] def MemoryLearningTree.pauliEdgeGap {O : Type*} [Fintype O] {n m : ℕ}
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (a : NonidentityPauli n) (h : List O) (o : O) : ℝ :=
  ((T.instrument h).branch o (freshInput T.rho (T.state h)) -
    (T.instrument h).branch o (freshInput (T.pauliAlternative e a).rho (T.state h))).traceNorm

/-- Check each edge in a reversed transcript, evaluating instruments at
the original chronological prefix. -/
private def retainedReverse {O : Type*} (keep : List O → O → Prop) : List O → Prop
  | [] => True
  | o :: h => retainedReverse keep h ∧ keep h.reverse o

/-- A retained transcript passes its edge predicate at every step. -/
def retainedPath {O : Type*} (keep : List O → O → Prop) (h : List O) : Prop :=
  retainedReverse keep h.reverse

/-- The empty path vacuously passes the edge predicate. -/
theorem retainedPath_nil {O : Type*} (keep : List O → O → Prop) :
    retainedPath keep [] := by
  simp [retainedPath, retainedReverse]

/-- The actual final outcome extends the earlier retained-path condition. -/
theorem retainedPath_append_singleton {O : Type*} (keep : List O → O → Prop) (h : List O) (o : O) :
    retainedPath keep (h ++ [o]) ↔ retainedPath keep h ∧ keep h o := by
  simp [retainedPath, retainedReverse]

/-- A Pauli path is retained when its edge discrepancies are each at most
`α` times the corresponding reference branch mass. -/
@[expose] def MemoryLearningTree.pauliPathRetained {O : Type*} [Fintype O] {n m : ℕ}
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (a : NonidentityPauli n) (α : ℝ) : List O → Prop :=
  retainedPath (fun h o => T.pauliEdgeGap e a h o ≤ α * T.prefixMass (h ++ [o]))

/-- The contribution of the retained paths for any Pauli label obeys the
linear depth bound of the good-path hybrid argument. -/
theorem MemoryLearningTree.retained_pauli_path_gap_sum_le
    {O : Type*} [Fintype O] {n m : ℕ} (T : MemoryLearningTree O (2 ^ n) m)
    (e : Reg n ≃ Fin (2 ^ n)) (a : NonidentityPauli n) (α : ℝ) (hα : 0 ≤ α) (t : ℕ) :
    (∑ path : Fin t → O, if T.pauliPathRetained e a α (List.ofFn path) then
      (T.state (List.ofFn path) - (T.pauliAlternative e a).state (List.ofFn path)).traceNorm
      else 0) ≤ (t : ℝ) * α := by
  let keep (h : List O) (o : O) := T.pauliEdgeGap e a h o ≤ α * T.prefixMass (h ++ [o])
  exact T.sum_good_path_state_gap_le (T.pauliAlternative e a) rfl rfl
    (retainedPath keep) α hα
    (fun h o hg => ((retainedPath_append_singleton keep h o).mp hg).1)
    (fun h o hg => ((retainedPath_append_singleton keep h o).mp hg).2) t

/-- The size of the nonidentity Pauli family, expressed on the real scale. -/
theorem card_nonidentityPauli_real {n : ℕ} (hn : 0 < n) :
    (Fintype.card (NonidentityPauli n) : ℝ) = (4 : ℝ) ^ n - 1 := by
  have hnat : (1 : ℕ) < 4 ^ n := by
    have h4 : (4 : ℕ) ^ 1 ≤ 4 ^ n := pow_le_pow_right₀ (by decide) hn
    omega
  rw [card_nonidentityPauli, Nat.cast_sub hnat.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- The good-path hybrid bound averaged over the nonidentity Pauli family. -/
theorem MemoryLearningTree.retained_pauli_path_gap_avg_le
    {O : Type*} [Fintype O] {n m : ℕ} (hn : 0 < n)
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (α : ℝ) (hα : 0 ≤ α) (t : ℕ) :
    (∑ a : NonidentityPauli n, ∑ path : Fin t → O,
      if T.pauliPathRetained e a α (List.ofFn path) then
        (T.state (List.ofFn path) - (T.pauliAlternative e a).state (List.ofFn path)).traceNorm
      else 0) / ((4 : ℝ) ^ n - 1) ≤ (t : ℝ) * α := by
  have hnat : (1 : ℕ) < 4 ^ n := by
    have h4 : (4 : ℕ) ^ 1 ≤ 4 ^ n := pow_le_pow_right₀ (by decide) hn
    omega
  have hK : 0 < (4 : ℝ) ^ n - 1 := by
    apply sub_pos.mpr
    exact_mod_cast hnat
  apply (div_le_iff₀ hK).mpr
  calc
    _ ≤ ∑ _a : NonidentityPauli n, (t : ℝ) * α :=
      Finset.sum_le_sum fun a _ => T.retained_pauli_path_gap_sum_le e a α hα t
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_nonidentityPauli_real hn, mul_comm]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
