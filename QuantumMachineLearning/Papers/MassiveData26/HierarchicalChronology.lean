module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Chronological order in a sequence of blocks

The product equivalence places each child block contiguously and preserves
the order of its coordinates.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26.ChronologicalBlocks

/-- The row-major index used to read chronological blocks. -/
public theorem index_val {d len : ℕ} (j : Fin d) (k : Fin len) :
    (finProdFinEquiv (j, k)).val = k.val + len * j.val := rfl

/-- Every position of an earlier child precedes every position of a later child. -/
public theorem index_lt_of_child_lt {d len : ℕ} {j j' : Fin d} (hj : j < j')
    (k k' : Fin len) : finProdFinEquiv (j, k) < finProdFinEquiv (j', k') := by
  change (finProdFinEquiv (j, k)).val < (finProdFinEquiv (j', k')).val
  rw [index_val, index_val]
  calc
    _ < len + len * j.val := Nat.add_lt_add_right k.isLt _
    _ = len * (j.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ len * j'.val := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
    _ ≤ _ := Nat.le_add_left _ _

/-- Inside one child, chronological order is precisely the local order. -/
public theorem index_lt_same_child_iff {d len : ℕ} (j : Fin d) (k k' : Fin len) :
    finProdFinEquiv (j, k) < finProdFinEquiv (j, k') ↔ k < k' := by
  change (finProdFinEquiv (j, k)).val < (finProdFinEquiv (j, k')).val ↔ k.val < k'.val
  rw [index_val, index_val]
  exact Nat.add_lt_add_iff_right

end QuantumMachineLearning.Papers.MassiveData26.ChronologicalBlocks
