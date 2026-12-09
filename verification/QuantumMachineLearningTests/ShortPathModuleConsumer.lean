module

import QuantumMachineLearning.ShortPath.Completion

/-! Check definition unfolding from an ordinary module. -/

set_option autoImplicit false
set_option warningAsError true

open ShortPath
open scoped BigOperators

/-- Unfold the edge-splitting predicate through the completion module. -/
private theorem splits_unfold {n : ℕ} (a : Finset (Fin n)) (e : Edge n) :
    splits a e ↔ ∃ u ∈ a, u ∈ e.val ∧ ∃ v ∉ a, v ∈ e.val := Iff.rfl
