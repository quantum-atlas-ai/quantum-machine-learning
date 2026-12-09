module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryEdgeContraction
import Mathlib.Tactic.Ring

/-!
# Trace-norm accumulation on retained paths

The good outcomes at a parent prefix inherit the good-path condition.
On those outcomes the edge-gap budget is proportional to the reference
branch mass. Conservation of reference mass then gives the depth bound
in Appendix G, equation (G5).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree

open scoped BigOperators Classical

noncomputable section
public section

/-- For a common adaptive policy, if every retained edge has input discrepancy
at most `α` times its reference mass, the sum of leaf memory errors over
prefix-closed retained paths is at most `t * α`. -/
theorem sum_good_path_state_gap_le {O : Type*} [Fintype O] {d m : ℕ}
    (T U : MemoryLearningTree O d m) (hpolicy : T.instrument = U.instrument)
    (hinitial : T.initial = U.initial) (good : List O → Prop) (α : ℝ) (hα : 0 ≤ α)
    (hinherit : ∀ h o, good (h ++ [o]) → good h)
    (hedge : ∀ h o, good (h ++ [o]) →
      ((T.instrument h).branch o (freshInput T.rho (T.state h)) -
        (T.instrument h).branch o (freshInput U.rho (T.state h))).traceNorm ≤
        α * T.prefixMass (h ++ [o])) (t : ℕ) :
    (∑ path : Fin t → O, if good (List.ofFn path) then
      (T.state (List.ofFn path) - U.state (List.ofFn path)).traceNorm else 0) ≤ (t : ℝ) * α := by
  let f (h : List O) : ℝ := if good h then (T.state h - U.state h).traceNorm else 0
  have hstep (h : List O) : (∑ o : O, f (h ++ [o])) ≤ α * T.prefixMass h + f h := by
    by_cases hh : good h
    · let retained := Finset.univ.filter (fun o : O => good (h ++ [o]))
      let edge (o : O) :=
        ((T.instrument h).branch o (freshInput T.rho (T.state h)) -
          (T.instrument h).branch o (freshInput U.rho (T.state h))).traceNorm
      have hlocal : (∑ o ∈ retained, edge o) ≤ α * T.prefixMass h := by
        calc
          _ ≤ ∑ o ∈ retained, α * T.prefixMass (h ++ [o]) := by
            apply Finset.sum_le_sum
            intro o ho
            exact hedge h o (Finset.mem_filter.mp ho).2
          _ = α * ∑ o ∈ retained, T.prefixMass (h ++ [o]) := by rw [Finset.mul_sum]
          _ ≤ α * ∑ o : O, T.prefixMass (h ++ [o]) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ retained)
                (fun o _ _ => T.prefixMass_nonneg (h ++ [o]))) hα
          _ = _ := by rw [T.sum_prefixMass_append_singleton]
      calc
        _ = ∑ o ∈ retained, (T.state (h ++ [o]) - U.state (h ++ [o])).traceNorm := by
          simp only [retained, Finset.sum_filter, f]
        _ ≤ (∑ o ∈ retained, edge o) + (T.state h - U.state h).traceNorm :=
          T.sum_selected_child_state_gap_le U hpolicy h retained
        _ ≤ _ := by
          rw [show f h = (T.state h - U.state h).traceNorm from ite_eq_left hh]
          exact add_le_add hlocal le_rfl
    · have hc (o : O) : ¬ good (h ++ [o]) := fun ho => hh (hinherit h o ho)
      have hz : (∑ o : O, f (h ++ [o])) = 0 := by simp [f, hc]
      rw [hz, show f h = 0 from ite_eq_right hh, add_zero]
      exact mul_nonneg hα (T.prefixMass_nonneg h)
  have hnil : f [] = 0 := by
    simp [f, T.state_nil, U.state_nil, hinitial, Matrix.traceNorm_zero]
  change (∑ path : Fin t → O, f (List.ofFn path)) ≤ (t : ℝ) * α
  induction t with
  | zero =>
      rw [Fintype.sum_unique, List.ofFn_zero, hnil, Nat.cast_zero, zero_mul]
  | succ t ih =>
      rw [sum_paths_succ f t]
      calc
        _ ≤ ∑ path : Fin t → O, (α * T.prefixMass (List.ofFn path) + f (List.ofFn path)) :=
          Finset.sum_le_sum fun path _ => hstep (List.ofFn path)
        _ = α + ∑ path : Fin t → O, f (List.ofFn path) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [T.sum_prefixMass_at_depth, mul_one]
        _ ≤ α + (t : ℝ) * α := add_le_add le_rfl ih
        _ = _ := by push_cast; ring

end
end
end QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree
