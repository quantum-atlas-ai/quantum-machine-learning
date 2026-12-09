module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryTreePrunedError
public import QuantumMachineLearning.Papers.LearningExperiments21.MaskedLikelihood
import Mathlib.Tactic.Ring

/-!
# Pruned-path total variation

For Appendix G, the positive deficit on retained paths is bounded by the
trace norm of the leaf-memory difference. Rejected paths contribute at most
their reference probability times the number of rejecting alternatives.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree

open Qatlib.Papers.NoisyLearn26.MainResults (tvDist)
open scoped BigOperators Classical

noncomputable section
public section

/-- The retained memory gap and the rejected fraction bound the average of
any path contributions with the corresponding pointwise bounds. -/
theorem pruned_average_contribution_le
    {O A : Type*} [Fintype O] [Fintype A] [Nonempty A] {d m t : ℕ}
    (T : MemoryLearningTree O d m) (U : A → MemoryLearningTree O d m)
    (good : A → List O → Prop) (g b : ℝ)
    (hgood : ∀ a, (∑ path : Fin t → O, if good a (List.ofFn path) then
      (T.state (List.ofFn path) - (U a).state (List.ofFn path)).traceNorm else 0) ≤ g)
    (hbad : ∀ path : Fin t → O,
      ((Finset.univ.filter fun a => ¬ good a (List.ofFn path)).card : ℝ) ≤
        (Fintype.card A : ℝ) * b)
    (contribution : A → (Fin t → O) → ℝ)
    (hkeep : ∀ a path, good a (List.ofFn path) → contribution a path ≤
      (T.state (List.ofFn path) - (U a).state (List.ofFn path)).traceNorm)
    (hreject : ∀ a path, ¬ good a (List.ofFn path) →
      contribution a path ≤ (T.pathLaw t).prob path) :
    (∑ a, ∑ path, contribution a path) / (Fintype.card A : ℝ) ≤ g + b := by
  let p := T.pathLaw t
  let retained (a : A) (path : Fin t → O) : ℝ :=
    if good a (List.ofFn path) then
      (T.state (List.ofFn path) - (U a).state (List.ofFn path)).traceNorm else 0
  let rejected (a : A) (path : Fin t → O) : ℝ :=
    if ¬ good a (List.ofFn path) then p.prob path else 0
  have hpoint (a : A) (path : Fin t → O) :
      contribution a path ≤ retained a path + rejected a path := by
    by_cases hg : good a (List.ofFn path)
    · rw [show retained a path = _ from ite_eq_left hg,
        show rejected a path = 0 from ite_eq_right (fun hn => hn hg), add_zero]
      exact hkeep a path hg
    · rw [show retained a path = 0 from ite_eq_right hg,
        show rejected a path = p.prob path from ite_eq_left hg, zero_add]
      exact hreject a path hg
  have hcount : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hcount).mpr
  calc
    _ ≤ ∑ a, ∑ path : Fin t → O, (retained a path + rejected a path) := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.sum_le_sum fun path _ => hpoint a path
    _ = (∑ a, ∑ path : Fin t → O, retained a path) +
        (∑ path : Fin t → O, ∑ a, rejected a path) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ (Fintype.card A : ℝ) * g + (Fintype.card A : ℝ) * b := by
      apply add_le_add
      · calc
          _ ≤ ∑ _a : A, g := Finset.sum_le_sum fun a _ => hgood a
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · calc
          _ ≤ ∑ path : Fin t → O, ((Fintype.card A : ℝ) * b) * p.prob path := by
            apply Finset.sum_le_sum
            intro path _
            simp only [rejected, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hbad path) (p.nonneg path)
          _ = _ := by rw [← Finset.mul_sum, p.sum_one, mul_one]
    _ = _ := by ring

/-- The retained trace-norm bound and the pathwise rejected fraction add in the
average total variation of the actual transcript laws, as in (G6)–(G11). -/
theorem memory_tree_pruned_average_tv_le
    {O A : Type*} [Fintype O] [Fintype A] [Nonempty A] {d m t : ℕ}
    (T : MemoryLearningTree O d m) (U : A → MemoryLearningTree O d m)
    (good : A → List O → Prop) (g b : ℝ)
    (hgood : ∀ a, (∑ path : Fin t → O, if good a (List.ofFn path) then
      (T.state (List.ofFn path) - (U a).state (List.ofFn path)).traceNorm else 0) ≤ g)
    (hbad : ∀ path : Fin t → O,
      ((Finset.univ.filter fun a => ¬ good a (List.ofFn path)).card : ℝ) ≤
        (Fintype.card A : ℝ) * b) :
    (∑ a, tvDist (T.pathLaw t).prob ((U a).pathLaw t).prob) /
      (Fintype.card A : ℝ) ≤ g + b := by
  simp_rw [tvDist_eq_positive_deficit]
  refine T.pruned_average_contribution_le U good g b hgood hbad
    (fun a path => max 0 ((T.pathLaw t).prob path - ((U a).pathLaw t).prob path)) ?_ ?_
  · intro a path _
    let X := T.state (List.ofFn path) - (U a).state (List.ofFn path)
    refine max_le (Matrix.traceNorm_nonneg X) ?_
    change (T.pathLaw t).prob path - ((U a).pathLaw t).prob path ≤ X.traceNorm
    rw [T.pathLaw_prob, (U a).pathLaw_prob, ← Complex.sub_re, ← Matrix.trace_sub]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm X.trace).trans
      (Matrix.abs_trace_le_traceNorm X))
  · intro a path _
    exact max_le ((T.pathLaw t).nonneg path) (sub_le_self _ (((U a).pathLaw t).nonneg path))

end
end
end QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree
