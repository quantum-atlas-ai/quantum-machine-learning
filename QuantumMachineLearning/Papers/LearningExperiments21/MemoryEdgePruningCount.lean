module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryPauliRetainedPaths
public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryTreePrunedTV
import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalSampleBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting exceptional Pauli edges

The trace-norm second moment controls the number of labels above the
threshold used in Appendix G. Strict exceedance leaves a zero-mass
reference edge with no exceptional labels.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.NoisyLearn26.MainResults (tvDist)
open MemoryLearningTree (freshInput freshEdgeMap freshEdgeMap_apply)
open scoped BigOperators Classical ComplexOrder

noncomputable section
public section

/-- A second moment at most `δ³ r²` bounds the number of discrepancies
strictly above `δ r / √K` by `δ K`. This includes a vanishing reference mass. -/
theorem card_large_memory_gap_le {A : Type*} [Fintype A] (gap : A → ℝ)
    {K δ r : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hsum : (∑ a, (gap a) ^ 2) ≤ δ ^ 3 * r ^ 2) :
    ((Finset.univ.filter fun a => δ * r / Real.sqrt K < gap a).card : ℝ) ≤ δ * K := by
  let θ := δ * r / Real.sqrt K
  let bad := Finset.univ.filter fun a => θ < gap a
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  change (bad.card : ℝ) ≤ δ * K
  by_cases hz : r = 0
  · have hall (a : A) : gap a = 0 := by
      have hsingle : gap a ^ 2 ≤ ∑ b, gap b ^ 2 :=
        Finset.single_le_sum (fun b _ => sq_nonneg (gap b)) (Finset.mem_univ a)
      have hzero : gap a ^ 2 ≤ 0 := by
        simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hsingle.trans hsum
      nlinarith [sq_nonneg (gap a)]
    have hempty : bad = ∅ := by
      ext a
      simp [bad, hall, not_lt.mpr hθ]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hδ.le hK.le
  · have hlocal : (bad.card : ℝ) * θ ^ 2 ≤ δ ^ 3 * r ^ 2 := by
      calc
        _ = ∑ _a ∈ bad, θ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ bad, (gap a) ^ 2 := by
          apply Finset.sum_le_sum
          intro a ha
          exact pow_le_pow_left₀ hθ (Finset.mem_filter.mp ha).2.le 2
        _ ≤ ∑ a, (gap a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) (fun a _ _ => sq_nonneg _)
        _ ≤ _ := hsum
    have hθ₂ : θ ^ 2 * K = δ ^ 2 * r ^ 2 := by
      simp only [θ, div_pow, mul_pow, Real.sq_sqrt hK.le]
      exact div_mul_cancel₀ _ hK.ne'
    have hcancel : (bad.card : ℝ) * (δ ^ 2 * r ^ 2) ≤ (δ * K) * (δ ^ 2 * r ^ 2) := by
      calc
        _ = ((bad.card : ℝ) * θ ^ 2) * K := by rw [mul_assoc, hθ₂]
        _ ≤ (δ ^ 3 * r ^ 2) * K := mul_le_mul_of_nonneg_right hlocal hK.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right hcancel (mul_pos (pow_pos hδ _) (pow_pos (lt_of_le_of_ne hr (Ne.symm hz)) _))

/-- The trace scale in the edge moment is the reference child probability
times the fresh register dimension. -/
theorem MemoryLearningTree.null_edge_trace {O : Type*} [Fintype O] {n m : ℕ}
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (hnull : T.rho = Matrix.reindex e e (pauliNullState n)) (h : List O) (o : O) :
    (Matrix.trace ((T.instrument h).branch o (freshInput 1 (T.state h)))).re =
      (2 : ℝ) ^ n * T.prefixMass (h ++ [o]) := by
  let B := freshEdgeMap (T.instrument h) o (T.state h)
  have hI : Matrix.reindex e e (1 : Matrix (Reg n) (Reg n) ℂ) = 1 :=
    map_one (Matrix.reindexRingEquiv ℂ e)
  have hρ : T.rho = ((2 : ℂ) ^ n)⁻¹ • 1 := by
    let R := Matrix.reindexLinearEquiv ℂ ℂ e e
    rw [hnull, pauliNullState]
    change R (((2 : ℂ) ^ n)⁻¹ • 1) = _
    rw [map_smul]
    exact congrArg (((2 : ℂ) ^ n)⁻¹ • ·) hI
  have hc : ((2 : ℂ) ^ n)⁻¹ = (↑(((2 : ℝ) ^ n)⁻¹) : ℂ) := by
    push_cast
    rfl
  have hprob : T.prefixMass (h ++ [o]) = ((2 : ℝ) ^ n)⁻¹ * (Matrix.trace (B 1)).re := by
    rw [prefixMass, state_append_singleton, hρ, ← freshEdgeMap_apply]
    change (Matrix.trace (B (((2 : ℂ) ^ n)⁻¹ • 1))).re = _
    rw [map_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [← freshEdgeMap_apply]
  change (Matrix.trace (B 1)).re = _
  rw [hprob, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- For the actual learning-tree edge, the number of labels whose gap exceeds
the Appendix G threshold is at most `δ (4^n - 1)`, where `δ³ = m / 2^n`. -/
theorem MemoryLearningTree.pauli_bad_edge_count_le
    {O : Type*} [Fintype O] {n m : ℕ} (hn : 0 < n)
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (hnull : T.rho = Matrix.reindex e e (pauliNullState n)) {δ : ℝ} (hδ : 0 < δ)
    (hscale : δ ^ 3 = (m : ℝ) / (2 : ℝ) ^ n) (h : List O) (o : O) :
    ((Finset.univ.filter fun a : NonidentityPauli n =>
      (δ * (2 : ℝ) ^ n / Real.sqrt ((4 : ℝ) ^ n - 1)) * T.prefixMass (h ++ [o]) <
        T.pauliEdgeGap e a h o).card : ℝ) ≤ δ * ((4 : ℝ) ^ n - 1) := by
  let K := (4 : ℝ) ^ n - 1
  let r := (Matrix.trace ((T.instrument h).branch o (freshInput 1 (T.state h)))).re
  let gap (a : NonidentityPauli n) := T.pauliEdgeGap e a h o
  have hK : 0 < K := by
    have h4 : (4 : ℝ) ^ 1 ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
    dsimp only [K]
    norm_num at h4
    linarith
  have hr_eq : r = (2 : ℝ) ^ n * T.prefixMass (h ++ [o]) := T.null_edge_trace e hnull h o
  have hr : 0 ≤ r := by rw [hr_eq]; exact mul_nonneg (by positivity) (T.prefixMass_nonneg _)
  have hsymm (a : NonidentityPauli n) :
      gap a = ((T.instrument h).branch o
        (freshInput (Matrix.reindex e e (pauliAlternativeState a 1)) (T.state h)) -
        (T.instrument h).branch o
          (freshInput (Matrix.reindex e e (pauliNullState n)) (T.state h))).traceNorm := by
    simp only [gap, pauliEdgeGap, pauliAlternative, hnull]
    rw [← Matrix.traceNorm_neg]
    simp only [neg_sub]
  have hm := memory_edge_normalized_pauli_mismatch hn e (T.instrument h) o (T.state h)
    (T.state_posSemidef h)
  dsimp only at hm
  have hm' : (∑ a, (gap a) ^ 2) / K ≤ (m : ℝ) / ((2 : ℝ) ^ n * K) * r ^ 2 := by
    simp_rw [hsymm]
    exact hm
  have hsum : (∑ a, (gap a) ^ 2) ≤ δ ^ 3 * r ^ 2 := by
    calc
      _ ≤ ((m : ℝ) / ((2 : ℝ) ^ n * K) * r ^ 2) * K := (div_le_iff₀ hK).mp hm'
      _ = ((m : ℝ) / (2 : ℝ) ^ n * r ^ 2) * (K⁻¹ * K) := by
        simp only [div_eq_mul_inv, _root_.mul_inv_rev]
        ring
      _ = _ := by rw [inv_mul_cancel₀ hK.ne', mul_one, hscale]
  have hthreshold : δ * r / Real.sqrt K =
      (δ * (2 : ℝ) ^ n / Real.sqrt K) * T.prefixMass (h ++ [o]) := by
    rw [hr_eq]
    ring
  have hc := card_large_memory_gap_le gap hK hδ hr hsum
  rw [hthreshold] at hc
  exact hc

/-- The bad labels of a finite path are contained in the union of the bad
labels of its edges. The bound counts each edge at its actual prefix. -/
theorem card_not_retained_path_le {A O : Type*} [Fintype A]
    (keep : A → List O → O → Prop) (b : ℝ)
    (hedge : ∀ h o, ((Finset.univ.filter fun a => ¬ keep a h o).card : ℝ) ≤ b)
    (path : List O) :
    ((Finset.univ.filter fun a => ¬ retainedPath (keep a) path).card : ℝ) ≤ path.length * b := by
  induction path using List.reverseRecOn with
  | nil => simp [retainedPath_nil]
  | append_singleton h o ih =>
    let old := Finset.univ.filter fun a => ¬ retainedPath (keep a) h
    let edge := Finset.univ.filter fun a => ¬ keep a h o
    have hset : (Finset.univ.filter fun a => ¬ retainedPath (keep a) (h ++ [o])) =
        old ∪ edge := by
      ext a
      simp only [old, edge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        retainedPath_append_singleton, not_and_or]
    calc
      _ = ((old ∪ edge).card : ℝ) := by rw [hset]
      _ ≤ (old.card : ℝ) + (edge.card : ℝ) := by
        exact_mod_cast Finset.card_union_le old edge
      _ ≤ (h.length : ℝ) * b + b := add_le_add ih (hedge h o)
      _ = _ := by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; ring

/-- On any actual transcript, a fraction at most `t * δ` of the Pauli labels
is rejected by some edge at the threshold from Fact 6.5. -/
theorem MemoryLearningTree.pauli_bad_path_count_le
    {O : Type*} [Fintype O] {n m t : ℕ} (hn : 0 < n)
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (hnull : T.rho = Matrix.reindex e e (pauliNullState n)) {δ : ℝ} (hδ : 0 < δ)
    (hscale : δ ^ 3 = (m : ℝ) / (2 : ℝ) ^ n) (p : Fin t → O) :
    let α := δ * (2 : ℝ) ^ n / Real.sqrt ((4 : ℝ) ^ n - 1)
    ((Finset.univ.filter fun a : NonidentityPauli n =>
      ¬ T.pauliPathRetained e a α (List.ofFn p)).card : ℝ) ≤
      (Fintype.card (NonidentityPauli n) : ℝ) * ((t : ℝ) * δ) := by
  let K := (4 : ℝ) ^ n - 1
  let α := δ * (2 : ℝ) ^ n / Real.sqrt K
  let keep (a : NonidentityPauli n) (h : List O) (o : O) :=
    T.pauliEdgeGap e a h o ≤ α * T.prefixMass (h ++ [o])
  have hcount := card_not_retained_path_le keep (δ * K)
    (fun h o => by
      simp only [keep, not_le]
      exact T.pauli_bad_edge_count_le hn e hnull hδ hscale h o) (List.ofFn p)
  change ((Finset.univ.filter fun a : NonidentityPauli n =>
      ¬ retainedPath (keep a) (List.ofFn p)).card : ℝ) ≤ _
  rw [List.length_ofFn] at hcount
  rw [card_nonidentityPauli_real hn]
  exact hcount.trans_eq (by dsimp only [K]; ring)

/-- The reference-versus-Pauli transcript variation of Appendix G, for the
normalized actual memory tree at depth `t`. The factor `δ` satisfies
`δ³ = m / 2^n`, with `m` the retained memory dimension. -/
theorem MemoryLearningTree.pauli_average_tv_le
    {O : Type*} [Fintype O] {n m : ℕ} (hn : 0 < n)
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (hnull : T.rho = Matrix.reindex e e (pauliNullState n)) {δ : ℝ} (hδ : 0 < δ)
    (hscale : δ ^ 3 = (m : ℝ) / (2 : ℝ) ^ n) (t : ℕ) :
    (∑ a : NonidentityPauli n, tvDist (T.pathLaw t).prob ((T.pauliAlternative e a).pathLaw t).prob) /
      ((4 : ℝ) ^ n - 1) ≤
      (t : ℝ) * (δ + δ * (2 : ℝ) ^ n / Real.sqrt ((4 : ℝ) ^ n - 1)) := by
  let K := (4 : ℝ) ^ n - 1
  let α := δ * (2 : ℝ) ^ n / Real.sqrt K
  let _ := nonempty_nonidentityPauli hn
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hcard : (Fintype.card (NonidentityPauli n) : ℝ) = K := card_nonidentityPauli_real hn
  have hv := T.memory_tree_pruned_average_tv_le (T.pauliAlternative e)
    (fun a => T.pauliPathRetained e a α) ((t : ℝ) * α) ((t : ℝ) * δ)
    (fun a => T.retained_pauli_path_gap_sum_le e a α hα t)
    (T.pauli_bad_path_count_le hn e hnull hδ hscale)
  rw [hcard] at hv
  exact hv.trans_eq (by change _ = (t : ℝ) * (δ + α); ring)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
