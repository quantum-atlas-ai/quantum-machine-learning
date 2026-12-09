module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryEdgePruningCount
import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalSampleBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Readout of the retained memory after Pauli reveal

Under the (G4) evolution each fresh copy has been processed before the
reveal. The revealed label and classical transcript may select any final
binary measurement of the retained memory. Its probability difference
obeys the same pruning estimate as the classical transcript.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree

open Qatlib.Foundations.PureStateMath (Operator Reg)
open scoped BigOperators Classical ComplexOrder

noncomputable section
@[expose] public section

/-- The probability of reporting the maximally mixed case from the final
memory, allowing the effect to depend on the revealed label and transcript. -/
def postRevealNullWeight {O : Type*} [Fintype O] {d m t : ℕ}
    (T : MemoryLearningTree O d m) (E : (Fin t → O) → Operator m) : ℝ :=
  ∑ path, (Matrix.trace (E path * T.state (List.ofFn path))).re

/-- A final measurement on the retained memory has the same average gap
bound as the transcript comparison. Its effect is chosen after the reveal. -/
theorem pauli_post_reveal_gap_le
    {O : Type*} [Fintype O] {n m t : ℕ} (hn : 0 < n)
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (hnull : T.rho = Matrix.reindex e e (pauliNullState n)) {δ : ℝ} (hδ : 0 < δ)
    (hscale : δ ^ 3 = (m : ℝ) / (2 : ℝ) ^ n)
    (E : NonidentityPauli n → (Fin t → O) → Operator m)
    (hE : ∀ a path, (E a path).PosSemidef ∧ (1 - E a path).PosSemidef) :
    (∑ a, (T.postRevealNullWeight (E a) -
      (T.pauliAlternative e a).postRevealNullWeight (E a))) / ((4 : ℝ) ^ n - 1) ≤
      (t : ℝ) * (δ + δ * (2 : ℝ) ^ n / Real.sqrt ((4 : ℝ) ^ n - 1)) := by
  let K := (4 : ℝ) ^ n - 1
  let α := δ * (2 : ℝ) ^ n / Real.sqrt K
  let _ := nonempty_nonidentityPauli hn
  let contribution (a : NonidentityPauli n) (path : Fin t → O) :=
    (Matrix.trace (E a path * T.state (List.ofFn path))).re -
      (Matrix.trace (E a path * (T.pauliAlternative e a).state (List.ofFn path))).re
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hbound := T.pruned_average_contribution_le (T.pauliAlternative e)
    (fun a => T.pauliPathRetained e a α) ((t : ℝ) * α) ((t : ℝ) * δ)
    (fun a => T.retained_pauli_path_gap_sum_le e a α hα t)
    (T.pauli_bad_path_count_le hn e hnull hδ hscale) contribution (by
      intro a path _
      let X := T.state (List.ofFn path) - (T.pauliAlternative e a).state (List.ofFn path)
      have hX : X.IsHermitian :=
        (T.state_posSemidef (List.ofFn path)).isHermitian.sub
          ((T.pauliAlternative e a).state_posSemidef (List.ofFn path)).isHermitian
      have heq : contribution a path = (Matrix.trace (E a path * X)).re := by
        simp only [contribution, X, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [heq]
      exact (le_abs_self _).trans
        (retainedMemoryEffect_traceNorm_bound (hE a path).1 (hE a path).2 hX)) (by
      intro a path _
      have h0 := (retainedMemoryEffect_trace_re_bounds (hE a path).1 (hE a path).2
        (T.state_posSemidef (List.ofFn path))).2
      have h1 := (retainedMemoryEffect_trace_re_bounds (hE a path).1 (hE a path).2
        ((T.pauliAlternative e a).state_posSemidef (List.ofFn path))).1
      rw [T.pathLaw_prob]
      exact (sub_le_self _ h1).trans h0)
  rw [card_nonidentityPauli_real hn] at hbound
  simp only [postRevealNullWeight, ← Finset.sum_sub_distrib]
  exact hbound.trans_eq (by change _ = (t : ℝ) * (δ + α); ring)

/-- The success probability of the binary decision, using the uniform
nonidentity Pauli label and the fair null-versus-alternative choice. -/
def pauliPostRevealSuccess {O : Type*} [Fintype O] {n m t : ℕ}
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (E : NonidentityPauli n → (Fin t → O) → Operator m) : ℝ :=
  (∑ a, (T.postRevealNullWeight (E a) +
    (1 - (T.pauliAlternative e a).postRevealNullWeight (E a))) / 2) / ((4 : ℝ) ^ n - 1)

/-- The advantage of every allowed final measurement over guessing is at
most half the G12 bound. -/
theorem pauli_post_reveal_success_le
    {O : Type*} [Fintype O] {n m t : ℕ} (hn : 0 < n)
    (T : MemoryLearningTree O (2 ^ n) m) (e : Reg n ≃ Fin (2 ^ n))
    (hnull : T.rho = Matrix.reindex e e (pauliNullState n)) {δ : ℝ} (hδ : 0 < δ)
    (hscale : δ ^ 3 = (m : ℝ) / (2 : ℝ) ^ n)
    (E : NonidentityPauli n → (Fin t → O) → Operator m)
    (hE : ∀ a path, (E a path).PosSemidef ∧ (1 - E a path).PosSemidef) :
    T.pauliPostRevealSuccess e E ≤
      (1 + (t : ℝ) * (δ + δ * (2 : ℝ) ^ n / Real.sqrt ((4 : ℝ) ^ n - 1))) / 2 := by
  let _ := nonempty_nonidentityPauli hn
  let K := (4 : ℝ) ^ n - 1
  have hK : 0 < K := by
    change 0 < (4 : ℝ) ^ n - 1
    rw [← card_nonidentityPauli_real hn]
    exact Nat.cast_pos.mpr Fintype.card_pos
  let diff (a : NonidentityPauli n) :=
    T.postRevealNullWeight (E a) - (T.pauliAlternative e a).postRevealNullWeight (E a)
  have hper (a : NonidentityPauli n) :
      T.postRevealNullWeight (E a) + (1 - (T.pauliAlternative e a).postRevealNullWeight (E a)) =
        1 + diff a := by dsimp only [diff]; ring
  calc
    _ = ((K + ∑ a, diff a) / 2) / K := by
      unfold pauliPostRevealSuccess
      simp_rw [hper]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, card_nonidentityPauli_real hn]
    _ = (1 + (∑ a, diff a) / K) / 2 := by field_simp [hK.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add le_rfl (T.pauli_post_reveal_gap_le hn e hnull hδ hscale E hE)) (by norm_num)

/-- Task 3 has an explicit sample lower bound in the finite instrument model
when the `n` fresh qubits are released before reveal. The post-reveal
measurement is arbitrary on the remaining `k` qubits. -/
theorem pauli_post_reveal_sample_bound
    {O : Type*} [Fintype O] {n k t : ℕ} (hn : 0 < n)
    (T : MemoryLearningTree O (2 ^ n) (2 ^ k)) (e : Reg n ≃ Fin (2 ^ n))
    (hnull : T.rho = Matrix.reindex e e (pauliNullState n))
    (E : NonidentityPauli n → (Fin t → O) → Operator (2 ^ k))
    (hE : ∀ a path, (E a path).PosSemidef ∧ (1 - E a path).PosSemidef)
    (hsuccess : (2 : ℝ) / 3 ≤ T.pauliPostRevealSuccess e E) :
    (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 3) / 9 ≤ (t : ℝ) := by
  let δ := (2 : ℝ) ^ (((k : ℝ) - (n : ℝ)) / 3)
  let D := (2 : ℝ) ^ n
  let K := (4 : ℝ) ^ n - 1
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hcube : δ ^ 3 = (((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    dsimp only [δ]
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)), Nat.cast_ofNat,
      show (((k : ℝ) - (n : ℝ)) / 3) * (3 : ℝ) = (k : ℝ) - (n : ℝ) by ring,
      Real.rpow_sub (by norm_num : 0 < (2 : ℝ)), Real.rpow_natCast, Real.rpow_natCast,
      Nat.cast_pow, Nat.cast_ofNat]
  have hD : 2 ≤ D := by
    simpa only [D, pow_one] using
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hn : (2 : ℝ) ^ 1 ≤ 2 ^ n)
  have hK : K = D ^ 2 - 1 := by
    simp only [K, D, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_two]
  have hsquare : (2 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
  have hroot : 0 < Real.sqrt K := by
    apply Real.sqrt_pos.mpr
    rw [hK]
    linarith
  have hsqrt : D ≤ 2 * Real.sqrt K := by
    have h : D / 2 ≤ Real.sqrt K := by
      apply Real.le_sqrt_of_sq_le
      rw [hK]
      nlinarith
    linarith
  have hfactor : δ + δ * D / Real.sqrt K ≤ 3 * δ := by
    have h := (div_le_iff₀ hroot).mpr hsqrt
    have h' := mul_le_mul_of_nonneg_left h hδ.le
    rw [← mul_div_assoc] at h'
    linarith
  have hs := hsuccess.trans (T.pauli_post_reveal_success_le hn e hnull hδ hcube E hE)
  change (2 : ℝ) / 3 ≤ (1 + (t : ℝ) * (δ + δ * D / Real.sqrt K)) / 2 at hs
  have hscaled := mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg t)
  have hbudget : 1 ≤ (t : ℝ) * (9 * δ) := by nlinarith
  have hratio : (2 : ℝ) ^ (((n : ℝ) - (k : ℝ)) / 3) = δ⁻¹ := by
    rw [show ((n : ℝ) - (k : ℝ)) / 3 = -(((k : ℝ) - (n : ℝ)) / 3) by ring]
    exact Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) _
  rw [hratio]
  calc
    _ = 1 / (9 * δ) := by simp only [div_eq_mul_inv, one_mul, _root_.mul_inv_rev]
    _ ≤ _ := (div_le_iff₀ (mul_pos (by norm_num) hδ)).mpr hbudget

end
end
end QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree
