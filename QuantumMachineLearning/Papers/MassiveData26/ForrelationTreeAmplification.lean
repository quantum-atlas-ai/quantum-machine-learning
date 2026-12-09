module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreeGroups
public import Qatlib.Concepts.AmplitudeSearch.RobustVerify.FreshMajority
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Independent majority on actual randomized query trees

The seed is a tuple of independent original seeds. Consecutive blocks
of queries preserve the original tree's local history, and the final
decision is the strict majority of the block decisions.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree transcript)
open Qatlib.Concepts.AmplitudeSearch.RobustVerify (majority trueCount wrong_majority_count)
open scoped Classical

noncomputable section
public section

/-- Index a tuple of independent query seeds by a single seed index. -/
def forrelationQuerySeedTupleEquiv (r L : ℕ) : Fin (r ^ L) ≃ (Fin L → Fin r) :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Fin L → Fin r) = r ^ L by simp)).symm

private def querySeedAt {r t : ℕ} (seeds : Fin (2 * t + 1) → Fin r) (j : ℕ) : Fin r :=
  if hj : j < 2 * t + 1 then seeds ⟨j, hj⟩ else seeds 0

private def queryBlockHistory (d j : ℕ) (history : List Bool) : List Bool :=
  (history.drop (j * d)).take d

/-- Independently repeat the original tree an odd number of times and
report its majority decision. Each repetition uses its own answer history. -/
def forrelationRepeatedQueryTree {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (t : ℕ) :
    RandDecisionTree (Fin m) (r ^ (2 * t + 1)) ((2 * t + 1) * d) where
  weight s := ∏ i, A.weight (forrelationQuerySeedTupleEquiv r (2 * t + 1) s i)
  weight_nonneg s := Finset.prod_nonneg fun i _ => A.weight_nonneg (forrelationQuerySeedTupleEquiv r (2 * t + 1) s i)
  weight_sum := by
    rw [(forrelationQuerySeedTupleEquiv r (2 * t + 1)).sum_comp (fun seeds => ∏ i, A.weight (seeds i)),
      ← Fintype.prod_sum]
    simp only [A.weight_sum, Finset.prod_const_one]
  query s history :=
    let block := history.length / d
    A.query (querySeedAt (forrelationQuerySeedTupleEquiv r (2 * t + 1) s) block) (history.drop (block * d))
  output s history :=
    majority id (fun i => A.output (forrelationQuerySeedTupleEquiv r (2 * t + 1) s i) (queryBlockHistory d i history))

private def queryRepeatedPrefix {m r d t : ℕ} (A : RandDecisionTree (Fin m) r d)
    (seeds : Fin (2 * t + 1) → Fin r) (x : Fin m → Bool) : ℕ → List Bool
  | 0 => []
  | j + 1 => queryRepeatedPrefix A seeds x j ++ transcript A (querySeedAt seeds j) x d

private theorem query_repeated_prefix_length {m r d t : ℕ} (A : RandDecisionTree (Fin m) r d)
    (seeds : Fin (2 * t + 1) → Fin r) (x : Fin m → Bool) (j : ℕ) :
    (queryRepeatedPrefix A seeds x j).length = j * d := by
  induction j with
  | zero => simp [queryRepeatedPrefix]
  | succ j ih =>
    rw [queryRepeatedPrefix, List.length_append, ih, forrelation_transcript_length, Nat.succ_mul]

private theorem query_repeated_transcript_in_block {m r d t : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin (r ^ (2 * t + 1))) (x : Fin m → Bool) (j : ℕ)
    (hstart : transcript (forrelationRepeatedQueryTree A t) s x (j * d) =
      queryRepeatedPrefix A (forrelationQuerySeedTupleEquiv r (2 * t + 1) s) x j) :
    ∀ n ≤ d, transcript (forrelationRepeatedQueryTree A t) s x (j * d + n) =
      queryRepeatedPrefix A (forrelationQuerySeedTupleEquiv r (2 * t + 1) s) x j ++
        transcript A (querySeedAt (forrelationQuerySeedTupleEquiv r (2 * t + 1) s) j) x n := by
  let T := forrelationRepeatedQueryTree A t
  let seeds := forrelationQuerySeedTupleEquiv r (2 * t + 1) s
  let L := queryRepeatedPrefix A seeds x j
  intro n hn
  induction n with
  | zero => simpa only [Nat.add_zero, transcript, List.append_nil, T, L, seeds] using hstart
  | succ n ih =>
    have hn' : n < d := hn
    have hd : 0 < d := (Nat.zero_le n).trans_lt hn'
    have hdiv : (j * d + n) / d = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hn', Nat.zero_add]
    have hL : L.length = j * d := query_repeated_prefix_length A seeds x j
    have hlocal : (L ++ transcript A (querySeedAt seeds j) x n).drop (j * d) =
        transcript A (querySeedAt seeds j) x n := by rw [← hL, List.drop_left]
    change transcript T s x (j * d + (n + 1)) = L ++ transcript A (querySeedAt seeds j) x (n + 1)
    rw [← Nat.add_assoc]
    conv_lhs => rw [transcript]
    conv_rhs => rw [transcript]
    have hquery : T.query s (transcript T s x (j * d + n)) =
        A.query (querySeedAt seeds j) (transcript A (querySeedAt seeds j) x n) := by
      change A.query (querySeedAt seeds ((transcript T s x (j * d + n)).length / d))
        ((transcript T s x (j * d + n)).drop (((transcript T s x (j * d + n)).length / d) * d)) = _
      rw [forrelation_transcript_length, hdiv, ih hn'.le, hlocal]
    rw [hquery, ih hn'.le, List.append_assoc]

private theorem query_repeated_transcript {m r d t : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin (r ^ (2 * t + 1))) (x : Fin m → Bool) (j : ℕ) :
    transcript (forrelationRepeatedQueryTree A t) s x (j * d) =
      queryRepeatedPrefix A (forrelationQuerySeedTupleEquiv r (2 * t + 1) s) x j := by
  induction j with
  | zero => simp only [Nat.zero_mul, transcript, queryRepeatedPrefix]
  | succ j ih =>
    rw [show (j + 1) * d = j * d + d from Nat.succ_mul j d, queryRepeatedPrefix]
    exact query_repeated_transcript_in_block A s x j ih d le_rfl

private theorem query_repeated_block {m r d t : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin (r ^ (2 * t + 1))) (x : Fin m → Bool) (i : Fin (2 * t + 1)) :
    queryBlockHistory d i (transcript (forrelationRepeatedQueryTree A t) s x ((2 * t + 1) * d)) =
      transcript A (forrelationQuerySeedTupleEquiv r (2 * t + 1) s i) x d := by
  let T := forrelationRepeatedQueryTree A t
  let seeds := forrelationQuerySeedTupleEquiv r (2 * t + 1) s
  have hi : (i.val + 1) * d ≤ (2 * t + 1) * d := Nat.mul_le_mul_right d i.isLt
  change queryBlockHistory d i (transcript T s x ((2 * t + 1) * d)) = transcript A (seeds i) x d
  let history := transcript T s x ((2 * t + 1) * d)
  have he : queryBlockHistory d i history = (history.take ((i.val + 1) * d)).drop (i.val * d) := by
    simp only [queryBlockHistory, List.drop_take, Nat.succ_mul, Nat.add_sub_cancel_left]
  rw [he]
  unfold history
  rw [forrelation_transcript_take T s x _ _ hi, query_repeated_transcript, queryRepeatedPrefix,
    List.drop_left' (query_repeated_prefix_length A seeds x i)]
  simp only [querySeedAt, dite_eq_left i.isLt, Fin.eta, seeds]

/-- The actual answer of the repeated tree is the majority of the
original answers on the independent seed tuple. -/
theorem forrelation_repeated_query_output {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (t : ℕ) (s : Fin (r ^ (2 * t + 1))) (x : Fin m → Bool) :
    (forrelationRepeatedQueryTree A t).output s
        (transcript (forrelationRepeatedQueryTree A t) s x ((2 * t + 1) * d)) =
      majority (fun u => A.output u (transcript A u x d)) (forrelationQuerySeedTupleEquiv r (2 * t + 1) s) := by
  change majority id _ = _
  simp only [majority, trueCount, id_eq, query_repeated_block A s x]

private theorem query_error_eq_wrong_sum {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (P : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    1 - A.correctProb P x =
      ∑ s, (if A.output s (transcript A s x d) ≠ P x then A.weight s else 0) := by
  cases hp : P x
  · simp only [RandDecisionTree.correctProb, hp, Bool.false_eq_true, ite_false, sub_sub_cancel,
      RandDecisionTree.acceptProb]
    apply Finset.sum_congr rfl
    intro s _
    cases A.output s (transcript A s x d) <;> simp
  · simp only [RandDecisionTree.correctProb, hp, ite_true, RandDecisionTree.acceptProb]
    rw [← A.weight_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    cases A.output s (transcript A s x d) <;> simp [A.weight_sum]

private theorem query_majority_error {r : ℕ} (w : Fin r → ℝ) (hw₀ : ∀ s, 0 ≤ w s)
    (hw : ∑ s, w s = 1) (read : Fin r → Bool) (b : Bool) (t : ℕ)
    (herr : (∑ s, if read s ≠ b then w s else 0) ≤ 5 / 12) :
    (∑ seeds : Fin (2 * t + 1) → Fin r,
      if majority read seeds ≠ b then (∏ i, w (seeds i)) else 0) ≤ (5 / 6 : ℝ) * (35 / 36) ^ t := by
  let z : ℝ := 7 / 5
  let tilt (s : Fin r) : ℝ := (if read s ≠ b then z else 1) * w s
  have hz : 1 ≤ z := by norm_num [z]
  have hsum : (∑ s, tilt s) ≤ 7 / 6 := by
    have he : (∑ s, tilt s) = (∑ s, w s) + (z - 1) * ∑ s, if read s ≠ b then w s else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : read s ≠ b <;> simp [tilt, hs, sub_mul]
    rw [he, hw]
    have h := mul_le_mul_of_nonneg_left herr (sub_nonneg.mpr hz)
    norm_num [z] at h ⊢
    linarith only [h]
  have hpoint (seeds : Fin (2 * t + 1) → Fin r) :
      z ^ (t + 1) * (if majority read seeds ≠ b then (∏ i, w (seeds i)) else 0) ≤
        ∏ i, tilt (seeds i) := by
    by_cases hs : majority read seeds ≠ b
    · have hm := wrong_majority_count t read b seeds hs
      have he : (∏ i, if read (seeds i) ≠ b then z else 1) =
          z ^ trueCount (fun y => decide (read y ≠ b)) seeds := by
        rw [trueCount, ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : read (seeds i) ≠ b <;> simp [hi]
      simp only [tilt, ite_eq_left hs, Finset.prod_mul_distrib, he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hm) (Finset.prod_nonneg fun i _ => hw₀ (seeds i))
    · simp only [ite_eq_right hs, mul_zero]
      exact Finset.prod_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num [z]) (hw₀ (seeds i))
  have htilt : 0 ≤ ∑ s, tilt s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (by split_ifs <;> norm_num [z]) (hw₀ s)
  have hcombined : z ^ (t + 1) * (∑ seeds : Fin (2 * t + 1) → Fin r,
      if majority read seeds ≠ b then (∏ i, w (seeds i)) else 0) ≤ (7 / 6 : ℝ) ^ (2 * t + 1) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun seeds _ => hpoint seeds)).trans ?_
    rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ htilt hsum _
  have hpos : 0 < z ^ (t + 1) := by unfold z; positivity
  calc
    _ ≤ (7 / 6 : ℝ) ^ (2 * t + 1) / z ^ (t + 1) :=
      (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hcombined)
    _ = _ := by
      unfold z
      rw [pow_succ, pow_succ (7 / 5 : ℝ), pow_mul, mul_div_mul_comm, ← div_pow]
      norm_num [mul_comm]

/-- Independent odd majority gives an explicit error bound for the
actual repeated query tree whenever the original error is at most 5/12. -/
theorem forrelation_repeated_query_error_le {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (t : ℕ) (P : (Fin m → Bool) → Bool) (x : Fin m → Bool)
    (herr : 1 - A.correctProb P x ≤ 5 / 12) :
    1 - (forrelationRepeatedQueryTree A t).correctProb P x ≤ (5 / 6 : ℝ) * (35 / 36) ^ t := by
  rw [query_error_eq_wrong_sum] at herr ⊢
  simp only [forrelation_repeated_query_output]
  let R (s : Fin r) := A.output s (transcript A s x d)
  change (∑ s, if majority R (forrelationQuerySeedTupleEquiv r (2 * t + 1) s) ≠ P x then
      (∏ i, A.weight (forrelationQuerySeedTupleEquiv r (2 * t + 1) s i)) else 0) ≤ _
  rw [(forrelationQuerySeedTupleEquiv r (2 * t + 1)).sum_comp
    (fun seeds => if majority R seeds ≠ P x then (∏ i, A.weight (seeds i)) else 0)]
  exact query_majority_error A.weight A.weight_nonneg A.weight_sum R (P x) t herr

end
end
end QuantumMachineLearning.Papers.MassiveData26
