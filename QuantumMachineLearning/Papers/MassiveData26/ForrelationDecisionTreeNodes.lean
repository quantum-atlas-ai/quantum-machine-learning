module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreePaths

/-!
# Tal's node and depth-interval estimates

A reached node is identified by its preceding replies. Its signed
contribution includes the probability of reaching it. Choosing the sign
of each node's contribution before the next reply turns the sum of
absolute values into the conditioned interval score.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree transcript)
open Qatlib.Papers.KForrelation20.MainResults (toSign)
open Qatlib.Concepts.ShadowModels.BooleanCubeFourier (cubeChar)
open scoped Classical

noncomputable section
@[expose] public section

/-- All Boolean histories at one depth, including histories of zero probability. -/
def forrelationAnswerHistories : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => ((forrelationAnswerHistories n).product (Finset.univ : Finset Bool)).image
      (fun p => p.1 ++ [p.2])

private theorem answer_history_length {n : ℕ} {h : List Bool}
    (hh : h ∈ forrelationAnswerHistories n) : h.length = n := by
  induction n generalizing h with
  | zero => simpa [forrelationAnswerHistories] using hh
  | succ n ih =>
    obtain ⟨⟨p, b⟩, hp, rfl⟩ := Finset.mem_image.mp hh
    simp [ih (Finset.mem_product.mp hp).1]

/-- All actual transcripts lie in the finite collection at their depth. -/
theorem forrelation_transcript_mem_answer_histories {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x : Fin m → Bool) (n : ℕ) :
    transcript A s x n ∈ forrelationAnswerHistories n := by
  induction n with
  | zero => simp [forrelationAnswerHistories, transcript]
  | succ n ih =>
    exact Finset.mem_image.mpr ⟨(transcript A s x n, x (A.query s (transcript A s x n))),
      Finset.mem_product.mpr ⟨ih, Finset.mem_univ _⟩, rfl⟩

/-- The signed fresh reply at a step is zero when the address has already been queried. -/
def forrelationFreshReply {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x : Fin m → Bool) (n : ℕ) : ℝ :=
  let i := A.query s (transcript A s x n)
  if i ∈ forrelationQueriedAddresses A s x n then 0 else toSign (x i)

/-- A node's signed first-level contribution, weighted by its reach probability. -/
def forrelationNodeReplyContribution {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (g : (Fin m → Bool) → ℝ)
    (n : ℕ) (h : List Bool) : ℝ :=
  (uniformLaw (Fin m → Bool)).expect fun x =>
    if transcript A s x n = h then g x * forrelationFreshReply A s x n else 0

private theorem fresh_score_step {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (a : List Bool → ℝ) (x : Fin m → Bool) (n : ℕ) :
    forrelationFreshQueryScore A s a x (n + 1) =
      forrelationFreshQueryScore A s a x n + a (transcript A s x n) * forrelationFreshReply A s x n := by
  simp only [forrelationFreshQueryScore, forrelationFreshReply, mul_ite, mul_zero]

private theorem sum_node_contribution_eq_step {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (g : (Fin m → Bool) → ℝ) (a : List Bool → ℝ) (n : ℕ) :
    (∑ h ∈ forrelationAnswerHistories n, a h * forrelationNodeReplyContribution A s g n h) =
      (uniformLaw (Fin m → Bool)).expect (fun x => g x * a (transcript A s x n) * forrelationFreshReply A s x n) := by
  simp only [forrelationNodeReplyContribution, FinDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem (transcript A s x n) (forrelation_transcript_mem_answer_histories A s x n)]
  · rw [ite_eq_left rfl]
    ring
  · intro h _ hh
    simp [Ne.symm hh]

private theorem sum_weighted_nodes_eq_interval_score {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (g : (Fin m → Bool) → ℝ) (a : List Bool → ℝ)
    (start width : ℕ) :
    (∑ j ∈ Finset.range width, ∑ h ∈ forrelationAnswerHistories (start + j),
      a h * forrelationNodeReplyContribution A s g (start + j) h) =
      (uniformLaw (Fin m → Bool)).expect (fun x => g x *
        (forrelationFreshQueryScore A s a x (start + width) - forrelationFreshQueryScore A s a x start)) := by
  induction width with
  | zero => simp [FinDist.expect]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, sum_node_contribution_eq_step]
    unfold FinDist.expect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hh : forrelationFreshQueryScore A s a x (start + n.succ) =
        forrelationFreshQueryScore A s a x (start + n) +
          a (transcript A s x (start + n)) * forrelationFreshReply A s x (start + n) :=
      fresh_score_step A s a x (start + n)
    simp only [hh]
    ring

/-- Node contributions in any depth interval satisfy Tal's refined
first-level bound. The acceptance function can take any values in the unit interval. -/
theorem forrelation_interval_node_abs_sum_le {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (g : (Fin m → Bool) → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (start width : ℕ) :
    let p := (uniformLaw (Fin m → Bool)).expect g
    (∑ j ∈ Finset.range width, ∑ h ∈ forrelationAnswerHistories (start + j),
      |forrelationNodeReplyContribution A s g (start + j) h|) ≤
        p * Real.sqrt (2 * (width : ℝ) * (1 - Real.log p)) := by
  dsimp only
  let a (h : List Bool) : ℝ := if 0 ≤ forrelationNodeReplyContribution A s g h.length h then 1 else -1
  have ha (h) : |a h| ≤ 1 := by unfold a; split_ifs <;> norm_num
  calc
    _ = ∑ j ∈ Finset.range width, ∑ h ∈ forrelationAnswerHistories (start + j),
        a h * forrelationNodeReplyContribution A s g (start + j) h := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro h hh
      unfold a
      rw [answer_history_length hh]
      split_ifs with hs
      · simp [abs_of_nonneg hs]
      · simp [abs_of_neg (lt_of_not_ge hs)]
    _ = _ := sum_weighted_nodes_eq_interval_score A s g a start width
    _ ≤ _ := forrelation_fresh_query_interval_conditioned_le A s a ha g hg start width

/-- The whole-tree instance of the node bound for the actual acceptance
indicator of a deterministic seed. -/
theorem forrelation_seed_node_abs_sum_le {m r d : ℕ} (A : RandDecisionTree (Fin m) r d) (s : Fin r) :
    let g : (Fin m → Bool) → ℝ := fun x => if A.output s (transcript A s x d) then 1 else 0
    let p := (uniformLaw (Fin m → Bool)).expect g
    (∑ j ∈ Finset.range d, ∑ h ∈ forrelationAnswerHistories j,
      |forrelationNodeReplyContribution A s g j h|) ≤
        p * Real.sqrt (2 * (d : ℝ) * (1 - Real.log p)) := by
  dsimp only
  simpa only [Nat.zero_add] using
    forrelation_interval_node_abs_sum_le A s (fun x => if A.output s (transcript A s x d) then 1 else 0)
      (fun x => by split_ifs <;> norm_num) 0 d

/-- Inputs reaching the same node have the same queried addresses and agree on their replies. -/
theorem forrelation_queried_values_of_same_history {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x y : Fin m → Bool) (n : ℕ)
    (he : transcript A s x n = transcript A s y n) :
    forrelationQueriedAddresses A s x n = forrelationQueriedAddresses A s y n ∧
      ∀ i ∈ forrelationQueriedAddresses A s x n, x i = y i := by
  induction n with
  | zero =>
    exact ⟨rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | succ n ih =>
    simp only [transcript] at he
    have ht : transcript A s x n = transcript A s y n := by
      simpa only [List.dropLast_concat] using congrArg List.dropLast he
    have hb : x (A.query s (transcript A s x n)) = y (A.query s (transcript A s y n)) := by
      simpa [List.getLast?_append_cons] using congrArg List.getLast? he
    obtain ⟨hq, hx⟩ := ih ht
    refine ⟨by simp only [forrelationQueriedAddresses, ht, hq], fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with ei | hi
    · simpa only [ei, ht] using hb
    · exact hx i hi

private def revealedCharacter {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x : Fin m → Bool) (S : Finset (Fin m)) (n : ℕ) : ℝ :=
  if S ⊆ forrelationQueriedAddresses A s x n then cubeChar S x else 0

/-- The character on the tested coordinates already known before the next reply. -/
def forrelationBeforeReplyCharacter {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x : Fin m → Bool) (S : Finset (Fin m)) (n : ℕ) : ℝ :=
  let i := A.query s (transcript A s x n)
  if i ∈ S ∧ S.erase i ⊆ forrelationQueriedAddresses A s x n then cubeChar (S.erase i) x else 0

private theorem revealed_character_step {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x : Fin m → Bool) (S : Finset (Fin m)) (n : ℕ) :
    revealedCharacter A s x S (n + 1) - revealedCharacter A s x S n =
      forrelationBeforeReplyCharacter A s x S n * forrelationFreshReply A s x n := by
  let Q := forrelationQueriedAddresses A s x n
  let i := A.query s (transcript A s x n)
  change (if S ⊆ insert i Q then cubeChar S x else 0) - (if S ⊆ Q then cubeChar S x else 0) =
    (if i ∈ S ∧ S.erase i ⊆ Q then cubeChar (S.erase i) x else 0) *
      (if i ∈ Q then 0 else toSign (x i))
  by_cases hi : i ∈ Q
  · simp [hi, Finset.insert_eq_of_mem hi]
  by_cases hS : S ⊆ Q
  · have hn : i ∉ S := fun h => hi (hS h)
    have hSn := hS.trans (Finset.subset_insert i Q)
    simp [hS, hSn, hn]
  by_cases hnext : S ⊆ insert i Q
  · obtain ⟨j, hj, hjQ⟩ := Finset.not_subset.mp hS
    have hji : j = i := (Finset.mem_insert.mp (hnext hj)).resolve_right hjQ
    have hiS : i ∈ S := hji ▸ hj
    have hrest : S.erase i ⊆ Q := fun u hu =>
      (Finset.mem_insert.mp (hnext (Finset.mem_of_mem_erase hu))).resolve_left (Finset.ne_of_mem_erase hu)
    simp only [hnext, hS, hi, hiS, hrest, and_self, ite_true, ite_false, sub_zero]
    change (∏ j ∈ S, toSign (x j)) = (∏ j ∈ S.erase i, toSign (x j)) * toSign (x i)
    exact (Finset.prod_erase_mul _ _ hiS).symm
  · have hn : ¬(i ∈ S ∧ S.erase i ⊆ Q) := by
      intro ⟨_, h⟩
      apply hnext
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hji, hj⟩))
    simp [hS, hnext, hn]

/-- The already revealed character at a node, with the query at that
node removed from the tested support. Unreached nodes contribute zero. -/
def forrelationNodeBeforeCharacter {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (S : Finset (Fin m)) (n : ℕ) (h : List Bool) : ℝ :=
  if he : ∃ y, transcript A s y n = h then forrelationBeforeReplyCharacter A s (Classical.choose he) S n else 0

private theorem before_character_eq_on_history {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x y : Fin m → Bool) (S : Finset (Fin m)) (n : ℕ)
    (he : transcript A s x n = transcript A s y n) :
    forrelationBeforeReplyCharacter A s x S n = forrelationBeforeReplyCharacter A s y S n := by
  obtain ⟨hq, hx⟩ := forrelation_queried_values_of_same_history A s x y n he
  let i := A.query s (transcript A s x n)
  have hi : A.query s (transcript A s y n) = i := congrArg (A.query s) he.symm
  change (if i ∈ S ∧ S.erase i ⊆ forrelationQueriedAddresses A s x n then cubeChar (S.erase i) x else 0) =
    (if A.query s (transcript A s y n) ∈ S ∧ S.erase (A.query s (transcript A s y n)) ⊆
      forrelationQueriedAddresses A s y n then cubeChar (S.erase (A.query s (transcript A s y n))) y else 0)
  rw [hi, ← hq]
  split_ifs with h
  · unfold cubeChar
    exact Finset.prod_congr rfl fun j hj => by rw [hx j (h.2 hj)]
  · rfl

private theorem node_before_character_actual {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (x : Fin m → Bool) (S : Finset (Fin m)) (n : ℕ) :
    forrelationNodeBeforeCharacter A s S n (transcript A s x n) = forrelationBeforeReplyCharacter A s x S n := by
  have he : ∃ y, transcript A s y n = transcript A s x n := ⟨x, rfl⟩
  unfold forrelationNodeBeforeCharacter
  rw [dite_eq_left he]
  exact before_character_eq_on_history A s _ x S n (Classical.choose_spec he)

/-- Tal's last-reveal decomposition, (17). Each term pairs the
character fixed before a node with that node's signed fresh-reply
coefficient, weighted by the probability of reaching the node. -/
theorem forrelation_seed_fourier_last_reveal {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (S : Finset (Fin m)) (hS : S.Nonempty) :
    let g : (Fin m → Bool) → ℝ := fun x => if A.output s (transcript A s x d) then 1 else 0
    forrelationUniformCoefficient g S =
      ∑ n ∈ Finset.range d, ∑ h ∈ forrelationAnswerHistories n,
        forrelationNodeBeforeCharacter A s S n h * forrelationNodeReplyContribution A s g n h := by
  dsimp only
  let U := uniformLaw (Fin m → Bool)
  let g : (Fin m → Bool) → ℝ := fun x => if A.output s (transcript A s x d) then 1 else 0
  have hsum (x : Fin m → Bool) (n : ℕ) :
      (∑ j ∈ Finset.range n, forrelationBeforeReplyCharacter A s x S j * forrelationFreshReply A s x j) =
        revealedCharacter A s x S n := by
    induction n with
    | zero =>
      have h : ¬ S ⊆ ∅ := fun h => hS.ne_empty (Finset.subset_empty.mp h)
      simp [revealedCharacter, forrelationQueriedAddresses, h]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← revealed_character_step]
      ring
  unfold forrelationUniformCoefficient
  rw [forrelation_uniform_coeff_expect, forrelation_seed_character_eq_of_queries]
  calc
    _ = U.expect (fun x => g x * revealedCharacter A s x S d) := by
      apply congrArg U.expect
      funext x
      change (if S ⊆ forrelationQueriedAddresses A s x d then g x * cubeChar S x else 0) =
        g x * revealedCharacter A s x S d
      unfold revealedCharacter
      by_cases h : S ⊆ forrelationQueriedAddresses A s x d <;>
        simp only [h, ite_true, ite_false, mul_zero]
    _ = U.expect (fun x => ∑ n ∈ Finset.range d,
        g x * forrelationBeforeReplyCharacter A s x S n * forrelationFreshReply A s x n) := by
      apply congrArg U.expect
      funext x
      simp only [← hsum x d, Finset.mul_sum, mul_assoc]
    _ = ∑ n ∈ Finset.range d, U.expect (fun x =>
        g x * forrelationBeforeReplyCharacter A s x S n * forrelationFreshReply A s x n) := by
      simp only [FinDist.expect, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [sum_node_contribution_eq_step]
      simp only [node_before_character_actual]
      rfl


end
end
end QuantumMachineLearning.Papers.MassiveData26
