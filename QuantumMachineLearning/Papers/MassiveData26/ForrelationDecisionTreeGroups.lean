module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreeNodes
import Mathlib.Combinatorics.Colex

/-!
# Grouped node indicators and conditional coefficients in Tal's induction

A group for one query address can be recognized before the reply at any
of its selected nodes. The conditional coefficients are dyadic because
the inputs reaching a node form a Boolean subcube.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree transcript)
open Qatlib.Papers.KForrelation20.MainResults (toSign)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (expect_sum expect_const_mul)
open scoped Classical

noncomputable section
@[expose] public section

/-- Every step appends one reply, including a repeated query. -/
theorem forrelation_transcript_length {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) : (transcript A s x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [transcript, ih]

/-- Truncating the actual answer history gives the history at the earlier depth. -/
theorem forrelation_transcript_take {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (q n : ℕ) (h : q ≤ n) :
    (transcript A s x n).take q = transcript A s x q := by
  induction n with
  | zero => have hq : q = 0 := by omega
            simp [hq, transcript]
  | succ n ih =>
    by_cases hq : q ≤ n
    · rw [transcript, List.take_append_of_le_length (by rwa [forrelation_transcript_length]), ih hq]
    · have hqn : q = n + 1 := by omega
      subst q
      exact List.take_of_length_le (by rw [forrelation_transcript_length])

/-- An indicator determined by whether any of the specified prefixes
satisfies a node test. -/
def forrelationPrefixFlag {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (start width : ℕ) (test : List Bool → Bool) (x : Fin m → Bool) : ℝ :=
  if ∃ n ∈ Finset.range width, test (transcript A s x (start + n)) = true then 1 else 0

/-- The prefix indicator requires only the replies through the last
tested prefix, without requesting the reply at that node. -/
def forrelationPrefixFlagTree {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (start width : ℕ) (test : List Bool → Bool) :
    RandDecisionTree (Fin m) 1 (start + (width - 1)) where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  query _ := A.query s
  output _ history := decide (∃ n ∈ Finset.range width, test (history.take (start + n)) = true)

/-- The new tree decides exactly the specified prefix indicator. -/
theorem forrelation_prefix_flag_acceptProb {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (start width : ℕ) (test : List Bool → Bool) (x : Fin m → Bool) :
    (forrelationPrefixFlagTree A s start width test).acceptProb x = forrelationPrefixFlag A s start width test x := by
  let T := forrelationPrefixFlagTree A s start width test
  have ht (k : ℕ) : transcript T 0 x k = transcript A s x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [transcript, ih]
      rfl
  have he : (∃ n ∈ Finset.range width, test ((transcript A s x (start + (width - 1))).take (start + n)) = true) ↔
      ∃ n ∈ Finset.range width, test (transcript A s x (start + n)) = true := by
    constructor <;> rintro ⟨n, hn, hv⟩ <;> refine ⟨n, hn, ?_⟩
    · rwa [forrelation_transcript_take _ _ _ _ _ (by have := Finset.mem_range.mp hn; omega)] at hv
    · rwa [forrelation_transcript_take _ _ _ _ _ (by have := Finset.mem_range.mp hn; omega)]
  change T.acceptProb x = _
  unfold RandDecisionTree.acceptProb forrelationPrefixFlag
  simp only [Fin.sum_univ_one, T, forrelationPrefixFlagTree, one_mul]
  change (if (decide (∃ n ∈ Finset.range width, test ((transcript T 0 x _).take (start + n)) = true)) = true
    then 1 else 0) = _
  simp only [decide_eq_true_eq, ht, he]

/-- Whether the next address at a reachable history has yet to be queried. -/
def forrelationNodeFresh {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (h : List Bool) : Prop :=
  ∃ x, transcript A s x h.length = h ∧ A.query s h ∉ forrelationQueriedAddresses A s x h.length

private theorem node_fresh_on_transcript {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) :
    forrelationNodeFresh A s (transcript A s x n) ↔
      A.query s (transcript A s x n) ∉ forrelationQueriedAddresses A s x n := by
  unfold forrelationNodeFresh
  rw [forrelation_transcript_length]
  constructor
  · rintro ⟨y, hy, hf⟩
    rwa [(forrelation_queried_values_of_same_history A s x y n hy.symm).1]
  · exact fun h => ⟨x, rfl, h⟩

/-- A group test selects fresh queries of one address and applies a
predicate to the reached node. -/
def forrelationAddressGroupTest {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (i : Fin m) (mark : List Bool → Bool) (h : List Bool) : Bool :=
  decide (A.query s h = i ∧ forrelationNodeFresh A s h ∧ mark h = true)

private theorem single_fresh_query {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n k : ℕ) (h : n < k) :
    A.query s (transcript A s x n) ∈ forrelationQueriedAddresses A s x k :=
  forrelation_queried_addresses_mono A s x h (Finset.mem_insert_self _ _)

/-- A path hits each address group at most once, so its Boolean flag
equals the sum of the visited-node indicators. -/
theorem forrelation_address_group_flag_eq_sum {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (start width : ℕ) (i : Fin m) (mark : List Bool → Bool) (x : Fin m → Bool) :
    forrelationPrefixFlag A s start width (forrelationAddressGroupTest A s i mark) x =
      ∑ n ∈ Finset.range width,
        if forrelationAddressGroupTest A s i mark (transcript A s x (start + n)) = true then 1 else 0 := by
  let yes (n : ℕ) := forrelationAddressGroupTest A s i mark (transcript A s x (start + n)) = true
  have hu {n k : ℕ} (hn : yes n) (hk : yes k) : n = k := by
    have haux {a b : ℕ} (hab : a < b) (ha : yes a) (hb : yes b) : False := by
      have ha' := of_decide_eq_true ha
      have hb' := of_decide_eq_true hb
      have hin := single_fresh_query A s x (start + a) (start + b) (by omega)
      rw [ha'.1, ← hb'.1] at hin
      exact ((node_fresh_on_transcript A s x (start + b)).mp hb'.2.1) hin
    rcases lt_trichotomy n k with h | h | h
    · exact (haux h hn hk).elim
    · exact h
    · exact (haux h hk hn).elim
  change (if ∃ n ∈ Finset.range width, yes n then 1 else 0) =
    ∑ n ∈ Finset.range width, if yes n then 1 else 0
  by_cases h : ∃ n ∈ Finset.range width, yes n
  · obtain ⟨n, hn, hyes⟩ := h
    rw [ite_eq_left ⟨n, hn, hyes⟩, Finset.sum_eq_single_of_mem n hn]
    · exact (ite_eq_left hyes).symm
    · intro k _ hk
      exact ite_eq_right fun hy => hk (hu hy hyes)
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun n hn => ite_eq_right fun hy => h ⟨n, hn, hy⟩).symm

/-- The reach probability of a node. -/
def forrelationNodeReachMass {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (h : List Bool) : ℝ :=
  (uniformLaw (Fin m → Bool)).expect fun x => if transcript A s x n = h then 1 else 0

/-- The conditional next-bit coefficient, extended by zero on unreachable nodes. -/
def forrelationNodeConditionalReply {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (g : (Fin m → Bool) → ℝ) (n : ℕ) (h : List Bool) : ℝ :=
  forrelationNodeReplyContribution A s g n h / forrelationNodeReachMass A s n h

/-- The finite fiber of inputs reaching the given history. -/
def forrelationNodeFiber {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (h : List Bool) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun x => transcript A s x n = h

private theorem node_reach_mass_eq_card {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (h : List Bool) :
    forrelationNodeReachMass A s n h = ((2 : ℝ) ^ m)⁻¹ * (forrelationNodeFiber A s n h).card := by
  unfold forrelationNodeReachMass FinDist.expect
  simp only [uniformLaw, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, ← Finset.mul_sum]
  rw [← Finset.sum_filter]
  simp [forrelationNodeFiber]

private def node_fiber_equiv {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (x : Fin m → Bool) :
    let Q := forrelationQueriedAddresses A s x n
    ({i : Fin m // i ∉ Q} → Bool) ≃ {y // y ∈ forrelationNodeFiber A s n (transcript A s x n)} := by
  dsimp only
  let Q := forrelationQueriedAddresses A s x n
  refine
    { toFun := fun v => ⟨fun i => if hi : i ∈ Q then x i else v ⟨i, hi⟩, ?_⟩
      invFun := fun y i => y.1 i.1
      left_inv := ?_
      right_inv := ?_ }
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (forrelation_transcript_agrees_on_queries A s x _ n ?_).1.symm⟩
    intro i hi
    change x i = if hi' : i ∈ Q then x i else v ⟨i, hi'⟩
    split_ifs with hi'
    · rfl
    · exact (hi' hi).elim
  · intro v
    funext i
    exact dite_eq_right i.2
  · intro y
    have ht : transcript A s x n = transcript A s y.1 n := (Finset.mem_filter.mp y.2).2.symm
    have hq := (forrelation_queried_values_of_same_history A s x y.1 n ht).2
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Q
    · simpa only [dite_eq_left hi] using hq i hi
    · exact dite_eq_right hi

/-- All inputs reaching a node form a cube on its unqueried coordinates. -/
theorem forrelation_node_fiber_card {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (x : Fin m → Bool) :
    (forrelationNodeFiber A s n (transcript A s x n)).card =
      2 ^ Fintype.card {i : Fin m // i ∉ forrelationQueriedAddresses A s x n} := by
  have hc := Fintype.card_congr (node_fiber_equiv A s n x).symm
  simpa [Fintype.card_fun] using hc

private def seedReplyInteger {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) : ℤ :=
  if A.output s (transcript A s x d) then
    let i := A.query s (transcript A s x n)
    if i ∈ forrelationQueriedAddresses A s x n then 0 else if x i then 1 else -1
  else 0

private theorem seedReplyInteger_cast {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) :
    (seedReplyInteger A s x n : ℝ) =
      (if A.output s (transcript A s x d) then 1 else 0) * forrelationFreshReply A s x n := by
  unfold seedReplyInteger forrelationFreshReply toSign
  split_ifs <;> norm_num

private theorem node_reply_contribution_eq_sum {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (h : List Bool) :
    forrelationNodeReplyContribution A s (fun x => if A.output s (transcript A s x d) then 1 else 0) n h =
      ((2 : ℝ) ^ m)⁻¹ * ((∑ x ∈ forrelationNodeFiber A s n h, seedReplyInteger A s x n : ℤ) : ℝ) := by
  simp only [forrelationNodeReplyContribution, FinDist.expect, uniformLaw, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [← Finset.sum_filter]
  simp only [forrelationNodeFiber, Int.cast_sum, seedReplyInteger_cast]

/-- A seed's conditional coefficient has an integer numerator with denominator
2 raised to the number of unqueried bits at the reached node. -/
theorem forrelation_seed_node_conditional_dyadic {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (x : Fin m → Bool) :
    ∃ z : ℤ, forrelationNodeConditionalReply A s
      (fun y => if A.output s (transcript A s y d) then 1 else 0) n (transcript A s x n) =
      (z : ℝ) / (2 : ℝ) ^ Fintype.card {i : Fin m // i ∉ forrelationQueriedAddresses A s x n} := by
  refine ⟨∑ y ∈ forrelationNodeFiber A s n (transcript A s x n), seedReplyInteger A s y n, ?_⟩
  rw [forrelationNodeConditionalReply, node_reply_contribution_eq_sum, node_reach_mass_eq_card,
    forrelation_node_fiber_card]
  push_cast
  field_simp

private theorem abs_node_reply_le_reach {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (g : (Fin m → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (n : ℕ) (h : List Bool) :
    |forrelationNodeReplyContribution A s g n h| ≤ forrelationNodeReachMass A s n h := by
  let U := uniformLaw (Fin m → Bool)
  have hreply (x) : |forrelationFreshReply A s x n| ≤ 1 := by
    unfold forrelationFreshReply
    dsimp only
    split_ifs
    · norm_num
    · cases x (A.query s (transcript A s x n)) <;> norm_num [toSign]
  unfold forrelationNodeReplyContribution forrelationNodeReachMass FinDist.expect
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => ?_)
  change |U.prob x * (if transcript A s x n = h then g x * forrelationFreshReply A s x n else 0)| ≤
    U.prob x * (if transcript A s x n = h then 1 else 0)
  by_cases hx : transcript A s x n = h
  · rw [ite_eq_left hx, ite_eq_left hx, abs_mul, abs_of_nonneg (U.nonneg x), abs_mul,
      abs_of_nonneg (hg x).1]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hg x).2 (hreply x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) (U.nonneg x)
  · simp [hx]

/-- Normalizing a node's contribution by its reach mass preserves the
unconditional contribution, including zero-mass histories. -/
theorem forrelation_node_reach_mul_conditional {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (g : (Fin m → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (n : ℕ) (h : List Bool) :
    forrelationNodeReachMass A s n h * forrelationNodeConditionalReply A s g n h =
      forrelationNodeReplyContribution A s g n h := by
  by_cases hp : forrelationNodeReachMass A s n h = 0
  · have hc := abs_node_reply_le_reach A s g hg n h
    rw [hp] at hc
    rw [hp, zero_mul, abs_nonpos_iff.mp hc]
  · rw [forrelationNodeConditionalReply, mul_comm, div_mul_cancel₀ _ hp]

/-- All normalized next-bit coefficients have magnitude at most one. -/
theorem forrelation_node_conditional_abs_le_one {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (g : (Fin m → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (n : ℕ) (h : List Bool) :
    |forrelationNodeConditionalReply A s g n h| ≤ 1 := by
  have hc := abs_node_reply_le_reach A s g hg n h
  have hn := (abs_nonneg _).trans hc
  unfold forrelationNodeConditionalReply
  by_cases hp : forrelationNodeReachMass A s n h = 0
  · simp [hp]
  · have hpos := lt_of_le_of_ne hn (fun hzero => hp hzero.symm)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact hc

/-- The coefficients have a common dyadic denominator across all histories. -/
theorem forrelation_seed_node_conditional_common_denominator {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (n : ℕ) (h : List Bool) :
    ∃ z : ℤ, forrelationNodeConditionalReply A s
      (fun x => if A.output s (transcript A s x d) then 1 else 0) n h = (z : ℝ) / (2 : ℝ) ^ m := by
  by_cases hr : ∃ x, transcript A s x n = h
  · obtain ⟨x, rfl⟩ := hr
    obtain ⟨z, hz⟩ := forrelation_seed_node_conditional_dyadic A s n x
    let k := Fintype.card {i : Fin m // i ∉ forrelationQueriedAddresses A s x n}
    have hk : k ≤ m := by
      simpa only [Fintype.card_fin] using
        Fintype.card_subtype_le (fun i : Fin m => i ∉ forrelationQueriedAddresses A s x n)
    refine ⟨z * (2 : ℤ) ^ (m - k), ?_⟩
    rw [hz, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    change (z : ℝ) / (2 : ℝ) ^ k = _
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow]
    field_simp
  · refine ⟨0, ?_⟩
    have he (x) : transcript A s x n ≠ h := fun hh => hr ⟨x, hh⟩
    simp [forrelationNodeConditionalReply, forrelationNodeReplyContribution, FinDist.expect, he]

/-- The nonnegative integer whose normalized digits are the coefficient magnitude. -/
def forrelationNodeDigitMagnitude {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (n : ℕ) (h : List Bool) : ℕ :=
  ⌊(2 : ℝ) ^ m * |forrelationNodeConditionalReply A s
    (fun x => if A.output s (transcript A s x d) then 1 else 0) n h|⌋₊

/-- The weight of a bit indexed from least to most significant. -/
def forrelationNodeDigitWeight (m k : ℕ) : ℝ := (2 : ℝ) ^ k / (2 : ℝ) ^ m

private theorem digit_magnitude_eq_scaled {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (n : ℕ) (h : List Bool) :
    (forrelationNodeDigitMagnitude A s n h : ℝ) = (2 : ℝ) ^ m * |forrelationNodeConditionalReply A s
      (fun x => if A.output s (transcript A s x d) then 1 else 0) n h| := by
  obtain ⟨z, hz⟩ := forrelation_seed_node_conditional_common_denominator A s n h
  have habs : (2 : ℝ) ^ m * |(z : ℝ) / (2 : ℝ) ^ m| = (z.natAbs : ℝ) := by
    have hpos : 0 < (2 : ℝ) ^ m := by positivity
    rw [abs_div, abs_of_pos hpos, mul_comm, div_mul_cancel₀ _ hpos.ne',
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp only [forrelationNodeDigitMagnitude, hz, habs, Nat.floor_natCast]

/-- The node coefficient magnitude is the sum of its selected bit weights.
The common denominator uses the whole coordinate count, so all groups share an index set. -/
theorem forrelation_node_conditional_abs_eq_digits {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (n : ℕ) (h : List Bool) :
    |forrelationNodeConditionalReply A s (fun x => if A.output s (transcript A s x d) then 1 else 0) n h| =
      ∑ k ∈ Finset.range (m + 1), if (forrelationNodeDigitMagnitude A s n h).testBit k
        then forrelationNodeDigitWeight m k else 0 := by
  let v := forrelationNodeDigitMagnitude A s n h
  have hv := digit_magnitude_eq_scaled A s n h
  have hc := forrelation_node_conditional_abs_le_one A s
    (fun x => if A.output s (transcript A s x d) then 1 else 0)
    (fun x => by split_ifs <;> norm_num) n h
  have hmax : v ≤ 2 ^ m := by
    have he : (v : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [hv]
      exact mul_le_of_le_one_right (by positivity) hc
    exact_mod_cast he
  have hf : (Finset.range (m + 1)).filter (fun k => v.testBit k) = v.bitIndices.toFinset := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    refine ⟨And.right, fun hk => ⟨?_, hk⟩⟩
    have hb := (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hk)).trans hmax
    by_contra! hn
    exact (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (show m < k by omega)).not_ge hb
  have hsum : (∑ k ∈ v.bitIndices.toFinset, (2 : ℝ) ^ k) = (v : ℝ) := by
    exact_mod_cast Finset.sum_toFinset_bitIndices_two_pow v
  change _ = ∑ k ∈ Finset.range (m + 1), if v.testBit k then forrelationNodeDigitWeight m k else 0
  rw [← Finset.sum_filter, hf]
  simp only [forrelationNodeDigitWeight, ← Finset.sum_div, hsum]
  have hv' : (v : ℝ) = _ := hv
  rw [hv', mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- The Boolean acceptance function for a fixed seed, as a real-valued indicator. -/
def forrelationSeedAccept {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) : ℝ :=
  if A.output s (transcript A s x d) then 1 else 0

private theorem seed_accept_unit_interval {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) : 0 ≤ forrelationSeedAccept A s x ∧ forrelationSeedAccept A s x ≤ 1 := by
  unfold forrelationSeedAccept
  split_ifs <;> norm_num

/-- The selected sign and digit of a node's conditional coefficient. -/
def forrelationNodeDigitMark {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (positive : Bool) (k : ℕ) (h : List Bool) : Bool :=
  let c := forrelationNodeConditionalReply A s (forrelationSeedAccept A s) h.length h
  let bit := (forrelationNodeDigitMagnitude A s h.length h).testBit k
  if positive then decide (0 ≤ c) && bit else decide (c < 0) && bit

/-- A grouped indicator at one address, sign, and binary digit. -/
def forrelationSeedDigitGroup {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (start width : ℕ) (key : Fin m × Bool × Fin (m + 1)) (x : Fin m → Bool) : ℝ :=
  forrelationPrefixFlag A s start width
    (forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2)) x

/-- The digit group's indicator is the acceptance function of a tree
with depth equal to the last tested prefix. -/
theorem forrelation_seed_digit_group_acceptProb {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (start width : ℕ) (key : Fin m × Bool × Fin (m + 1)) (x : Fin m → Bool) :
    (forrelationPrefixFlagTree A s start width
      (forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2))).acceptProb x =
        forrelationSeedDigitGroup A s start width key x :=
  forrelation_prefix_flag_acceptProb A s start width _ x

private theorem node_reply_zero_of_not_fresh {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (g : (Fin m → Bool) → ℝ) (n : ℕ) (h : List Bool) (hn : ¬ forrelationNodeFresh A s h) :
    forrelationNodeReplyContribution A s g n h = 0 := by
  unfold forrelationNodeReplyContribution FinDist.expect
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : transcript A s x n = h
  · have hf := (not_congr (node_fresh_on_transcript A s x n)).mp (hx.symm ▸ hn)
    have hh : A.query s (transcript A s x n) ∈ forrelationQueriedAddresses A s x n := by simpa using hf
    have he : forrelationFreshReply A s x n = 0 := ite_eq_left hh
    simp [hx, he]
  · simp [hx]

/-- At a single step the selected digits sum to the magnitude of the
conditional coefficient at the reached node. -/
theorem forrelation_node_digit_mass_at_input {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) :
    (∑ key : Fin m × Bool × Fin (m + 1), forrelationNodeDigitWeight m key.2.2 *
      (if forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2)
          (transcript A s x n) = true then 1 else 0)) =
      |forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n (transcript A s x n)| := by
  let h := transcript A s x n
  let i := A.query s h
  let c := forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n h
  let w := forrelationNodeDigitWeight m
  change (∑ key : Fin m × Bool × Fin (m + 1), w key.2.2 *
    (if forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2) h = true then 1 else 0)) = |c|
  by_cases hf : forrelationNodeFresh A s h
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · have hm (b : Bool) (k : Fin (m + 1)) :
          forrelationAddressGroupTest A s i (forrelationNodeDigitMark A s b k) h =
            forrelationNodeDigitMark A s b k h := by simp [forrelationAddressGroupTest, i, hf]
      simp only [hm]
      rw [Fintype.sum_bool]
      let term (b : Bool) (k : ℕ) : ℝ := w k * (if forrelationNodeDigitMark A s b k h then 1 else 0)
      change (∑ k : Fin (m + 1), term true k) + (∑ k : Fin (m + 1), term false k) = |c|
      rw [Fin.sum_univ_eq_sum_range (term true), Fin.sum_univ_eq_sum_range (term false)]
      have hh : h.length = n := forrelation_transcript_length A s x n
      have he := forrelation_node_conditional_abs_eq_digits A s n h
      change |c| = _ at he
      rw [he, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hc : 0 ≤ c
      · simp [term, forrelationNodeDigitMark, hh, c, w, hc, not_lt.mpr hc, mul_ite]
      · simp [term, forrelationNodeDigitMark, hh, c, w, hc, lt_of_not_ge hc, mul_ite]
    · intro j _ hj
      simp [forrelationAddressGroupTest, i, Ne.symm hj]
    · simp
  · have hc : c = 0 := by
      unfold c forrelationNodeConditionalReply
      rw [node_reply_zero_of_not_fresh A s _ n h hf, zero_div]
    simp [forrelationAddressGroupTest, hf, hc]

private theorem abs_conditional_expect_eq_sum {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) :
    (uniformLaw (Fin m → Bool)).expect
      (fun x => |forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n (transcript A s x n)|) =
        ∑ h ∈ forrelationAnswerHistories n, |forrelationNodeReplyContribution A s (forrelationSeedAccept A s) n h| := by
  let U := uniformLaw (Fin m → Bool)
  let c (h : List Bool) := forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n h
  calc
    _ = U.expect (fun x => ∑ h ∈ forrelationAnswerHistories n, if transcript A s x n = h then |c h| else 0) := by
      apply congrArg U.expect
      funext x
      rw [Finset.sum_eq_single_of_mem (transcript A s x n) (forrelation_transcript_mem_answer_histories A s x n)]
      · simp [c]
      · intro h _ hh
        exact ite_eq_right (Ne.symm hh)
    _ = ∑ h ∈ forrelationAnswerHistories n, U.expect (fun x => if transcript A s x n = h then |c h| else 0) := by
      simp only [FinDist.expect, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      have he : (fun x => if transcript A s x n = h then |c h| else 0) =
          fun x => |c h| * (if transcript A s x n = h then 1 else 0) := by
        funext x
        split_ifs <;> simp
      have hn : 0 ≤ forrelationNodeReachMass A s n h := by
        unfold forrelationNodeReachMass FinDist.expect
        apply Finset.sum_nonneg
        intro x _
        refine mul_nonneg (U.nonneg x) ?_
        change 0 ≤ if transcript A s x n = h then (1 : ℝ) else 0
        split_ifs <;> norm_num
      rw [he, expect_const_mul]
      change |c h| * forrelationNodeReachMass A s n h = _
      rw [mul_comm, ← abs_of_nonneg hn, ← abs_mul,
        forrelation_node_reach_mul_conditional A s _ (seed_accept_unit_interval A s)]

/-- The dyadic-weighted mass of the signed address groups is exactly the
sum of node contributions in the interval. This is the mass term in
Tal's induction after expanding the conditional coefficients into bits. -/
theorem forrelation_seed_digit_group_mass_eq {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (start width : ℕ) :
    (∑ key : Fin m × Bool × Fin (m + 1), forrelationNodeDigitWeight m key.2.2 *
      (uniformLaw (Fin m → Bool)).expect (forrelationSeedDigitGroup A s start width key)) =
      ∑ n ∈ Finset.range width, ∑ h ∈ forrelationAnswerHistories (start + n),
        |forrelationNodeReplyContribution A s (forrelationSeedAccept A s) (start + n) h| := by
  let U := uniformLaw (Fin m → Bool)
  let w (k : Fin m × Bool × Fin (m + 1)) := forrelationNodeDigitWeight m k.2.2
  let g (k : Fin m × Bool × Fin (m + 1)) (n : ℕ) (x : Fin m → Bool) : ℝ :=
    if forrelationAddressGroupTest A s k.1 (forrelationNodeDigitMark A s k.2.1 k.2.2)
      (transcript A s x (start + n)) = true then 1 else 0
  calc
    _ = U.expect (fun x => ∑ k, w k * forrelationSeedDigitGroup A s start width k x) := by
      simp only [expect_sum, expect_const_mul, U, w]
    _ = U.expect (fun x => ∑ n ∈ Finset.range width, ∑ k, w k * g k n x) := by
      apply congrArg U.expect
      funext x
      simp only [forrelationSeedDigitGroup, forrelation_address_group_flag_eq_sum, Finset.mul_sum, g]
      exact Finset.sum_comm
    _ = U.expect (fun x => ∑ n ∈ Finset.range width,
        |forrelationNodeConditionalReply A s (forrelationSeedAccept A s) (start + n)
          (transcript A s x (start + n))|) := by
      apply congrArg U.expect
      funext x
      exact Finset.sum_congr rfl fun n _ => forrelation_node_digit_mass_at_input A s x (start + n)
    _ = ∑ n ∈ Finset.range width, U.expect (fun x =>
        |forrelationNodeConditionalReply A s (forrelationSeedAccept A s) (start + n)
          (transcript A s x (start + n))|) := by
      simp only [FinDist.expect, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      exact Finset.sum_congr rfl fun n _ => abs_conditional_expect_eq_sum A s (start + n)

end
end
end QuantumMachineLearning.Papers.MassiveData26
