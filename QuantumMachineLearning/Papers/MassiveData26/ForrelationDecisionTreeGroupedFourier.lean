module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreeGroups
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GeomSum

/-!
# The signed Fourier regrouping in Tal's induction

For each interval, summing the new-address contributions is equivalent
to summing the lower-order character coefficients of the digit-group
indicators. The digit weights are those of the preceding construction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree transcript)
open Qatlib.Concepts.ShadowModels.BooleanCubeFourier (cubeChar)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (expect_sum expect_const_mul)
open scoped Classical

noncomputable section
@[expose] public section

private theorem node_character_expectation {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (S : Finset (Fin m)) (n : ℕ) (h : List Bool) :
    (uniformLaw (Fin m → Bool)).expect (fun x =>
      if transcript A s x n = h ∧ A.query s h ∈ S then cubeChar (S.erase (A.query s h)) x else 0) =
      forrelationNodeReachMass A s n h * forrelationNodeBeforeCharacter A s S n h := by
  let U := uniformLaw (Fin m → Bool)
  let T := S.erase (A.query s h)
  let E (v : List Bool) : ℝ := if v = h ∧ A.query s h ∈ S then 1 else 0
  have he (x : Fin m → Bool) :
      (if transcript A s x n = h ∧ A.query s h ∈ S then cubeChar T x else 0) =
        E (transcript A s x n) * cubeChar T x := by unfold E; split_ifs <;> ring
  change U.expect (fun x => if transcript A s x n = h ∧ A.query s h ∈ S then cubeChar T x else 0) = _
  rw [funext he, forrelation_history_character_eq_of_queries A s n E T]
  unfold forrelationNodeReachMass
  rw [mul_comm, ← expect_const_mul]
  apply congrArg U.expect
  funext x
  by_cases hx : transcript A s x n = h
  · let hr : ∃ y, transcript A s y n = h := ⟨x, hx⟩
    let y := Classical.choose hr
    have hy : transcript A s y n = h := Classical.choose_spec hr
    obtain ⟨hq, hv⟩ := forrelation_queried_values_of_same_history A s x y n (hx.trans hy.symm)
    have hB : forrelationNodeBeforeCharacter A s S n h =
        (if A.query s h ∈ S ∧ T ⊆ forrelationQueriedAddresses A s y n then cubeChar T y else 0) := by
      unfold forrelationNodeBeforeCharacter
      rw [dite_eq_left hr]
      change forrelationBeforeReplyCharacter A s y S n = _
      unfold forrelationBeforeReplyCharacter
      simp only [hy, T]
    by_cases ht : T ⊆ forrelationQueriedAddresses A s x n
    · have hty : T ⊆ forrelationQueriedAddresses A s y n := hq ▸ ht
      have hc : cubeChar T x = cubeChar T y := by
        unfold cubeChar
        apply Finset.prod_congr rfl
        intro i hi
        rw [hv i (ht hi)]
      simp [ht, hty, E, hx, hc, hB]
    · have hty : ¬ T ⊆ forrelationQueriedAddresses A s y n := hq ▸ ht
      simp [ht, hty, hx, hB]
  · simp [hx, E]

/-- The signed binary weight of a group. -/
def forrelationGroupSignedWeight {m : ℕ} (key : Fin m × Bool × Fin (m + 1)) : ℝ :=
  (if key.2.1 then 1 else -1) * forrelationNodeDigitWeight m key.2.2

private theorem digit_sign_at_mark {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (b : Bool) (k : ℕ) (h : List Bool)
    (hm : forrelationNodeDigitMark A s b k h = true) :
    b = decide (0 ≤ forrelationNodeConditionalReply A s (forrelationSeedAccept A s) h.length h) := by
  cases b <;> simp_all [forrelationNodeDigitMark, not_le.mpr]

private theorem signed_digit_step {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) (S : Finset (Fin m)) :
    (∑ key : Fin m × Bool × Fin (m + 1), forrelationGroupSignedWeight key *
        (if forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2)
          (transcript A s x n) = true then 1 else 0) *
        (if key.1 ∈ S then cubeChar (S.erase key.1) x else 0)) =
      forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n (transcript A s x n) *
        (if A.query s (transcript A s x n) ∈ S then cubeChar (S.erase (A.query s (transcript A s x n))) x else 0) := by
  let h := transcript A s x n
  let i := A.query s h
  let c := forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n h
  let g (key : Fin m × Bool × Fin (m + 1)) : ℝ :=
    if forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2) h = true
      then 1 else 0
  let ch (j : Fin m) := if j ∈ S then cubeChar (S.erase j) x else 0
  let sg : ℝ := if 0 ≤ c then 1 else -1
  change (∑ key, forrelationGroupSignedWeight key * g key * ch key.1) = c * ch i
  have hc : |c| * sg = c := by by_cases hc : 0 ≤ c <;> simp [sg, hc, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hmass : (∑ key, forrelationNodeDigitWeight m key.2.2 * g key) = |c| :=
    forrelation_node_digit_mass_at_input A s x n
  calc
    _ = ∑ key, (forrelationNodeDigitWeight m key.2.2 * g key) * (sg * ch i) := by
      apply Finset.sum_congr rfl
      intro key _
      by_cases hk : forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2) h = true
      · have hh := of_decide_eq_true hk
        have hi : key.1 = i := hh.1.symm
        have hb := digit_sign_at_mark A s key.2.1 key.2.2 h hh.2.2
        rw [forrelation_transcript_length A s x n] at hb
        simp only [forrelationGroupSignedWeight, hi, hb, decide_eq_true_eq, c, sg]
        ring
      · simp [g, hk]
    _ = _ := by rw [← Finset.sum_mul, hmass, ← mul_assoc, hc]

private theorem interval_character_expectation {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (S : Finset (Fin m)) (n : ℕ) :
    (uniformLaw (Fin m → Bool)).expect (fun x =>
      forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n (transcript A s x n) *
      (if A.query s (transcript A s x n) ∈ S then cubeChar (S.erase (A.query s (transcript A s x n))) x else 0)) =
        ∑ h ∈ forrelationAnswerHistories n, forrelationNodeBeforeCharacter A s S n h *
          forrelationNodeReplyContribution A s (forrelationSeedAccept A s) n h := by
  let U := uniformLaw (Fin m → Bool)
  let c (h : List Bool) := forrelationNodeConditionalReply A s (forrelationSeedAccept A s) n h
  let q (h : List Bool) := A.query s h
  let v (h : List Bool) (x : Fin m → Bool) : ℝ :=
    if transcript A s x n = h ∧ q h ∈ S then cubeChar (S.erase (q h)) x else 0
  calc
    _ = U.expect (fun x => ∑ h ∈ forrelationAnswerHistories n, c h * v h x) := by
      apply congrArg U.expect
      funext x
      rw [Finset.sum_eq_single_of_mem (transcript A s x n) (forrelation_transcript_mem_answer_histories A s x n)]
      · simp [q, v, c]
      · intro h _ hh
        simp [v, Ne.symm hh]
    _ = ∑ h ∈ forrelationAnswerHistories n, c h * U.expect (v h) := by
      simp only [FinDist.expect, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      have hv : U.expect (v h) = _ := node_character_expectation A s S n h
      rw [hv, ← mul_assoc, mul_comm (c h)]
      have hm : forrelationNodeReachMass A s n h * c h = _ :=
        forrelation_node_reach_mul_conditional A s _ (fun x => by unfold forrelationSeedAccept; split_ifs <;> norm_num) n h
      rw [hm, mul_comm]

/-- An interval's last-reveal contribution at one tested support equals
the signed sum of the grouped coefficients on the other coordinates. -/
theorem forrelation_interval_grouped_fourier {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (S : Finset (Fin m)) (start width : ℕ) :
    (∑ n ∈ Finset.range width, ∑ h ∈ forrelationAnswerHistories (start + n),
        forrelationNodeBeforeCharacter A s S (start + n) h *
          forrelationNodeReplyContribution A s (forrelationSeedAccept A s) (start + n) h) =
      ∑ key : Fin m × Bool × Fin (m + 1), forrelationGroupSignedWeight key *
        (if key.1 ∈ S then forrelationUniformCoefficient
          (forrelationSeedDigitGroup A s start width key) (S.erase key.1) else 0) := by
  let U := uniformLaw (Fin m → Bool)
  let F (key : Fin m × Bool × Fin (m + 1)) (n : ℕ) (x : Fin m → Bool) : ℝ :=
    if forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2)
      (transcript A s x (start + n)) = true then 1 else 0
  let ch (key : Fin m × Bool × Fin (m + 1)) (x : Fin m → Bool) :=
    if key.1 ∈ S then cubeChar (S.erase key.1) x else 0
  symm
  have hcoeff (key : Fin m × Bool × Fin (m + 1)) :
      (if key.1 ∈ S then forrelationUniformCoefficient
        (forrelationSeedDigitGroup A s start width key) (S.erase key.1) else 0) =
        U.expect (fun x => forrelationSeedDigitGroup A s start width key x * ch key x) := by
    by_cases hj : key.1 ∈ S
    · rw [ite_eq_left hj, forrelationUniformCoefficient, forrelation_uniform_coeff_expect]
      simp [ch, hj, U]
    · simp [hj, ch, FinDist.expect]
  calc
    _ = U.expect (fun x => ∑ key, forrelationGroupSignedWeight key * (forrelationSeedDigitGroup A s start width key x * ch key x)) := by
      simp only [hcoeff, expect_sum, expect_const_mul]
    _ = U.expect (fun x => ∑ n ∈ Finset.range width, ∑ key, forrelationGroupSignedWeight key * F key n x * ch key x) := by
      apply congrArg U.expect
      funext x
      simp only [forrelationSeedDigitGroup, forrelation_address_group_flag_eq_sum, Finset.mul_sum, Finset.sum_mul, F, mul_assoc]
      exact Finset.sum_comm
    _ = ∑ n ∈ Finset.range width, U.expect (fun x => ∑ key, forrelationGroupSignedWeight key * F key n x * ch key x) := by
      simp only [FinDist.expect, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      simp only [F, ch, signed_digit_step]
      exact interval_character_expectation A s S (start + n)

/-- The part of one Fourier coefficient revealed in a specified interval. -/
def forrelationIntervalFourierCoefficient {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (S : Finset (Fin m)) (start width : ℕ) : ℝ :=
  ∑ n ∈ Finset.range width, ∑ h ∈ forrelationAnswerHistories (start + n),
    forrelationNodeBeforeCharacter A s S (start + n) h *
      forrelationNodeReplyContribution A s (forrelationSeedAccept A s) (start + n) h

private theorem erase_layer_sum_le {m : ℕ} (j : Fin m) (l : ℕ)
    (f : Finset (Fin m) → ℝ) (hf : ∀ S, 0 ≤ f S) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = l + 1),
        if j ∈ S then f (S.erase j) else 0) ≤
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card = l), f T := by
  let H : Finset (Finset (Fin m)) := (Finset.univ.filter (fun S => S.card = l + 1)).filter (fun S => j ∈ S)
  let R : Finset (Finset (Fin m)) := Finset.univ.filter (fun T => T.card = l)
  rw [← Finset.sum_filter]
  change (∑ S ∈ H, f (S.erase j)) ≤ ∑ S ∈ R, f S
  have hinj : Set.InjOn (fun S : Finset (Fin m) => S.erase j) H := by
    intro S hS T hT he
    have hjS := (Finset.mem_filter.mp hS).2
    have hjT := (Finset.mem_filter.mp hT).2
    simpa only [Finset.insert_erase hjS, Finset.insert_erase hjT] using congrArg (insert j) he
  have hsub : H.image (fun S => S.erase j) ⊆ R := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hjT := (Finset.mem_filter.mp hT).2
    have hcard := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.card_erase_of_mem hjT, hcard, Nat.add_sub_cancel]
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => hf S)

/-- In one interval, the absolute contribution at degree l+1 is bounded
by the digit-weighted Fourier mass at degree l of the grouped indicators. -/
theorem forrelation_interval_fourier_weight_le_grouped {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (l start width : ℕ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = l + 1),
        |forrelationIntervalFourierCoefficient A s S start width|) ≤
      ∑ key : Fin m × Bool × Fin (m + 1), forrelationNodeDigitWeight m key.2.2 *
        forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedDigitGroup A s start width key) l := by
  let L : Finset (Finset (Fin m)) := Finset.univ.filter (fun S => S.card = l + 1)
  let D (key : Fin m × Bool × Fin (m + 1)) := forrelationSeedDigitGroup A s start width key
  let w (key : Fin m × Bool × Fin (m + 1)) := forrelationNodeDigitWeight m key.2.2
  let g (S : Finset (Fin m)) (key : Fin m × Bool × Fin (m + 1)) :=
    if key.1 ∈ S then forrelationUniformCoefficient (D key) (S.erase key.1) else 0
  have hw (key : Fin m × Bool × Fin (m + 1)) : 0 ≤ w key := by unfold w forrelationNodeDigitWeight; positivity
  have hs (key : Fin m × Bool × Fin (m + 1)) : |forrelationGroupSignedWeight key| = w key := by
    unfold forrelationGroupSignedWeight
    split_ifs <;> simp [w, abs_of_nonneg (hw key)]
  change (∑ S ∈ L, |forrelationIntervalFourierCoefficient A s S start width|) ≤ _
  calc
    _ ≤ ∑ S ∈ L, ∑ key, w key * |g S key| := by
      apply Finset.sum_le_sum
      intro S _
      rw [forrelationIntervalFourierCoefficient, forrelation_interval_grouped_fourier]
      change |∑ key, forrelationGroupSignedWeight key * g S key| ≤ _
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      simp only [abs_mul, hs, le_refl]
    _ = ∑ key, w key * ∑ S ∈ L, |g S key| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro key _
      apply mul_le_mul_of_nonneg_left _ (hw key)
      have h := erase_layer_sum_le key.1 l (fun T => |forrelationUniformCoefficient (D key) T|) (fun _ => abs_nonneg _)
      have hg (S : Finset (Fin m)) : |g S key| =
          if key.1 ∈ S then |forrelationUniformCoefficient (D key) (S.erase key.1)| else 0 := by
        by_cases hS : key.1 ∈ S <;> simp [g, hS]
      simpa only [hg, L, D, forrelationUniformCoefficient, forrelationFourierWeight] using h

/-- The padded binary weights sum to less than two at each address
and sign, so the full group weight is at most four times the dimension. -/
theorem forrelation_digit_group_total_weight_le (m : ℕ) :
    (∑ key : Fin m × Bool × Fin (m + 1), forrelationNodeDigitWeight m key.2.2) ≤ 4 * (m : ℝ) := by
  have hsum : (∑ k : Fin (m + 1), forrelationNodeDigitWeight m k) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (forrelationNodeDigitWeight m)]
    unfold forrelationNodeDigitWeight
    rw [← Finset.sum_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)]
    have he : (∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k) = 2 ^ (m + 1) - 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using geom_sum_mul (2 : ℝ) (m + 1)
    rw [he, pow_succ']
    linarith
  calc
    _ = (m : ℝ) * (2 * ∑ k : Fin (m + 1), forrelationNodeDigitWeight m k) := by
      simp [Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul, two_mul, mul_add]
    _ ≤ (m : ℝ) * (2 * 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum (by norm_num)) (by positivity)
    _ = _ := by ring

/-- Transfer a degree-l estimate on the groups to an interval estimate at
degree l+1. The small-mass groups use the common threshold p/m, and
the remaining groups contribute with their actual acceptance masses. -/
theorem forrelation_interval_fourier_weight_of_group_threshold {m r d : ℕ} (hm : 0 < m)
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (l start width : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let p := (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s)
    let q := fun key => (uniformLaw (Fin m → Bool)).expect (forrelationSeedDigitGroup A s start width key)
    let W := fun key => forrelationFourierWeight (fun _ => 0) (fun _ => by simp)
      (forrelationSeedDigitGroup A s start width key) l
    (∀ key, q key ≤ p / m → W key ≤ C * (p / m)) →
    (∀ key, p / m ≤ q key → W key ≤ C * q key) →
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = l + 1),
        |forrelationIntervalFourierCoefficient A s S start width|) ≤
      C * (4 * p + p * Real.sqrt (2 * (width : ℝ) * (1 - Real.log p))) := by
  dsimp only
  intro hsmall hlarge
  let U := uniformLaw (Fin m → Bool)
  let p := U.expect (forrelationSeedAccept A s)
  let q (key : Fin m × Bool × Fin (m + 1)) := U.expect (forrelationSeedDigitGroup A s start width key)
  let W (key : Fin m × Bool × Fin (m + 1)) :=
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedDigitGroup A s start width key) l
  let w (key : Fin m × Bool × Fin (m + 1)) := forrelationNodeDigitWeight m key.2.2
  have ha (x : Fin m → Bool) : 0 ≤ forrelationSeedAccept A s x ∧ forrelationSeedAccept A s x ≤ 1 := by
    unfold forrelationSeedAccept
    split_ifs <;> norm_num
  have hp : 0 ≤ p := Finset.sum_nonneg fun x _ => mul_nonneg (U.nonneg x) (ha x).1
  have hq (key : Fin m × Bool × Fin (m + 1)) : 0 ≤ q key := by
    unfold q FinDist.expect
    apply Finset.sum_nonneg
    intro x _
    refine mul_nonneg (U.nonneg x) ?_
    unfold forrelationSeedDigitGroup forrelationPrefixFlag
    split_ifs <;> norm_num
  have hw (key : Fin m × Bool × Fin (m + 1)) : 0 ≤ w key := by unfold w forrelationNodeDigitWeight; positivity
  have hmass : (∑ key, w key * q key) ≤ p * Real.sqrt (2 * (width : ℝ) * (1 - Real.log p)) := by
    change (∑ key, forrelationNodeDigitWeight m key.2.2 *
      (uniformLaw (Fin m → Bool)).expect (forrelationSeedDigitGroup A s start width key)) ≤ _
    rw [forrelation_seed_digit_group_mass_eq]
    exact forrelation_interval_node_abs_sum_le A s (forrelationSeedAccept A s) ha start width
  change _ ≤ C * (4 * p + p * Real.sqrt (2 * (width : ℝ) * (1 - Real.log p)))
  refine (forrelation_interval_fourier_weight_le_grouped A s l start width).trans ?_
  change (∑ key, w key * W key) ≤ _
  calc
    _ ≤ ∑ key, w key * (C * (p / m + q key)) := by
      apply Finset.sum_le_sum
      intro key _
      apply mul_le_mul_of_nonneg_left _ (hw key)
      by_cases hq' : q key ≤ p / m
      · exact (hsmall key hq').trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hq key)) hC)
      · exact (hlarge key (le_of_not_ge hq')).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (div_nonneg hp (by positivity))) hC)
    _ = C * ((∑ key, w key) * (p / m) + ∑ key, w key * q key) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      refine add_le_add ?_ hmass
      have hmul := mul_le_mul_of_nonneg_right (forrelation_digit_group_total_weight_le m)
        (div_nonneg hp (by positivity : 0 ≤ (m : ℝ)))
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
      rwa [mul_assoc, mul_comm (m : ℝ), div_mul_cancel₀ _ hm'] at hmul

end
end
end QuantumMachineLearning.Papers.MassiveData26
