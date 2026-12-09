module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBooleanFourierBound
import Qatlib.Concepts.QueryComplexity.DegreeMethod.DegreeVariableDependence
import Qatlib.Concepts.ProbabilityCore.DistributionAA.CubeSliceCoupling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Uniform path identities for adaptive decision trees

Unqueried bits can be flipped without changing a transcript. This gives
cancellation for Fourier characters off the queried support and a
conditional exponential estimate for sums of fresh replies with weights
chosen from the previous replies.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree transcript)
open Qatlib.Papers.KForrelation20.MainResults (toSign)
open Qatlib.Concepts.ProbabilityCore.DistributionAA (cubeFlip cube_flip_involution)
open Qatlib.Concepts.QueryComplexity.DegreeMethod.DegreeVariableDependence
open Qatlib.Concepts.ShadowModels.BooleanCubeFourier (cubeChar)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (expect_const_mul expect_sum)
open scoped Classical

noncomputable section
@[expose] public section

/-- The set of addresses actually queried on an input up to a given step. -/
def forrelationQueriedAddresses {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) : ℕ → Finset (Fin m)
  | 0 => ∅
  | n + 1 => insert (A.query s (transcript A s x n)) (forrelationQueriedAddresses A s x n)

/-- Repeated queries do not increase the number of distinct addresses. -/
theorem forrelation_queried_addresses_card_le {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) : (forrelationQueriedAddresses A s x n).card ≤ n := by
  induction n with
  | zero => simp [forrelationQueriedAddresses]
  | succ n ih =>
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

/-- The queried coordinates determine both the transcript and its queried set. -/
theorem forrelation_transcript_agrees_on_queries {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x y : Fin m → Bool) (n : ℕ)
    (h : ∀ i ∈ forrelationQueriedAddresses A s x n, x i = y i) :
    transcript A s x n = transcript A s y n ∧
      forrelationQueriedAddresses A s x n = forrelationQueriedAddresses A s y n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hp : ∀ i ∈ forrelationQueriedAddresses A s x n, x i = y i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ht, hq⟩ := ih hp
    have hi := h _ (Finset.mem_insert_self _ _)
    exact ⟨by rw [transcript, transcript, ← ht, hi], by rw [forrelationQueriedAddresses,
      forrelationQueriedAddresses, ht, hq]⟩

private theorem flip_agrees_on_queries {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) (n : ℕ) (i : Fin m)
    (hi : i ∉ forrelationQueriedAddresses A s x n) :
    transcript A s x n = transcript A s (cubeFlip x i) n ∧
      forrelationQueriedAddresses A s x n = forrelationQueriedAddresses A s (cubeFlip x i) n := by
  refine forrelation_transcript_agrees_on_queries A s x _ n fun j hj => ?_
  have hj' : j ≠ i := fun he => hi (he ▸ hj)
  simp [cubeFlip, hj']

@[nolint unusedArguments]
private theorem uniform_expect_comp {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (e : X ≃ X) (f : X → ℝ) : (uniformLaw X).expect (fun x => f (e x)) = (uniformLaw X).expect f := by
  exact e.sum_comp (fun x => (uniformLaw X).prob x * f x)

/-- At zero bias the product-law coefficient is the uniform character expectation. -/
theorem forrelation_uniform_coeff_expect {m : ℕ} (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) :
    forrelationFourierCoefficient (fun _ => 0) (fun _ => by simp) f S =
      (uniformLaw (Fin m → Bool)).expect (fun x => f x * cubeChar S x) := by
  have hp (x : Fin m → Bool) :
      (∏ i : Fin m, (forrelationRoundSign 0 (by simp)).prob (x i)) = (uniformLaw (Fin m → Bool)).prob x := by
    have ha (i : Fin m) : (forrelationRoundSign 0 (by simp)).prob (x i) = (2 : ℝ)⁻¹ := by
      cases x i <;> norm_num [forrelationRoundSign]
    simp [ha, Finset.prod_const, uniformLaw]
  have hc (x : Fin m → Bool) : (∏ i, forrelationFourierFactor 0 (i ∈ S) (x i)) = cubeChar S x := by
    simp only [forrelationFourierFactor, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, div_one]
    rw [Finset.prod_ite_mem_eq]
    rfl
  unfold forrelationFourierCoefficient forrelationProductFourierCoefficient FinDist.expect
  simp only [hp, hc]

private theorem min_eq_of_eq {m : ℕ} {S T : Finset (Fin m)}
    (hS : S.Nonempty) (hT : T.Nonempty) (h : S = T) : S.min' hS = T.min' hT := by
  subst T
  rfl

/-- A function of the history has zero character expectation on paths
that leave a tested address unqueried. -/
theorem forrelation_history_character_eq_of_queries {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (n : ℕ) (f : List Bool → ℝ) (S : Finset (Fin m)) :
    (uniformLaw (Fin m → Bool)).expect (fun x => f (transcript A s x n) * cubeChar S x) =
      (uniformLaw (Fin m → Bool)).expect (fun x => if S ⊆ forrelationQueriedAddresses A s x n then
        f (transcript A s x n) * cubeChar S x else 0) := by
  let U := uniformLaw (Fin m → Bool)
  let q := fun x => forrelationQueriedAddresses A s x n
  let g (x : Fin m → Bool) := f (transcript A s x n) * cubeChar S x
  let bad (x : Fin m → Bool) := if S ⊆ q x then 0 else g x
  have hnonempty (Q : Finset (Fin m)) (h : ¬ S ⊆ Q) : (S \ Q).Nonempty := by
    obtain ⟨i, hi, hQ⟩ := Finset.not_subset.mp h
    exact ⟨i, Finset.mem_sdiff.mpr ⟨hi, hQ⟩⟩
  let flip (x : Fin m → Bool) :=
    if h : S ⊆ q x then x else cubeFlip x ((S \ q x).min' (hnonempty _ h))
  have ha (x : Fin m → Bool) (hx : ¬ S ⊆ q x) :
      transcript A s x n = transcript A s (flip x) n ∧ q x = q (flip x) := by
    have hi := Finset.mem_sdiff.mp (Finset.min'_mem (S \ q x) (hnonempty _ hx))
    unfold flip
    rw [dite_eq_right hx]
    exact flip_agrees_on_queries A s x n _ hi.2
  have hflip : Function.Involutive flip := by
    intro x
    by_cases hx : S ⊆ q x
    · have he : flip x = x := dite_eq_left hx
      rw [he, he]
    · obtain ⟨_, hq⟩ := ha x hx
      have hy : ¬ S ⊆ q (flip x) := by rwa [← hq]
      calc
        flip (flip x) = cubeFlip (flip x) ((S \ q (flip x)).min' (hnonempty _ hy)) := dite_eq_right hy
        _ = cubeFlip (flip x) ((S \ q x).min' (hnonempty _ hx)) := by
          congr 1
          apply min_eq_of_eq
          exact congrArg (fun T => S \ T) hq.symm
        _ = x := by
          conv_lhs => enter [1]; rw [show flip x = _ from dite_eq_right hx]
          exact cube_flip_involution _ _
  let e := hflip.toPerm flip
  have hb (x) : bad (e x) = -bad x := by
    by_cases hx : S ⊆ q x
    · have he : flip x = x := dite_eq_left hx
      change bad (flip x) = -bad x
      rw [he]
      simp [bad, hx]
    · obtain ⟨ht, hq⟩ := ha x hx
      have hy : ¬ S ⊆ q (flip x) := by rwa [← hq]
      change bad (flip x) = -bad x
      simp only [bad, ite_eq_right hx, ite_eq_right hy, g, ← ht]
      have hi := (Finset.mem_sdiff.mp (Finset.min'_mem (S \ q x) (hnonempty _ hx))).1
      rw [show flip x = _ from dite_eq_right hx, cubeChar_flip, ite_eq_left hi]
      ring
  have hs : U.expect bad = 0 := by
    have he := uniform_expect_comp e bad
    simp only [hb, FinDist.expect, mul_neg, Finset.sum_neg_distrib] at he
    change -(U.expect bad) = U.expect bad at he
    linarith
  change U.expect g = _
  have hsum : U.expect g = U.expect (fun x => if S ⊆ q x then g x else 0) + U.expect bad := by
    unfold FinDist.expect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : S ⊆ q x <;> simp [bad, hx]
  simpa only [hs, add_zero] using hsum

/-- Only paths that query the whole support can contribute to a seed's character expectation. -/
theorem forrelation_seed_character_eq_of_queries {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (S : Finset (Fin m)) :
    (uniformLaw (Fin m → Bool)).expect
        (fun x => (if A.output s (transcript A s x d) then 1 else 0) * cubeChar S x) =
      (uniformLaw (Fin m → Bool)).expect
        (fun x => if S ⊆ forrelationQueriedAddresses A s x d then
          (if A.output s (transcript A s x d) then 1 else 0) * cubeChar S x else 0) :=
  forrelation_history_character_eq_of_queries A s d (fun h => if A.output s h then 1 else 0) S

/-- The uniform Fourier coefficient can be computed using only paths that
query every tested coordinate. The formula includes the actual random seed weights. -/
theorem forrelation_tree_uniform_fourier_queries {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (S : Finset (Fin m)) :
    forrelationFourierCoefficient (fun _ => 0) (fun _ => by simp) A.acceptProb S =
      ∑ s, A.weight s * (uniformLaw (Fin m → Bool)).expect
        (fun x => if S ⊆ forrelationQueriedAddresses A s x d then
          (if A.output s (transcript A s x d) then 1 else 0) * cubeChar S x else 0) := by
  rw [forrelation_uniform_coeff_expect]
  simp_rw [← forrelation_seed_character_eq_of_queries]
  unfold RandDecisionTree.acceptProb FinDist.expect
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by ring

/-- Any Fourier level above the actual query budget has zero uniform weight. -/
theorem forrelation_uniform_fourier_weight_eq_zero_of_depth_lt {m r d l : ℕ}
    (A : RandDecisionTree (Fin m) r d) (hl : d < l) :
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) A.acceptProb l = 0 := by
  unfold forrelationFourierWeight
  apply Finset.sum_eq_zero
  intro S hS
  have hSL : S.card = l := (Finset.mem_filter.mp hS).2
  have hn (s) (x) : ¬ S ⊆ forrelationQueriedAddresses A s x d := by
    intro h
    have hh := (Finset.card_le_card h).trans (forrelation_queried_addresses_card_le A s x d)
    omega
  simp [forrelation_tree_uniform_fourier_queries, hn, FinDist.expect]

/-- Sum the signs at fresh queries with the weight chosen from the earlier replies. -/
def forrelationFreshQueryScore {m r d : ℕ} (A : RandDecisionTree (Fin m) r d) (s : Fin r)
    (a : List Bool → ℝ) (x : Fin m → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      let p := transcript A s x n
      let i := A.query s p
      forrelationFreshQueryScore A s a x n +
        if i ∈ forrelationQueriedAddresses A s x n then 0 else a p * toSign (x i)

private theorem score_agrees_on_queries {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (a : List Bool → ℝ) (x y : Fin m → Bool) (n : ℕ)
    (h : ∀ i ∈ forrelationQueriedAddresses A s x n, x i = y i) :
    forrelationFreshQueryScore A s a x n = forrelationFreshQueryScore A s a y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : ∀ i ∈ forrelationQueriedAddresses A s x n, x i = y i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ht, hq⟩ := forrelation_transcript_agrees_on_queries A s x y n hp
    have hi := h _ (Finset.mem_insert_self _ _)
    simp only [forrelationFreshQueryScore]
    rw [ih hp, ← ht, ← hq, hi]

private def freshReplyFlip {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) (x : Fin m → Bool) : Fin m → Bool :=
  let i := A.query s (transcript A s x n)
  if i ∈ forrelationQueriedAddresses A s x n then x else cubeFlip x i

private theorem freshReplyFlip_involutive {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (n : ℕ) : Function.Involutive (freshReplyFlip A s n) := by
  intro x
  let i := A.query s (transcript A s x n)
  by_cases hi : i ∈ forrelationQueriedAddresses A s x n
  · have he : freshReplyFlip A s n x = x := ite_eq_left hi
    rw [he, he]
  · have he : freshReplyFlip A s n x = cubeFlip x i := ite_eq_right hi
    obtain ⟨ht, hq⟩ := flip_agrees_on_queries A s x n i hi
    rw [he]
    unfold freshReplyFlip
    dsimp only
    rw [← ht, ← hq, ite_eq_right hi]
    exact cube_flip_involution _ _

/-- The set of queried addresses grows along a transcript. -/
theorem forrelation_queried_addresses_mono {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) : Monotone (forrelationQueriedAddresses A s x) := by
  apply monotone_nat_of_le_succ
  intro n i hi
  exact Finset.mem_insert_of_mem hi

/-- Each step of an interval contributes at most the exponential moment
of a fair sign, even when the score starts after an earlier transcript. -/
theorem forrelation_fresh_query_interval_exp_le {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (a : List Bool → ℝ) (ha : ∀ p, |a p| ≤ 1) (t : ℝ) (start width : ℕ) :
    (uniformLaw (Fin m → Bool)).expect (fun x => Real.exp (t *
      (forrelationFreshQueryScore A s a x (start + width) - forrelationFreshQueryScore A s a x start))) ≤
        Real.exp ((width : ℝ) * (t ^ 2 / 2)) := by
  let U := uniformLaw (Fin m → Bool)
  induction width with
  | zero =>
    simp only [Nat.add_zero, sub_self, mul_zero, Nat.cast_zero, zero_mul, Real.exp_zero]
    exact (FinDist.expect_const U 1).le
  | succ width ih =>
    let n := start + width
    let e := (freshReplyFlip_involutive A s n).toPerm (freshReplyFlip A s n)
    let score (x : Fin m → Bool) (j : ℕ) := forrelationFreshQueryScore A s a x j
    let g (x : Fin m → Bool) := Real.exp (t * (score x (n + 1) - score x start))
    let f (x : Fin m → Bool) := Real.exp (t * (score x n - score x start))
    let c := Real.exp (t ^ 2 / 2)
    let u (x : Fin m → Bool) :=
      let p := transcript A s x n
      let i := A.query s p
      if i ∈ forrelationQueriedAddresses A s x n then 0 else a p * toSign (x i)
    have hg (x) : g x = f x * Real.exp (t * u x) := by
      have hstep : score x (n + 1) = score x n + u x := rfl
      unfold g f
      rw [hstep, show score x n + u x - score x start = score x n - score x start + u x by ring,
        mul_add, Real.exp_add]
    have hpair (x : Fin m → Bool) : (g x + g (e x)) / 2 ≤ c * f x := by
      let i := A.query s (transcript A s x n)
      by_cases hi : i ∈ forrelationQueriedAddresses A s x n
      · have he : e x = x := ite_eq_left hi
        have hu : u x = 0 := ite_eq_left hi
        rw [he, hg, hu, mul_zero, Real.exp_zero, mul_one, ← two_mul,
          mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp (by positivity))
      · have he : e x = cubeFlip x i := ite_eq_right hi
        obtain ⟨ht, hq⟩ := flip_agrees_on_queries A s x n i hi
        have hscores (j : ℕ) (hj : j ≤ n) : score (e x) j = score x j := by
          rw [he]
          symm
          apply score_agrees_on_queries A s a x (cubeFlip x i) j
          intro p hp
          have hpn := forrelation_queried_addresses_mono A s x hj hp
          have hp' : p ≠ i := fun h => hi (h ▸ hpn)
          simp [cubeFlip, hp']
        have hf : f (e x) = f x := by
          unfold f
          rw [hscores n le_rfl, hscores start (Nat.le_add_right _ _)]
        have hs : toSign (cubeFlip x i i) = -toSign (x i) := by
          cases hx : x i <;> simp [cubeFlip, toSign, hx]
        have hu : u (e x) = -u x := by
          unfold u
          simp only [he, ← ht, ← hq, i, ite_eq_right hi, hs, mul_neg]
        let z := t * u x
        have hz : z ^ 2 ≤ t ^ 2 := by
          have h : |z| ≤ |t| := by
            have hsign : |toSign (x i)| = 1 := by cases x i <;> norm_num [toSign]
            have hux : u x = a (transcript A s x n) * toSign (x i) := ite_eq_right hi
            simp only [z, hux, abs_mul, hsign, mul_one]
            exact mul_le_of_le_one_right (abs_nonneg t) (ha _)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) h 2
        calc
          _ = f x * Real.cosh z := by rw [hg x, hg (e x), hf, hu, mul_neg, Real.cosh_eq]; dsimp only [z]; ring
          _ ≤ f x * c := mul_le_mul_of_nonneg_left
            ((Real.cosh_le_exp_half_sq z).trans (Real.exp_le_exp.mpr (by linarith only [hz]))) (Real.exp_nonneg _)
          _ = _ := mul_comm _ _
    have he := uniform_expect_comp e g
    have hmean : U.expect (fun x => (g x + g (e x)) / 2) = U.expect g := by
      unfold FinDist.expect at he ⊢
      calc
        _ = ((∑ x, U.prob x * g x) + ∑ x, U.prob x * g (e x)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [he]; ring
    change U.expect g ≤ _
    calc
      _ = U.expect (fun x => (g x + g (e x)) / 2) := hmean.symm
      _ ≤ U.expect (fun x => c * f x) := by
        unfold FinDist.expect
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpair x) (U.nonneg x)
      _ = c * U.expect f := expect_const_mul U c f
      _ ≤ c * Real.exp ((width : ℝ) * (t ^ 2 / 2)) := mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- The adaptive score obeys the exponential bound for one fair sign
per query. Repeated addresses contribute zero. -/
theorem forrelation_fresh_query_score_exp_le {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (a : List Bool → ℝ) (ha : ∀ p, |a p| ≤ 1) (t : ℝ) (n : ℕ) :
    (uniformLaw (Fin m → Bool)).expect (fun x => Real.exp (t * forrelationFreshQueryScore A s a x n)) ≤
      Real.exp ((n : ℝ) * (t ^ 2 / 2)) := by
  simpa only [Nat.zero_add, forrelationFreshQueryScore, sub_zero] using
    forrelation_fresh_query_interval_exp_le A s a ha t 0 n

private theorem uniform_tilt_le {m : ℕ} (f g : (Fin m → Bool) → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (t C : ℝ)
    (hp : 0 < (uniformLaw (Fin m → Bool)).expect g)
    (hmoment : (uniformLaw (Fin m → Bool)).expect (fun x => Real.exp (t * f x)) ≤ Real.exp C) :
    t * ((uniformLaw (Fin m → Bool)).expect (fun x => g x * f x) /
        (uniformLaw (Fin m → Bool)).expect g) ≤
      C - Real.log ((uniformLaw (Fin m → Bool)).expect g) := by
  let U := uniformLaw (Fin m → Bool)
  let p := U.expect g
  let w (x : Fin m → Bool) := U.prob x * g x / p
  have hw : ∑ x, w x = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hp.ne'
  have h₁ : (∑ x, w x * (t * f x)) = t * (U.expect (fun x => g x * f x) / p) := by
    simp only [FinDist.expect, Finset.sum_div, Finset.mul_sum, w]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : (∑ x, w x * Real.exp (t * f x)) ≤ U.expect (fun x => Real.exp (t * f x)) / p := by
    unfold FinDist.expect
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    dsimp only [w]
    have h := mul_le_mul_of_nonneg_left (hg x).2 (U.nonneg x)
    simpa only [div_mul_eq_mul_div, mul_one] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)) hp.le
  apply Real.exp_le_exp.mp
  rw [Real.exp_sub, Real.exp_log hp, ← h₁]
  have hJ : Real.exp (∑ x, w x * (t * f x)) ≤ ∑ x, w x * Real.exp (t * f x) := by
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (p := fun x => t * f x) (fun x _ => div_nonneg (mul_nonneg (U.nonneg x) (hg x).1) hp.le)
      hw (fun _ _ => Set.mem_univ _)
  exact hJ.trans <| h₂.trans <|
    div_le_div_of_nonneg_right hmoment hp.le

/-- Conditioning by any finite acceptance weight in the unit interval
costs its log inverse mass in the exponential estimate. -/
theorem forrelation_fresh_query_score_tilt_le {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (a : List Bool → ℝ) (ha : ∀ p, |a p| ≤ 1)
    (g : (Fin m → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (t : ℝ) (n : ℕ) (hp : 0 < (uniformLaw (Fin m → Bool)).expect g) :
    t * ((uniformLaw (Fin m → Bool)).expect (fun x => g x * forrelationFreshQueryScore A s a x n) /
        (uniformLaw (Fin m → Bool)).expect g) ≤
      (n : ℝ) * (t ^ 2 / 2) - Real.log ((uniformLaw (Fin m → Bool)).expect g) :=
  uniform_tilt_le _ g hg t _ hp (forrelation_fresh_query_score_exp_le A s a ha t n)

private theorem fresh_score_address_weight {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (a : Fin m → ℝ) (x : Fin m → Bool) (n : ℕ) :
    forrelationFreshQueryScore A s (fun p => a (A.query s p)) x n =
      ∑ i ∈ forrelationQueriedAddresses A s x n, a i * toSign (x i) := by
  induction n with
  | zero => simp [forrelationFreshQueryScore, forrelationQueriedAddresses]
  | succ n ih =>
    let q := A.query s (transcript A s x n)
    simp only [forrelationFreshQueryScore, forrelationQueriedAddresses, ih]
    change _ + (if q ∈ forrelationQueriedAddresses A s x n then 0 else a q * toSign (x q)) = _
    by_cases hq : q ∈ forrelationQueriedAddresses A s x n
    · rw [ite_eq_left hq, Finset.insert_eq_of_mem hq, add_zero]
    · rw [ite_eq_right hq, Finset.sum_insert hq, add_comm]

/-- A seed's first-level weight is an accepted sum of fresh replies,
with one fixed sign chosen for each queried coordinate. -/
theorem forrelation_seed_first_fourier_eq_fresh_score {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) :
    ∃ a : Fin m → ℝ, (∀ i, |a i| = 1) ∧
      forrelationFourierWeight (fun _ => 0) (fun _ => by simp)
        (fun x => if A.output s (transcript A s x d) then 1 else 0) 1 =
      (uniformLaw (Fin m → Bool)).expect (fun x =>
        (if A.output s (transcript A s x d) then 1 else 0) *
          forrelationFreshQueryScore A s (fun p => a (A.query s p)) x d) := by
  let U := uniformLaw (Fin m → Bool)
  let g (x : Fin m → Bool) : ℝ := if A.output s (transcript A s x d) then 1 else 0
  let c (i : Fin m) := forrelationUniformCoefficient g {i}
  let a (i : Fin m) : ℝ := if 0 ≤ c i then 1 else -1
  refine ⟨a, fun i => ?_, ?_⟩
  · unfold a
    split_ifs <;> norm_num
  have ha (i : Fin m) : |c i| = a i * c i := by
    by_cases h : 0 ≤ c i
    · simp [a, h, abs_of_nonneg h]
    · simp [a, h, abs_of_neg (lt_of_not_ge h)]
  have hc (i : Fin m) : c i = U.expect (fun x => g x *
      (if i ∈ forrelationQueriedAddresses A s x d then toSign (x i) else 0)) := by
    unfold c forrelationUniformCoefficient
    rw [forrelation_uniform_coeff_expect, forrelation_seed_character_eq_of_queries]
    apply congrArg U.expect
    funext x
    by_cases hi : i ∈ forrelationQueriedAddresses A s x d <;> simp [hi, g, cubeChar, toSign]
  have hfilter : (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = 1) =
      (Finset.univ : Finset (Fin m)).powersetCard 1 := by ext S; simp [Finset.mem_powersetCard]
  change forrelationFourierWeight (fun _ => 0) (fun _ => by simp) g 1 = _
  unfold forrelationFourierWeight
  rw [hfilter, Finset.powersetCard_one, Finset.sum_map]
  change (∑ i, |c i|) = _
  calc
    (∑ i, |c i|) = ∑ i, a i * c i := Finset.sum_congr rfl fun i _ => ha i
    _ = ∑ i, U.expect (fun x => a i * (g x *
        (if i ∈ forrelationQueriedAddresses A s x d then toSign (x i) else 0))) := by
      simp only [hc, expect_const_mul]
    _ = _ := by
      rw [← expect_sum]
      apply congrArg U.expect
      funext x
      rw [fresh_score_address_weight, Finset.mul_sum]
      have hset : (Finset.univ.filter fun i => i ∈ forrelationQueriedAddresses A s x d) =
          forrelationQueriedAddresses A s x d := by ext i; simp
      simp only [mul_ite, mul_zero, ← Finset.sum_filter, hset]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Conditioning a fresh-query score on an acceptance weight bounds its
mean by the width of the specified interval and the acceptance mass. -/
theorem forrelation_fresh_query_interval_conditioned_le {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (a : List Bool → ℝ) (ha : ∀ p, |a p| ≤ 1)
    (g : (Fin m → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (start width : ℕ) :
    let p := (uniformLaw (Fin m → Bool)).expect g
    (uniformLaw (Fin m → Bool)).expect (fun x => g x *
      (forrelationFreshQueryScore A s a x (start + width) - forrelationFreshQueryScore A s a x start)) ≤
        p * Real.sqrt (2 * (width : ℝ) * (1 - Real.log p)) := by
  dsimp only
  let U := uniformLaw (Fin m → Bool)
  let p := U.expect g
  let f (x : Fin m → Bool) :=
    forrelationFreshQueryScore A s a x (start + width) - forrelationFreshQueryScore A s a x start
  let v := U.expect (fun x => g x * f x)
  change v ≤ p * Real.sqrt (2 * (width : ℝ) * (1 - Real.log p))
  have hp_nonneg : 0 ≤ p := Finset.sum_nonneg fun x _ => mul_nonneg (U.nonneg x) (hg x).1
  have hp_one : p ≤ 1 := by
    calc
      p ≤ U.expect (fun _ => 1) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hg x).2 (U.nonneg x)
      _ = 1 := FinDist.expect_const U 1
  by_cases hp : 0 < p
  · by_cases hd : width = 0
    · subst width
      simp [v, f, FinDist.expect]
    · have hd' : (0 : ℝ) < width := by exact_mod_cast Nat.pos_of_ne_zero hd
      let L := 1 - Real.log p
      have hL : 0 < L := sub_pos.mpr ((Real.log_nonpos hp.le hp_one).trans_lt zero_lt_one)
      let t := Real.sqrt (2 * L / (width : ℝ))
      have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht₂ : t ^ 2 = 2 * L / (width : ℝ) := Real.sq_sqrt (by positivity)
      have hm : (width : ℝ) * t ^ 2 = 2 * L := by
        rw [ht₂, ← mul_div_assoc, mul_div_cancel_left₀ _ hd'.ne']
      have htilt : t * (v / p) ≤ (width : ℝ) * (t ^ 2 / 2) - Real.log p :=
        uniform_tilt_le f g hg t _ hp (forrelation_fresh_query_interval_exp_le A s a ha t start width)
      have hv : v / p ≤ (width : ℝ) * t := by
        apply le_of_mul_le_mul_left ?_ ht
        have hL' : L = 1 - Real.log p := rfl
        nlinarith only [htilt, hm, hL']
      have hR : Real.sqrt (2 * (width : ℝ) * L) = (width : ℝ) * t := by
        have hsq : 2 * (width : ℝ) * L = ((width : ℝ) * t) ^ 2 := by
          calc
            _ = (width : ℝ) * ((width : ℝ) * t ^ 2) := by rw [hm]; ring
            _ = _ := by ring
        rw [hsq, Real.sqrt_sq (by positivity)]
      rw [hR, mul_comm p]
      exact (div_le_iff₀ hp).mp hv
  · have hp₀ : p = 0 := le_antisymm (not_lt.mp hp) hp_nonneg
    have hzero (x) : U.prob x * g x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (U.nonneg x) (hg x).1)).mp hp₀
        x (Finset.mem_univ x)
    have hv : v = 0 := by
      simp only [v, FinDist.expect, ← mul_assoc, hzero, zero_mul, Finset.sum_const_zero]
    rw [hv, hp₀, zero_mul]

/-- Tal's first-level inequality for one deterministic seed, with an
explicit constant and the actual uniform acceptance probability. -/
theorem forrelation_seed_first_fourier_weight_le {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) :
    let g : (Fin m → Bool) → ℝ := fun x => if A.output s (transcript A s x d) then 1 else 0
    let p := (uniformLaw (Fin m → Bool)).expect g
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) g 1 ≤
      p * Real.sqrt (2 * (d : ℝ) * (1 - Real.log p)) := by
  dsimp only
  let U := uniformLaw (Fin m → Bool)
  let g : (Fin m → Bool) → ℝ := fun x => if A.output s (transcript A s x d) then 1 else 0
  let p := U.expect g
  change forrelationFourierWeight (fun _ => 0) (fun _ => by simp) g 1 ≤ _
  obtain ⟨a, ha, hw⟩ := forrelation_seed_first_fourier_eq_fresh_score A s
  let f := fun x => forrelationFreshQueryScore A s (fun h => a (A.query s h)) x d
  let v := U.expect (fun x => g x * f x)
  change forrelationFourierWeight (fun _ => 0) (fun _ => by simp) g 1 = v at hw
  rw [hw]
  change v ≤ p * Real.sqrt (2 * (d : ℝ) * (1 - Real.log p))
  have hg (x) : 0 ≤ g x ∧ g x ≤ 1 := by unfold g; split_ifs <;> norm_num
  simpa only [Nat.zero_add, forrelationFreshQueryScore, sub_zero] using
    forrelation_fresh_query_interval_conditioned_le A s _ (fun _ => (ha _).le) g hg 0 d

end
end
end QuantumMachineLearning.Papers.MassiveData26
