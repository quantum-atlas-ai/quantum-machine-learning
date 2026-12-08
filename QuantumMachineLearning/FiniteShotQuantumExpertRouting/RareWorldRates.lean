module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RarePopulationLower
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected and worst-case rare-world lower rates

The lower instance selects its rare margin using either budget. Budgets are
charged to the lengths of the actual measurement transcripts.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The actual population budget of the common finite randomized policy in a rare world. -/
@[expose] public noncomputable def rareWorldCost {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Bool → BernoulliPolicy) (α t : ℝ) (world : Bool) : ℝ :=
  t ^ α * law.expect (fun s =>
    expectedCost (1 / 2 + if world then t else -t) (policy s true)) +
  (1 - t ^ α) * law.expect (fun s => expectedCost 1 (policy s false))

/-- The actual expected length of a randomized finite policy in a finite population. -/
@[expose] public noncomputable def RoutingPopulation.policyCost {S X : Type}
    [Fintype S] [Fintype X] (P : RoutingPopulation X)
    (law : FinDist S) (policy : S → X → BernoulliPolicy) : ℝ :=
  ∑ x, P.inputs.prob x * law.expect (fun s => expectedCost ((P.shot x).prob true) (policy s x))

/-- The rare-world charge expression is the true population expected charge. -/
public theorem rarePopulation_policyCost {S : Type} [Fintype S] (law : FinDist S)
    (policy : S → Bool → BernoulliPolicy) (α γ q t : ℝ)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : 0 < t) (hquarter : t ≤ 1 / 4) (world : Bool) :
    (rarePopulation α γ q t hα hq ht hquarter world).policyCost law policy =
      rareWorldCost law policy α t world := by
  unfold RoutingPopulation.policyCost rareWorldCost
  rw [Fintype.sum_bool, rarePopulation_prob_true, rarePopulation_prob_true]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- Every stopped transcript has nonnegative mass, including at the two deterministic means. -/
private theorem wordMass_nonneg_closed (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (bits : List Bool) :
    0 ≤ wordMass p bits := by
  unfold wordMass
  apply List.prod_nonneg
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact (binaryShotLaw p hp hp').nonneg b

/-- Endpoint shot laws have nonnegative expected charge. -/
public theorem expectedCost_nonneg_closed (policy : BernoulliPolicy) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ expectedCost p policy := by
  unfold expectedCost
  rw [← sum_leafRecord]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (wordMass_nonneg_closed p hp hp' (policy.leafRecord i).1) (Nat.cast_nonneg _)

/-- A cap on every actual transcript length is also a cap on the expected length. -/
public theorem expectedCost_le_leaf_cap (policy : BernoulliPolicy) (p cap : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hcap : ∀ i : policy.Leaf, ((policy.leafRecord i).1.length : ℝ) ≤ cap) :
    expectedCost p policy ≤ cap := by
  unfold expectedCost
  rw [← sum_leafRecord]
  calc
    _ ≤ ∑ i : policy.Leaf, wordMass p (policy.leafRecord i).1 * cap :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcap i)
        (wordMass_nonneg_closed p hp hp' _)
    _ = _ := by
      rw [← Finset.sum_mul, sum_leafRecord policy (fun w => wordMass p w.1),
        transcript_mass_sum, one_mul]

/-- The rare input alone cannot spend more than a global expected budget in the positive world. -/
public theorem rareCost_le_total {S : Type} [Fintype S] (law : FinDist S)
    (policy : S → Bool → BernoulliPolicy) (α t : ℝ) (hα : 0 ≤ α) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t ^ α * law.expect (fun s => expectedCost (1 / 2 + t) (policy s true)) ≤
      rareWorldCost law policy α t true := by
  have h : 0 ≤ law.expect (fun s => expectedCost 1 (policy s false)) :=
    Finset.sum_nonneg fun s _ =>
      mul_nonneg (law.nonneg s) (expectedCost_nonneg_closed (policy s false) 1 (by norm_num) le_rfl)
  unfold rareWorldCost
  simp only [ite_true]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one ht ht' hα)) h)

/-- Choosing the rare input at the expected-budget radius gives the expected-budget
risk exponent for some world in the explicit finite family. -/
public theorem expected_budget_rare_rate {S : Type} [Fintype S] (law : FinDist S)
    (policy : S → Bool → BernoulliPolicy) (α γ q B : ℝ) (hα : 0 < α) (hα₂ : α < 2)
    (hq : 0 ≤ q) (hB : 0 < B)
    (hquarter : (1 / (64 * B)) ^ (1 / (2 - α)) ≤ 1 / 4)
    (hcost : rareWorldCost law policy α ((1 / (64 * B)) ^ (1 / (2 - α))) true ≤ B) :
    ∃ world : Bool,
      q * (1 / (64 * B)) ^ (γ / (2 - α)) / 4 ≤
        rareWorldRegret law policy q ((1 / (64 * B)) ^ (1 / (2 - α))) γ world := by
  let t := (1 / (64 * B)) ^ (1 / (2 - α))
  have hbase : 0 < 1 / (64 * B) := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hbase _
  have hα' : 0 < 2 - α := by linarith
  have hr : t ^ (2 - α) = 1 / (64 * B) := by
    unfold t
    rw [one_div (2 - α), Real.rpow_inv_rpow hbase.le hα'.ne']
  have hb : 32 * t ^ 2 * B ≤ t ^ α := by
    have hsquare : t ^ 2 = t ^ α * t ^ (2 - α) := by
      rw [← Real.rpow_add ht, show α + (2 - α) = 2 by ring, Real.rpow_two]
    rw [hsquare, hr]
    have hhalf : 32 * (t ^ α * (1 / (64 * B))) * B = t ^ α / 2 := by
      field_simp
      norm_num
    rw [hhalf]
    linarith [Real.rpow_nonneg ht.le α]
  obtain ⟨world, hw⟩ := exists_rareWorld_regret_lower law policy α γ q t B hq ht hquarter
    ((rareCost_le_total law policy α t hα.le ht.le (hquarter.trans (by norm_num))).trans hcost) hb
  have he : t ^ γ = (1 / (64 * B)) ^ (γ / (2 - α)) := by
    dsimp [t]
    rw [← Real.rpow_mul hbase.le]
    congr 1
    ring
  exact ⟨world, by rwa [he] at hw⟩

/-- Choosing the rare input at the cap radius gives the worst-case-budget
risk exponent when every possible transcript respects the cap. -/
public theorem cap_rare_rate {S : Type} [Fintype S] (law : FinDist S)
    (policy : S → Bool → BernoulliPolicy) (α γ q M : ℝ) (hq : 0 ≤ q) (hM : 0 < M)
    (hquarter : (1 / (64 * M)) ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hcap : ∀ s (i : (policy s true).Leaf), (((policy s true).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ world : Bool,
      q * (1 / (64 * M)) ^ (γ / 2) / 4 ≤
        rareWorldRegret law policy q ((1 / (64 * M)) ^ (1 / 2 : ℝ)) γ world := by
  let t := (1 / (64 * M)) ^ (1 / 2 : ℝ)
  have hbase : 0 < 1 / (64 * M) := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hbase _
  have hcap' : law.expect (fun s => expectedCost (1 / 2 + t) (policy s true)) ≤ M := by
    calc
      _ ≤ ∑ s, law.prob s * M := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left
          (expectedCost_le_leaf_cap (policy s true) (1 / 2 + t) M
            (by linarith) (by linarith) (hcap s)) (law.nonneg s)
      _ = _ := by rw [← Finset.sum_mul, law.sum_one, one_mul]
  have hsquare : t ^ 2 = 1 / (64 * M) := by
    rw [← Real.rpow_two]
    dsimp [t]
    rw [one_div (2 : ℝ), Real.rpow_inv_rpow hbase.le (by norm_num)]
  have hb : 32 * t ^ 2 * (t ^ α * M) ≤ t ^ α := by
    rw [hsquare]
    have hhalf : 32 * (1 / (64 * M)) * (t ^ α * M) = t ^ α / 2 := by
      field_simp
      norm_num
    rw [hhalf]
    linarith [Real.rpow_nonneg ht.le α]
  obtain ⟨world, hw⟩ := exists_rareWorld_regret_lower law policy α γ q t (t ^ α * M) hq ht hquarter
    (mul_le_mul_of_nonneg_left hcap' (Real.rpow_nonneg ht.le _)) hb
  have he : t ^ γ = (1 / (64 * M)) ^ (γ / 2) := by
    dsimp [t]
    rw [← Real.rpow_mul hbase.le]
    congr 1
    ring
  exact ⟨world, by rwa [he] at hw⟩

/-- The larger of the two budget lower rates is attained in an explicit admissible population.
The policy can depend on the visible rare radius, while both worlds at that radius have the
same policy and seed law. -/
public theorem exists_joint_rare_rate {S : Type} [Fintype S] (law : FinDist S)
    (policy : ℝ → S → Bool → BernoulliPolicy) (α γ q C₀ C₁ B M : ℝ)
    (hα : 0 < α) (hα₂ : α < 2) (hαγ : α ≤ γ) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hC₀ : (2 : ℝ) ^ α ≤ C₀) (hC₁ : q ≤ C₁) (hB : 0 < B) (hM : 0 < M)
    (hquarterB : (1 / (64 * B)) ^ (1 / (2 - α)) ≤ 1 / 4)
    (hquarterM : (1 / (64 * M)) ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hcost : ∀ (t : ℝ) (ht : 0 < t) (htq : t ≤ 1 / 4) (w : Bool),
      (rarePopulation α γ q t hα hq ht htq w).policyCost law (policy t) ≤ B)
    (hcap : ∀ (t : ℝ) (s : S) (x : Bool) (i : (policy t s x).Leaf),
      (((policy t s x).leafRecord i).1.length : ℝ) ≤ M) :
    ∃ (t : ℝ) (ht : 0 < t) (htq : t ≤ 1 / 4) (w : Bool),
      let P := rarePopulation α γ q t hα hq ht htq w
      (∀ x, P.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α) ∧
      (∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) ∧
      P.policyCost law (policy t) ≤ B ∧
      q * max ((1 / (64 * B)) ^ (γ / (2 - α))) ((1 / (64 * M)) ^ (γ / 2)) / 4 ≤
        P.policyRegret law (policy t) := by
  let tB := (1 / (64 * B)) ^ (1 / (2 - α))
  let tM := (1 / (64 * M)) ^ (1 / 2 : ℝ)
  let rB := (1 / (64 * B)) ^ (γ / (2 - α))
  let rM := (1 / (64 * M)) ^ (γ / 2)
  suffices ∃ (t : ℝ) (ht : 0 < t) (_ : t ≤ 1 / 4) (w : Bool),
      q * max rB rM / 4 ≤ rareWorldRegret law (policy t) q t γ w by
    obtain ⟨t, ht, htq, w, hw⟩ := this
    refine ⟨t, ht, htq, w, rarePopulation_penalty_le_one α γ q t hα hαγ hq hq₁ ht htq w,
      rarePopulation_unweighted_tail α γ q t C₀ hα hq ht htq hC₀ w,
      rarePopulation_weighted_tail α γ q t C₁ hα (hα.trans_le hαγ) hq ht htq hC₁ w,
      hcost t ht htq w, ?_⟩
    rw [rarePopulation_policyRegret]
    exact hw
  by_cases hr : rM ≤ rB
  · have htB : 0 < tB := Real.rpow_pos_of_pos (by positivity) _
    have hb := hcost tB htB hquarterB true
    rw [rarePopulation_policyCost] at hb
    obtain ⟨w, hw⟩ := expected_budget_rare_rate law (policy tB) α γ q B hα hα₂ hq hB
      hquarterB hb
    exact ⟨tB, htB, hquarterB, w, by rw [max_eq_left hr]; exact hw⟩
  · have htM : 0 < tM := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨w, hw⟩ := cap_rare_rate law (policy tM) α γ q M hq hM hquarterM
      (fun s i => hcap tM s true i)
    exact ⟨tM, htM, hquarterM, w, by rw [max_eq_right (le_of_not_ge hr)]; exact hw⟩

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
