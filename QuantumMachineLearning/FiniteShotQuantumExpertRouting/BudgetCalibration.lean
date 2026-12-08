module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.PopulationRouting
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Choosing the stopping stage for both shot budgets

The terminal stage is the last whose threshold is at least the larger of
the two required scales. Its actual output, expected charge, and pointwise
cap are inherited from the same executable stopping algorithm.

-/

open scoped BigOperators Classical

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Every positive feasible radius lies below a terminal threshold less than twice the radius. -/
public theorem exists_terminal_near (r : ℝ) (hr : 0 < r) (hbase : r ≤ marginThreshold 0) :
    ∃ K : ℕ, r ≤ marginThreshold K ∧ marginThreshold K < 2 * r := by
  have hex : ∃ j : ℕ, marginThreshold j < r := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / r) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    have hpow : (0 : ℝ) < 2 ^ (j + 2) := by positivity
    unfold marginThreshold
    apply (div_lt_iff₀ hpow).mpr
    have hh : 1 < (2 : ℝ) ^ j * r := (div_lt_iff₀ hr).mp hj
    have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ < (2 : ℝ) ^ j * r := hh
      _ ≤ (2 : ℝ) ^ (j + 2) * r := mul_le_mul_of_nonneg_right hle hr.le
      _ = _ := mul_comm _ _
  have hfind := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro hzero
    rw [hzero] at hfind
    exact (not_lt_of_ge hbase) hfind
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hge : r ≤ marginThreshold K :=
    le_of_not_gt (Nat.find_min hex (by rw [hK]; exact Nat.lt_succ_self K))
  have hlt : marginThreshold (K + 1) < r := by simpa [hK] using hfind
  exact ⟨K, hge, by rw [marginThreshold_succ]; linarith⟩

namespace RoutingPopulation

variable {X : Type} [Fintype X]

/-- The budget coefficient is positive for every exponent strictly below two. -/
public theorem shotCoefficient_pos (C s : ℝ) (hs : s < 2) : 0 < shotCoefficient C s := by
  have hratio : (2 : ℝ) ^ (s - 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hR : 0 < reachCoefficient C s :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) s).trans_le (le_max_left _ _)
  exact mul_pos hR (one_div_pos.mpr (pow_pos (sub_pos.mpr hratio) _))

/-- The integrated regret coefficient is nonnegative. -/
public theorem regretCoefficient_nonneg (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) :
    0 ≤ regretCoefficient C s := by
  unfold regretCoefficient
  apply mul_nonneg (by positivity)
  exact tsum_nonneg (fun r => by unfold earlyDiscount; split <;> positivity)

/-- The worst-case cap is the inverse square of the terminal margin threshold. -/
public theorem usedShots_le_inv_threshold_sq (K : ℕ) (bits : ℕ → Bool) :
    (usedShots K bits : ℝ) ≤ 1 / marginThreshold K ^ 2 := by
  have h : (stageShots K K : ℝ) * marginThreshold K ^ 2 = 1 := by
    simpa [remainingWeight] using stageShots_mul_threshold_sq K K
  apply (le_div_iff₀ (pow_pos (marginThreshold_pos K) 2)).mpr
  calc
    _ ≤ (stageShots K K : ℝ) * marginThreshold K ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (by rw [stageShots_terminal]; exact usedShots_le K bits :
        usedShots K bits ≤ stageShots K K)
    _ = 1 := h

/-- The routine can satisfy both budgets with the population regret bounded by
the larger of the expected-budget and worst-case-budget scales. -/
public theorem exists_joint_budget_rule (P : RoutingPopulation X)
    (α γ C₀ C₁ B M : ℝ) (hα : 0 < α) (hα₂ : α < 2) (hγ : 0 < γ)
    (hC₁ : 0 ≤ C₁) (hB : 0 < B) (hM : 0 < M)
    (hbaseB : shotCoefficient C₀ α / B ≤ marginThreshold 0 ^ (2 - α))
    (hbaseM : 1 / M ≤ marginThreshold 0 ^ 2)
    (hmargin : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C₀ * a ^ α)
    (hweighted : ∀ a > 0, marginMass P.weightedMass P.margin a ≤ C₁ * a ^ γ) :
    ∃ K : ℕ, P.shots K ≤ B ∧ (∀ bits, (usedShots K bits : ℝ) ≤ M) ∧
      P.regret K ≤ regretCoefficient C₁ γ * (2 : ℝ) ^ γ *
        (max ((shotCoefficient C₀ α / B) ^ (1 / (2 - α))) ((1 / M) ^ (1 / 2 : ℝ))) ^ γ := by
  let U := (shotCoefficient C₀ α / B) ^ (1 / (2 - α))
  let V := (1 / M) ^ (1 / 2 : ℝ)
  have hS := shotCoefficient_pos C₀ α hα₂
  have hpow : 0 < 2 - α := by linarith
  have hUpos : 0 < U := Real.rpow_pos_of_pos (div_pos hS hB) _
  have hVpos : 0 < V := Real.rpow_pos_of_pos (one_div_pos.mpr hM) _
  have hU : U ^ (2 - α) = shotCoefficient C₀ α / B := by
    unfold U
    rw [one_div, Real.rpow_inv_rpow (div_nonneg hS.le hB.le) hpow.ne']
  have hV : V ^ (2 : ℝ) = 1 / M := by
    unfold V
    rw [one_div (2 : ℝ), Real.rpow_inv_rpow (div_nonneg (by norm_num) hM.le) (by norm_num)]
  have hUbase : U ≤ marginThreshold 0 := by
    apply (Real.rpow_le_rpow_iff hUpos.le (marginThreshold_pos 0).le hpow).mp
    rwa [hU]
  have hVbase : V ≤ marginThreshold 0 := by
    apply (Real.rpow_le_rpow_iff hVpos.le (marginThreshold_pos 0).le (by norm_num : (0 : ℝ) < 2)).mp
    rwa [hV, Real.rpow_two]
  obtain ⟨K, hK, hclose⟩ := exists_terminal_near (max U V) (hUpos.trans_le (le_max_left _ _))
    (max_le hUbase hVbase)
  have hKpos := marginThreshold_pos K
  have hKbudget : shotCoefficient C₀ α / B ≤ marginThreshold K ^ (2 - α) := by
    rw [← hU]
    exact Real.rpow_le_rpow hUpos.le ((le_max_left _ _).trans hK) hpow.le
  have hKcap : 1 / M ≤ marginThreshold K ^ 2 := by
    rw [← hV, Real.rpow_two]
    exact (sq_le_sq₀ hVpos.le hKpos.le).mpr ((le_max_right _ _).trans hK)
  refine ⟨K, ?_, ?_, ?_⟩
  · apply (shots_le_power P K C₀ α hα hα₂ hmargin).trans
    rw [show α - 2 = -(2 - α) by ring, Real.rpow_neg hKpos.le, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hKpos _)).mpr
    have h := (div_le_iff₀ hB).mp hKbudget
    simpa [mul_comm] using h
  · intro bits
    apply (usedShots_le_inv_threshold_sq K bits).trans
    apply (div_le_iff₀ (pow_pos hKpos 2)).mpr
    simpa [mul_comm] using (div_le_iff₀ hM).mp hKcap
  · apply (regret_le_power P K C₁ γ hC₁ hγ hweighted).trans
    have h := Real.rpow_le_rpow hKpos.le hclose.le hγ.le
    have hnonneg : 0 ≤ max U V := hUpos.le.trans (le_max_left _ _)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hnonneg] at h
    exact (mul_le_mul_of_nonneg_left h (regretCoefficient_nonneg C₁ γ hC₁ hγ)).trans_eq (by ring)


/-- A disagreement price bounded by one cannot put more mass on any
margin sublevel than the unweighted input law. -/
public theorem weightedMarginMass_le (P : RoutingPopulation X)
    (hprice : ∀ x, P.penalty x ≤ 1) (a : ℝ) :
    marginMass P.weightedMass P.margin a ≤ marginMass P.inputs.prob P.margin a := by
  unfold marginMass
  apply Finset.sum_le_sum
  intro x _
  split
  · rw [weightedMass]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hprice x) (P.inputs.nonneg x)
  · exact le_rfl

/-- The unweighted margin exponent already controls regret and both budgets
when each expert disagreement price is bounded by one. -/
public theorem exists_joint_budget_rule_of_bounded_price (P : RoutingPopulation X)
    (α C B M : ℝ) (hα : 0 < α) (hα₂ : α < 2) (hC : 0 ≤ C) (hB : 0 < B) (hM : 0 < M)
    (hprice : ∀ x, P.penalty x ≤ 1)
    (hbaseB : shotCoefficient C α / B ≤ marginThreshold 0 ^ (2 - α))
    (hbaseM : 1 / M ≤ marginThreshold 0 ^ 2)
    (hmargin : ∀ a > 0, marginMass P.inputs.prob P.margin a ≤ C * a ^ α) :
    ∃ K : ℕ, P.shots K ≤ B ∧ (∀ bits, (usedShots K bits : ℝ) ≤ M) ∧
      P.regret K ≤ regretCoefficient C α * (2 : ℝ) ^ α *
        (max ((shotCoefficient C α / B) ^ (1 / (2 - α))) ((1 / M) ^ (1 / 2 : ℝ))) ^ α :=
  exists_joint_budget_rule P α α C C B M hα hα₂ hα hC hB hM hbaseB hbaseM hmargin
    (fun a ha => (weightedMarginMass_le P hprice a).trans (hmargin a ha))


end RoutingPopulation
end QuantumMachineLearning.FiniteShotQuantumExpertRouting
