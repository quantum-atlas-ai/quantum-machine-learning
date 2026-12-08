module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.CriticalFrontier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Globally admissible finite critical populations

A finite prefix of dyadic margins contributes a telescoping probability mass.
The remaining mass is placed at the deterministic, zero-price anchor.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The mass of an informative atom in the critical lower-bound population. -/
@[expose] public noncomputable def criticalMass (j : ℕ) : ℝ :=
  3 * marginThreshold j ^ 2 / 4

/-- Informative masses are the differences of adjacent squared thresholds. -/
private theorem criticalMass_eq_sub (j : ℕ) :
    criticalMass j = marginThreshold j ^ 2 - marginThreshold (j + 1) ^ 2 := by
  unfold criticalMass
  rw [marginThreshold_succ j]
  ring

/-- Later dyadic margins never exceed earlier margins. -/
private theorem marginThreshold_antitone : Antitone marginThreshold := by
  apply antitone_nat_of_succ_le
  intro j
  have hp := marginThreshold_pos (j + 1)
  rw [marginThreshold_succ j]
  linarith

/-- Every hard margin lies in the range of the Bernoulli testing lemma. -/
private theorem criticalMargin_le_quarter (j : ℕ) : marginThreshold j ≤ 1 / 4 :=
  (marginThreshold_antitone (Nat.zero_le j)).trans (by norm_num [marginThreshold])

/-- A consecutive block of informative masses is bounded by the square of its first margin. -/
private theorem critical_mass_sum_le (j n : ℕ) :
    (∑ i ∈ Finset.range n, criticalMass (j + i)) ≤ marginThreshold j ^ 2 := by
  induction n generalizing j with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have he : (∑ i ∈ Finset.range n, criticalMass (j + (i + 1))) =
        ∑ i ∈ Finset.range n, criticalMass ((j + 1) + i) := by
      exact Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega]
    rw [he]
    simp only [Nat.add_zero, criticalMass_eq_sub j]
    linarith only [ih (j + 1)]

/-- The unweighted mass of a critical finite prefix below a threshold is at most its square. -/
private theorem critical_tail_sum_le (a : ℝ) (j n : ℕ) :
    (∑ i ∈ Finset.range n, if marginThreshold (j + i) ≤ a then criticalMass (j + i) else 0) ≤ a ^ 2 := by
  induction n generalizing j with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ n ih =>
    by_cases h : marginThreshold j ≤ a
    · calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), criticalMass (j + i) := by
          apply Finset.sum_le_sum
          intro i _
          split
          · exact le_rfl
          · unfold criticalMass
            positivity
        _ ≤ marginThreshold j ^ 2 := critical_mass_sum_le j (n + 1)
        _ ≤ _ := by nlinarith [marginThreshold_pos j]
    · rw [Finset.sum_range_succ']
      have he : (∑ i ∈ Finset.range n,
          if marginThreshold (j + (i + 1)) ≤ a then criticalMass (j + (i + 1)) else 0) =
          ∑ i ∈ Finset.range n, if marginThreshold ((j + 1) + i) ≤ a
            then criticalMass ((j + 1) + i) else 0 := by
        exact Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega]
      rw [he]
      simp only [h, ite_false, add_zero]
      simpa using ih (j + 1)

/-- Explicit finite law of hard dyadic margins and a deterministic zero-cost-in-regret anchor. -/
@[expose] public noncomputable def criticalInputLaw (n : ℕ) : FinDist (Option (Fin n)) where
  prob
    | none => 1 - ∑ j : Fin n, criticalMass j
    | some j => criticalMass j
  nonneg x := by
    cases x with
    | none =>
      apply sub_nonneg.mpr
      rw [Fin.sum_univ_eq_sum_range criticalMass]
      have h := critical_mass_sum_le 0 n
      simp only [Nat.zero_add] at h
      exact h.trans (by norm_num [marginThreshold])
    | some j => unfold criticalMass; positivity
  sum_one := by rw [Fintype.sum_option]; simp

/-- A hard atom uses the two opposite Bernoulli shifts without revealing its sign. -/
@[expose] public noncomputable def criticalShotMean {n : ℕ} (sign : Fin n → Bool) :
    Option (Fin n) → ℝ
  | none => 1
  | some j => 1 / 2 + if sign j then marginThreshold j else -marginThreshold j

/-- The finite family with hard mass proportional to squared margin has common prices and input law. -/
@[expose] public noncomputable def criticalPopulation {n : ℕ} (γ q : ℝ) (hq : 0 ≤ q)
    (sign : Fin n → Bool) : RoutingPopulation (Option (Fin n)) where
  inputs := criticalInputLaw n
  shot x := binaryShotLaw (criticalShotMean sign x)
    (by cases x with
        | none => simp [criticalShotMean]
        | some j =>
          have h := criticalMargin_le_quarter j
          have hj := marginThreshold_pos j
          simp only [criticalShotMean]
          split <;> linarith)
    (by cases x with
        | none => simp [criticalShotMean]
        | some j =>
          have h := criticalMargin_le_quarter j
          have hj := marginThreshold_pos j
          simp only [criticalShotMean]
          split <;> linarith)
  penalty
    | none => 0
    | some j => q * marginThreshold j ^ (γ - 2)
  penalty_nonneg x := by
    cases x with
    | none => exact le_rfl
    | some j => exact mul_nonneg hq (Real.rpow_nonneg (marginThreshold_pos j).le _)

/-- The shot mean agrees with its reference at the anchor and with the hidden signed margin elsewhere. -/
private theorem criticalPopulation_mean {n : ℕ} (γ q : ℝ) (hq : 0 ≤ q)
    (sign : Fin n → Bool) (x : Option (Fin n)) :
    ((criticalPopulation γ q hq sign).shot x).prob true = criticalShotMean sign x := rfl

/-- The true expert on every hard atom is the world's sign at that atom. -/
private theorem criticalPopulation_correct {n : ℕ} (γ q : ℝ) (hq : 0 ≤ q)
    (sign : Fin n → Bool) (j : Fin n) :
    trueExpert ((criticalPopulation γ q hq sign).shot (some j)) = sign j := by
  have h := marginThreshold_pos j
  unfold trueExpert
  rw [criticalPopulation_mean]
  cases hj : sign j <;> simp [criticalShotMean, hj] <;> linarith

/-- The Bernoulli margin is independent of the sign and is one half at the anchor. -/
private theorem criticalPopulation_margin {n : ℕ} (γ q : ℝ) (hq : 0 ≤ q)
    (sign : Fin n → Bool) (x : Option (Fin n)) :
    (criticalPopulation γ q hq sign).margin x =
      x.elim (1 / 2) (fun j => marginThreshold j) := by
  unfold RoutingPopulation.margin bernoulliMargin
  rw [criticalPopulation_mean]
  cases x with
  | none => norm_num [criticalShotMean]
  | some j =>
    cases hj : sign j <;> simp [criticalShotMean, hj, abs_of_pos (marginThreshold_pos j)]

/-- The finite critical worlds satisfy the unweighted tail with constant four. -/
public theorem criticalPopulation_unweighted_tail {n : ℕ} (γ q : ℝ) (hq : 0 ≤ q)
    (sign : Fin n → Bool) (a : ℝ) (ha : 0 < a) :
    let P := criticalPopulation γ q hq sign
    marginMass P.inputs.prob P.margin a ≤ 4 * a ^ (2 : ℝ) := by
  let P := criticalPopulation γ q hq sign
  change marginMass P.inputs.prob P.margin a ≤ _
  rw [Real.rpow_two]
  by_cases h : (1 : ℝ) / 2 ≤ a
  · calc
      _ ≤ ∑ x, P.inputs.prob x := by
        unfold marginMass
        exact Finset.sum_le_sum fun x _ => by split <;> simp [P.inputs.nonneg x]
      _ = 1 := P.inputs.sum_one
      _ ≤ _ := by nlinarith
  · unfold marginMass
    rw [Fintype.sum_option]
    simp only [P, criticalPopulation_margin, Option.elim, h, ite_false, zero_add]
    change (∑ j : Fin n, if marginThreshold j ≤ a then criticalMass j else 0) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if marginThreshold j ≤ a then criticalMass j else 0)]
    have hh := critical_tail_sum_le a 0 n
    simp only [Nat.zero_add] at hh
    nlinarith only [hh, sq_nonneg a]

/-- The prices are bounded and the weighted margin tail holds for every exponent at least two. -/
public theorem criticalPopulation_weighted_tail {n : ℕ} (γ q : ℝ)
    (hγ : 2 ≤ γ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (sign : Fin n → Bool) :
    let P := criticalPopulation γ q hq sign
    (∀ x, P.penalty x ≤ 1) ∧ ∀ a > 0, marginMass P.weightedMass P.margin a ≤ q * a ^ γ := by
  let P := criticalPopulation γ q hq sign
  constructor
  · intro x
    cases x with
    | none => exact zero_le_one
    | some j =>
      change q * marginThreshold j ^ (γ - 2) ≤ 1
      have h := Real.rpow_le_one (marginThreshold_pos j).le
        ((criticalMargin_le_quarter j).trans (by norm_num)) (sub_nonneg.mpr hγ)
      exact (mul_le_mul_of_nonneg_left h hq).trans (by simpa using hq1)
  · intro a ha
    have hprefix := critical_tail_sum_le a 0 n
    simp only [Nat.zero_add] at hprefix
    have hmul : 0 ≤ q * a ^ (γ - 2) := by positivity
    unfold marginMass
    rw [Fintype.sum_option]
    have heasy : P.weightedMass none = 0 := by
      change (criticalInputLaw n).prob none * 0 = 0
      ring
    rw [heasy, ite_self, zero_add]
    change (∑ j : Fin n, if (criticalPopulation γ q hq sign).margin (some j) ≤ a then
        P.weightedMass (some j) else 0) ≤ _
    simp only [criticalPopulation_margin, Option.elim]
    calc
      _ ≤ ∑ j : Fin n, q * a ^ (γ - 2) *
        (if marginThreshold j ≤ a then criticalMass j else 0) := by
          apply Finset.sum_le_sum
          intro j _
          split
          · rename_i hj
            change criticalMass (j : ℕ) * (q * marginThreshold (j : ℕ) ^ (γ - 2)) ≤ _
            rw [mul_comm (criticalMass (j : ℕ))]
            apply mul_le_mul_of_nonneg_right _ (by unfold criticalMass; positivity)
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (marginThreshold_pos j).le hj (sub_nonneg.mpr hγ)) hq
          · rw [mul_zero]
      _ = q * a ^ (γ - 2) *
        ∑ j ∈ Finset.range n, if marginThreshold j ≤ a then criticalMass j else 0 := by
          rw [← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j : ℕ => if marginThreshold j ≤ a then criticalMass j else 0)]
      _ ≤ q * a ^ (γ - 2) * a ^ 2 := mul_le_mul_of_nonneg_left hprefix hmul
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_two a, ← Real.rpow_add ha, show γ - 2 + 2 = γ by ring]

/-- Actual population regret equals the finite sign ledger with loss-weighted masses. -/
public theorem criticalPopulation_policyRegret {n : ℕ} {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Option (Fin n) → BernoulliPolicy)
    (γ q : ℝ) (hq : 0 ≤ q) (sign : Fin n → Bool) :
    (criticalPopulation γ q hq sign).policyRegret law policy =
      criticalSignRegret law (fun j s => policy s (some j)) (fun j => marginThreshold j)
        (fun j => (3 * q / 4) * marginThreshold j ^ γ) sign := by
  unfold RoutingPopulation.policyRegret criticalSignRegret
  rw [Fintype.sum_option]
  have heasy : (criticalPopulation γ q hq sign).weightedMass none = 0 := by
    change (criticalInputLaw n).prob none * 0 = 0
    ring
  rw [heasy, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [criticalPopulation_mean, criticalPopulation_correct]
  show criticalMass (j : ℕ) * (q * marginThreshold (j : ℕ) ^ (γ - 2)) * _ = _
  congr 1
  unfold criticalMass
  rw [← Real.rpow_two (marginThreshold (j : ℕ))]
  calc
    _ = (3 * q / 4) * (marginThreshold (j : ℕ) ^ (2 : ℝ) *
      marginThreshold (j : ℕ) ^ (γ - 2)) := by ring
    _ = _ := by rw [← Real.rpow_add (marginThreshold_pos j), show 2 + (γ - 2) = γ by ring]

/-- The positive reference world's real total cost dominates the sum over its hard inputs. -/
public theorem criticalPopulation_hardCost_le {n : ℕ} {S : Type} [Fintype S]
    (law : FinDist S) (policy : S → Option (Fin n) → BernoulliPolicy)
    (γ q : ℝ) (hq : 0 ≤ q) :
    (∑ j : Fin n, criticalHardCost law (fun s => policy s (some j)) (marginThreshold j)) ≤
      (criticalPopulation γ q hq (fun _ => true)).policyCost law policy := by
  unfold RoutingPopulation.policyCost
  rw [Fintype.sum_option]
  simp_rw [criticalPopulation_mean]
  have heasy : 0 ≤ (criticalInputLaw n).prob none *
      law.expect (fun s => expectedCost 1 (policy s none)) := by
    apply mul_nonneg ((criticalInputLaw n).nonneg none)
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (law.nonneg s) (expectedCost_nonneg_closed (policy s none) 1 (by norm_num) le_rfl)
  -- At the deterministic anchor, all transcript masses remain nonnegative.
  exact le_add_of_nonneg_left heasy


/-- At least one positive-world hard atom receives no more than the mean exposure. -/
private theorem exists_criticalExposure_le_mean {S : Type} [Fintype S] {n : ℕ}
    (hn : 0 < n) (law : FinDist S) (policy : Fin n → S → BernoulliPolicy) (B : ℝ)
    (hbudget : (∑ j : Fin n, criticalHardCost law (policy j) (marginThreshold j)) ≤ B) :
    ∃ j : Fin n, criticalExposure law (policy j) (marginThreshold j) ≤ (64 / 3) * B / n := by
  let expo (j : Fin n) := criticalExposure law (policy j) (marginThreshold j)
  have hsum : (∑ j : Fin n, expo j) ≤ (64 / 3) * B := by
    simp_rw [expo, criticalExposure_eq_cost, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hbudget (by norm_num)
  by_contra! h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : (∑ _j : Fin n, (64 / 3) * B / (n : ℝ)) < ∑ j : Fin n, expo j :=
    Finset.sum_lt_sum_of_nonempty hne (fun j _ => h j)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have he : (∑ _j : Fin n, (64 / 3) * B / (n : ℝ)) = (64 / 3) * B := by
    simp
    field_simp
  linarith only [hlt, hsum, he]

/-- A finite critical prefix admits a hidden sign world with inverse-depth
budget exponent and a depth-dependent minimum weighted mass. -/
public theorem exists_critical_population_lower {S : Type} [Fintype S] {n : ℕ} (hn : 0 < n)
    (law : FinDist S) (policy : S → Option (Fin n) → BernoulliPolicy)
    (γ q B : ℝ) (hγ : 2 ≤ γ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hbudget : (criticalPopulation γ q hq.le (fun _ => true)).policyCost law policy ≤ B) :
    ∃ sign : Fin n → Bool, let P := criticalPopulation γ q hq.le sign
      (∀ x, P.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass P.inputs.prob P.margin a ≤ 4 * a ^ (2 : ℝ)) ∧
      (∀ a > 0, marginMass P.weightedMass P.margin a ≤ q * a ^ γ) ∧
      (3 * q / 16) * marginThreshold (n - 1) ^ γ * Real.exp (-((64 / 3) * B / n)) ≤
        P.policyRegret law policy := by
  let hard (j : Fin n) (s : S) := policy s (some j)
  let g (j : Fin n) := marginThreshold j
  let w (j : Fin n) := (3 * q / 4) * marginThreshold j ^ γ
  have hw (j : Fin n) : 0 ≤ w j := by
    dsimp [w]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (marginThreshold_pos j).le _)
  obtain ⟨j, hj⟩ := exists_criticalExposure_le_mean hn law hard B
    ((criticalPopulation_hardCost_le law policy γ q hq.le).trans hbudget)
  have hmin : (3 * q / 4) * marginThreshold (n - 1) ^ γ ≤ w j :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (marginThreshold_pos (n - 1)).le
        (marginThreshold_antitone (show (j : ℕ) ≤ n - 1 by omega)) (by linarith))
      (by positivity)
  have he := Real.exp_le_exp.mpr (neg_le_neg hj)
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun j => w j * Real.exp (-criticalExposure law (hard j) (g j)))
    (fun i _ => mul_nonneg (hw i) (Real.exp_nonneg _)) (Finset.mem_univ j)
  have hterm : (3 * q / 16) * marginThreshold (n - 1) ^ γ * Real.exp (-((64 / 3) * B / n)) ≤
      (∑ j : Fin n, w j * Real.exp (-criticalExposure law (hard j) (g j))) / 4 := by
    apply (le_div_iff₀ (show (0 : ℝ) < 4 by norm_num)).2
    have hmul := mul_le_mul hmin he (Real.exp_nonneg _) (hw j)
    change (3 * q / 4) * marginThreshold (n - 1) ^ γ * Real.exp (-((64 / 3) * B / n)) ≤
      w j * Real.exp (-criticalExposure law (hard j) (g j)) at hmul
    nlinarith only [hmul, hsingle]
  obtain ⟨sign, hsign⟩ := exists_signRegret_ge_pair law hard g w hw
  obtain ⟨hp, ht⟩ := criticalPopulation_weighted_tail γ q hγ hq.le hq1 sign
  refine ⟨sign, hp, criticalPopulation_unweighted_tail γ q hq.le sign, ht, ?_⟩
  rw [criticalPopulation_policyRegret]
  exact hterm.trans ((criticalAverageRegret_exp_lower law hard g w
    (fun j => (marginThreshold_pos j).le) (fun j => criticalMargin_le_quarter j) hw).trans hsign)


/-- With depth chosen from the expected budget, a critical finite population can
force regret exponential in minus the square root of the budget. -/
public theorem exists_critical_sqrt_budget_lower {S : Type} [Fintype S]
    (law : FinDist S) (policy : (n : ℕ) → S → Option (Fin n) → BernoulliPolicy)
    (γ q B : ℝ) (hγ : 2 ≤ γ) (hq : 0 < q) (hq1 : q ≤ 1) (hB : 0 ≤ B)
    (hbudget : ∀ n, (criticalPopulation γ q hq.le (fun _ : Fin n => true)).policyCost law (policy n) ≤ B) :
    ∃ (n : ℕ) (sign : Fin n → Bool), let P := criticalPopulation γ q hq.le sign
      (∀ x, P.penalty x ≤ 1) ∧
      (∀ a > 0, marginMass P.inputs.prob P.margin a ≤ 4 * a ^ (2 : ℝ)) ∧
      (∀ a > 0, marginMass P.weightedMass P.margin a ≤ q * a ^ γ) ∧
      (3 * q / 16) * Real.exp (-((3 * Real.log 2 * γ + 64 / 3) * (Real.sqrt B + 1))) ≤
        P.policyRegret law (policy n) := by
  let T := Real.sqrt B
  let n := ⌈T⌉₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have htsq : T ^ 2 = B := Real.sq_sqrt hB
  have htn : T ≤ (n : ℝ) := by
    exact (Nat.le_ceil T).trans (by dsimp [n]; push_cast; linarith)
  have hcost : B / (n : ℝ) ≤ T := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
    rw [← htsq]
    nlinarith [mul_le_mul_of_nonneg_left htn ht]
  have hsize : ((n - 1 : ℕ) : ℝ) + 2 ≤ 3 * (T + 1) := by
    have hceil := (Nat.ceil_lt_add_one ht).le
    simpa [n] using (show (⌈T⌉₊ : ℝ) + 2 ≤ 3 * (T + 1) by linarith)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hg : 0 ≤ γ := by linarith
  have hbpow : marginThreshold (n - 1) ^ γ =
      Real.exp (-(Real.log 2 * γ * (((n - 1 : ℕ) : ℝ) + 2))) := by
    unfold marginThreshold
    rw [one_div, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast
    congr 1
    ring
  obtain ⟨sign, hp, hu, hw, hl⟩ := exists_critical_population_lower hn law (policy n) γ q B hγ hq hq1
    (hbudget n)
  refine ⟨n, sign, hp, hu, hw, ?_⟩
  apply le_trans _ hl
  rw [hbpow, mul_div_assoc (64 / 3 : ℝ) B]
  calc
    _ ≤ (3 * q / 16) * Real.exp (
        -(Real.log 2 * γ * (((n - 1 : ℕ) : ℝ) + 2)) + -((64 / 3) * (B / (n : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hsize (mul_nonneg hlog hg)
      have h2 := mul_le_mul_of_nonneg_left hcost (show (0 : ℝ) ≤ 64 / 3 by norm_num)
      dsimp [T] at h1 h2 ht
      nlinarith only [h1, h2, ht]
    _ = _ := by rw [Real.exp_add]; ring

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
