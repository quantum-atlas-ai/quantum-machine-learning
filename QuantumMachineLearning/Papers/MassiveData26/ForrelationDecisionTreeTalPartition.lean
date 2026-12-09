module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreeTalBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Depth partition in Tal's higher-level Fourier bound

The floor endpoints divide the depth into positive widths. The binomial
coefficient at each right endpoint loses a power of its relative depth,
so that the sum of the interval bounds has a constant overhead.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped Classical

noncomputable section
@[expose] public section

/-- The floor endpoint at fraction i/k of the tree depth. -/
def forrelationTalDepth (d k i : ℕ) : ℕ := i * d / k

/-- The width between two consecutive floor endpoints. -/
def forrelationTalWidth (d k i : ℕ) : ℕ :=
  forrelationTalDepth d k (i + 1) - forrelationTalDepth d k i

private theorem tal_depth_mono (d k : ℕ) : Monotone (forrelationTalDepth d k) := by
  intro i j hij
  exact Nat.div_le_div_right (Nat.mul_le_mul_right d hij)

/-- Positive depth intervals have width at most one plus the average width. -/
theorem forrelation_tal_width_bounds {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) (i : ℕ) :
    0 < forrelationTalWidth d k i ∧ forrelationTalWidth d k i ≤ d / k + 1 := by
  let a := forrelationTalDepth d k i
  let b := forrelationTalDepth d k (i + 1)
  have ha : a * k ≤ i * d := Nat.div_mul_le_self _ _
  have ha' : i * d < (a + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self a)
  have hd : d < (d / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (d / k))
  have hab : a + 1 ≤ b := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have hb : b < a + d / k + 2 := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simp only [Nat.add_mul] at ha' hd ⊢
    omega
  change 0 < b - a ∧ b - a ≤ d / k + 1
  omega

private theorem tal_choose_ratio {a d l : ℕ} (ha : 0 < a) (had : a ≤ d) :
    ((a - 1).choose l : ℝ) ≤ ((d - 1).choose l : ℝ) * ((a : ℝ) / d) ^ l := by
  by_cases hal : l ≤ a - 1
  · have hd : 0 < d := ha.trans_le had
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have ha₁ : 1 ≤ a := ha
    have hd₁ : 1 ≤ d := hd
    have hp : ((a - 1).descFactorial l : ℝ) ≤ ((d - 1).descFactorial l : ℝ) * ((a : ℝ) / d) ^ l := by
      have he : (∏ _i ∈ Finset.range l, (a : ℝ) / d) = ((a : ℝ) / d) ^ l := by simp [div_pow]
      simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      rw [← he, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => ?_)
      have hai : i ≤ a - 1 := (Nat.le_of_lt (Finset.mem_range.mp hi)).trans hal
      have hdi : i ≤ d - 1 := hai.trans (Nat.sub_le_sub_right had _)
      rw [Nat.cast_sub hai, Nat.cast_sub hdi, Nat.cast_sub ha₁, Nat.cast_sub hd₁, Nat.cast_one,
        ← mul_div_assoc, le_div_iff₀ hd']
      have h : 0 ≤ ((i : ℝ) + 1) * ((d : ℝ) - a) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast had))
      nlinarith only [h]
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc] at hp
    exact le_of_mul_le_mul_left hp (by exact_mod_cast Nat.factorial_pos l)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hal), Nat.cast_zero]
    positivity

private theorem tal_exp_quarter_le : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
  rw [Real.exp_neg]
  have he : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    linarith only [Real.add_one_le_exp (1 / 4 : ℝ)]
  have h := inv_anti₀ (by norm_num : 0 < (5 / 4 : ℝ)) he
  norm_num at h ⊢
  exact h

private theorem tal_geometric_sum_le (k : ℕ) : (∑ i ∈ Finset.range k, (4 / 5 : ℝ) ^ i) ≤ 5 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    linarith only [ih]

private theorem tal_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, ← pow_succ]

private theorem tal_depth_power_sum_le {k : ℕ} (hk : 2 ≤ k) :
    (∑ i ∈ Finset.range k, Real.sqrt (((i + 1 : ℕ) : ℝ) / k) ^ (k - 1)) ≤ 5 := by
  let f (i : ℕ) : ℝ := Real.sqrt (((i + 1 : ℕ) : ℝ) / k) ^ (k - 1)
  change (∑ i ∈ Finset.range k, f i) ≤ 5
  rw [← Finset.sum_range_reflect f k]
  refine (Finset.sum_le_sum (fun j hj => ?_)).trans (tal_geometric_sum_le k)
  let n := k - 1 - j
  have hj' : j < k := Finset.mem_range.mp hj
  have hjk : (n + 1) + j = k := by unfold n; omega
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hb : 0 ≤ ((n + 1 : ℕ) : ℝ) / k := by positivity
  have hx : ((n + 1 : ℕ) : ℝ) / k = 1 - (j : ℝ) / k := by
    have he : ((n + 1 : ℕ) : ℝ) + j = (k : ℝ) := by exact_mod_cast hjk
    rw [eq_sub_iff_add_eq, ← add_div, he, div_self hk'.ne']
  have hbase : ((n + 1 : ℕ) : ℝ) / k ≤ Real.exp (-(j : ℝ) / k) := by
    rw [hx, neg_div, sub_eq_add_neg, add_comm 1]
    exact Real.add_one_le_exp _
  have hrate : (-(j : ℝ) / k) * ((k - 1 : ℕ) : ℝ) ≤ (j : ℝ) * (-(1 / 2 : ℝ)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk']
    have hk'' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (show 0 ≤ (k : ℝ) - 2 by linarith)]
  calc
    _ ≤ Real.exp ((j : ℝ) * (-(1 / 4 : ℝ))) := by
      unfold f
      rw [← tal_sqrt_pow hb]
      refine Real.sqrt_le_iff.mpr ⟨Real.exp_nonneg _, ?_⟩
      rw [pow_two, ← Real.exp_add]
      have hp := pow_le_pow_left₀ hb hbase (k - 1)
      rw [← Real.exp_nat_mul] at hp
      exact hp.trans (Real.exp_le_exp.mpr (by nlinarith only [hrate]))
    _ ≤ (4 / 5 : ℝ) ^ j := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) tal_exp_quarter_le _

/-- Summing the depth contributions introduces a constant independent of
the tree depth and of the Fourier level. -/
theorem forrelation_tal_partition_sum_le {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) :
    (∑ i ∈ Finset.range k,
      Real.sqrt (((forrelationTalDepth d k (i + 1) - 1).choose (k - 1) : ℝ)) *
        Real.sqrt (forrelationTalWidth d k i)) ≤ 5 * Real.sqrt (2 * (d.choose k : ℝ)) := by
  have hk₀ : 0 < k := by omega
  have hd : 0 < d := hk₀.trans_le hkd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  let C := Real.sqrt (2 * (d.choose k : ℝ))
  have hcombine : Real.sqrt ((d - 1).choose (k - 1) : ℝ) * Real.sqrt (2 * (d : ℝ) / k) = C := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    have h := Nat.add_one_mul_choose_eq (d - 1) (k - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega), Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
    have he : (d : ℝ) * ((d - 1).choose (k - 1) : ℝ) = (d.choose k : ℝ) * (k : ℝ) := by
      exact_mod_cast h
    field_simp
    nlinarith only [he]
  calc
    _ ≤ ∑ i ∈ Finset.range k, C * Real.sqrt (((i + 1 : ℕ) : ℝ) / k) ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      let b := forrelationTalDepth d k (i + 1)
      have hi' : i + 1 ≤ k := Finset.mem_range.mp hi
      have hwb := forrelation_tal_width_bounds hk₀ hkd i
      have hb : 0 < b := by
        have hp := hwb.1
        change 0 < b - forrelationTalDepth d k i at hp
        omega
      have hbd : b ≤ d := by
        have hm : b ≤ forrelationTalDepth d k k := tal_depth_mono d k hi'
        have he : forrelationTalDepth d k k = d := by
          simp [forrelationTalDepth, Nat.mul_comm k d, hk₀.ne']
        rwa [he] at hm
      have hbfrac : (b : ℝ) / d ≤ ((i + 1 : ℕ) : ℝ) / k := by
        have hn : b * k ≤ (i + 1) * d := Nat.div_mul_le_self _ _
        exact (div_le_div_iff₀ hd' hk').mpr (by exact_mod_cast hn)
      have hweight := tal_choose_ratio (l := k - 1) hb hbd
      have hw : (forrelationTalWidth d k i : ℝ) ≤ 2 * (d : ℝ) / k := by
        have hs : (forrelationTalWidth d k i : ℝ) ≤ (d / k : ℕ) + 1 := by exact_mod_cast hwb.2
        have ht : ((d / k : ℕ) : ℝ) ≤ (d : ℝ) / k :=
          (le_div_iff₀ hk').mpr (by exact_mod_cast Nat.div_mul_le_self d k)
        have hu : 1 ≤ (d : ℝ) / k := (one_le_div hk').mpr hkd'
        rw [mul_div_assoc]
        linarith only [hs, ht, hu]
      have hpow := pow_le_pow_left₀ (show 0 ≤ (b : ℝ) / d by positivity) hbfrac (k - 1)
      have hrad := hweight.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hs := Real.sqrt_le_sqrt hrad
      rw [Real.sqrt_mul (by positivity : 0 ≤ ((d - 1).choose (k - 1) : ℝ)), tal_sqrt_pow (by positivity)] at hs
      calc
        _ ≤ (Real.sqrt ((d - 1).choose (k - 1) : ℝ) * Real.sqrt (((i + 1 : ℕ) : ℝ) / k) ^ (k - 1)) *
            Real.sqrt (2 * (d : ℝ) / k) :=
          mul_le_mul hs (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by rw [← hcombine]; ring
    _ = C * ∑ i ∈ Finset.range k, Real.sqrt (((i + 1 : ℕ) : ℝ) / k) ^ (k - 1) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_comm 5]
      exact mul_le_mul_of_nonneg_left (tal_depth_power_sum_le hk) (Real.sqrt_nonneg _)

/-- The contiguous depth intervals exhaust each nonconstant Fourier coefficient. -/
theorem forrelation_seed_fourier_eq_tal_intervals {m r d k : ℕ} (hk : 0 < k)
    (A : RandDecisionTree (Fin m) r d) (s : Fin r) (S : Finset (Fin m)) (hS : S.Nonempty) :
    forrelationUniformCoefficient (forrelationSeedAccept A s) S =
      ∑ i ∈ Finset.range k, forrelationIntervalFourierCoefficient A s S
        (forrelationTalDepth d k i) (forrelationTalWidth d k i) := by
  let F (n : ℕ) : ℝ := ∑ h ∈ forrelationAnswerHistories n,
    forrelationNodeBeforeCharacter A s S n h *
      forrelationNodeReplyContribution A s (forrelationSeedAccept A s) n h
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (forrelationTalWidth d k i),
        F (forrelationTalDepth d k i + j)) = ∑ j ∈ Finset.range (forrelationTalDepth d k n), F j := by
    induction n with
    | zero => simp [forrelationTalDepth]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have he : forrelationTalDepth d k n + forrelationTalWidth d k n =
          forrelationTalDepth d k (n + 1) :=
        Nat.add_sub_of_le (tal_depth_mono d k (Nat.le_succ n))
      exact (Finset.sum_range_add F _ _).symm.trans (congrArg (fun b => ∑ j ∈ Finset.range b, F j) he)
  have hlast : forrelationTalDepth d k k = d := by
    simp [forrelationTalDepth, Nat.mul_comm k d, hk.ne']
  have h := hsum k
  rw [hlast] at h
  calc
    _ = ∑ j ∈ Finset.range d, F j := forrelation_seed_fourier_last_reveal A s S hS
    _ = _ := h.symm

/-- The actual intervals combine into the full higher-order induction step.
The lower-level hypothesis ranges over deterministic trees of any depth. -/
theorem forrelation_seed_tal_fourier_step {m r d l : ℕ} (hm : 0 < m)
    (A : RandDecisionTree (Fin m) r d) (s : Fin r)
    (hl : 0 < l) (hlm : l ≤ m) (hld : l + 1 ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (hp : 0 < (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s))
    (hind : ∀ (e : ℕ) (T : RandDecisionTree (Fin m) 1 e),
      let q := (uniformLaw (Fin m → Bool)).expect T.acceptProb
      forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤
        (B * Real.sqrt (e.choose l)) * q * forrelationTalLogProduct m l 0 q) :
    let p := (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s)
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedAccept A s) (l + 1) ≤
      (45 * B) * Real.sqrt (d.choose (l + 1)) * p * forrelationTalLogProduct m (l + 1) 0 p := by
  dsimp only
  let k := l + 1
  let a := forrelationTalDepth d k
  let w := forrelationTalWidth d k
  let p := (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s)
  let P := forrelationTalLogProduct m k 0 p
  let L : Finset (Finset (Fin m)) := Finset.univ.filter (fun S => S.card = k)
  let F (S : Finset (Fin m)) (i : ℕ) :=
    forrelationIntervalFourierCoefficient A s S (a i) (w i)
  let C (i : ℕ) : ℝ := Real.sqrt ((a (i + 1) - 1).choose l)
  let K := 6 * B * p * P
  have hk : 2 ≤ k := by dsimp only [k]; omega
  have hk₀ : 0 < k := by omega
  have hK : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) hp.le) (forrelation_tal_log_product_nonneg ..)
  have hpart (i : ℕ) :
      (∑ S ∈ L, |F S i|) ≤ K * (C i * Real.sqrt (w i)) := by
    have hw : 0 < w i := (forrelation_tal_width_bounds hk₀ hld i).1
    have hdepth : a i + (w i - 1) = a (i + 1) - 1 := by
      have he : w i = a (i + 1) - a i := rfl
      omega
    have ht := forrelation_interval_fourier_weight_of_tal_profile hm A s l (a i) (w i) hlm hw
      (B * C i) (mul_nonneg hB (Real.sqrt_nonneg _)) hp
    have hlower (T : RandDecisionTree (Fin m) 1 (a i + (w i - 1))) :
        let q := (uniformLaw (Fin m → Bool)).expect T.acceptProb
        forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤
          (B * C i) * q * forrelationTalLogProduct m l 0 q := by
      have h := hind _ T
      dsimp only at h ⊢
      have hC : Real.sqrt ((a i + (w i - 1)).choose l) = C i := by rw [hdepth]
      rw [hC] at h
      exact h
    refine (ht hlower).trans_eq ?_
    change 6 * (B * C i) * p * Real.sqrt (w i) * P = K * (C i * Real.sqrt (w i))
    unfold K
    ring
  have hcoef (S : Finset (Fin m)) (hS : S ∈ L) :
      forrelationFourierCoefficient (fun _ => 0) (fun _ => by simp) (forrelationSeedAccept A s) S =
        ∑ i ∈ Finset.range k, F S i := by
    have hs : S.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hS).2]; exact hk₀)
    exact forrelation_seed_fourier_eq_tal_intervals hk₀ A s S hs
  have hsum : (∑ i ∈ Finset.range k, C i * Real.sqrt (w i)) ≤ 5 * Real.sqrt (2 * (d.choose k : ℝ)) := by
    simpa only [k, Nat.add_sub_cancel] using forrelation_tal_partition_sum_le hk hld
  change (∑ S ∈ L, |forrelationFourierCoefficient (fun _ => 0) (fun _ => by simp)
    (forrelationSeedAccept A s) S|) ≤ (45 * B) * Real.sqrt (d.choose k) * p * P
  calc
    _ ≤ ∑ S ∈ L, ∑ i ∈ Finset.range k, |F S i| := by
      apply Finset.sum_le_sum
      intro S hS
      rw [hcoef S hS]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range k, ∑ S ∈ L, |F S i| := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range k, K * (C i * Real.sqrt (w i)) := Finset.sum_le_sum (fun i _ => hpart i)
    _ = K * ∑ i ∈ Finset.range k, C i * Real.sqrt (w i) := (Finset.mul_sum ..).symm
    _ ≤ K * (5 * Real.sqrt (2 * (d.choose k : ℝ))) := mul_le_mul_of_nonneg_left hsum hK
    _ ≤ _ := by
      have htwo : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
      have he : K * (5 * ((3 / 2 : ℝ) * Real.sqrt (d.choose k))) =
          (45 * B) * Real.sqrt (d.choose k) * p * P := by unfold K; ring
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), ← he]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right htwo (Real.sqrt_nonneg _)) (by norm_num)) hK

private theorem one_seed_accept_eq {m d : ℕ} (A : RandDecisionTree (Fin m) 1 d) :
    A.acceptProb = forrelationSeedAccept A 0 := by
  have hw : A.weight 0 = 1 := by simpa only [Fin.sum_univ_one] using A.weight_sum
  funext x
  simp only [RandDecisionTree.acceptProb, Fin.sum_univ_one, hw, one_mul, forrelationSeedAccept]

private theorem tal_seed_accept_nonneg {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) (x : Fin m → Bool) : 0 ≤ forrelationSeedAccept A s x := by
  unfold forrelationSeedAccept
  split_ifs <;> norm_num

private theorem tal_seed_weight_eq_zero_of_mass_eq_zero {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (s : Fin r)
    (h : (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s) = 0) (l : ℕ) :
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedAccept A s) l = 0 := by
  let U := uniformLaw (Fin m → Bool)
  have hz (x : Fin m → Bool) : (uniformLaw (Fin m → Bool)).prob x * forrelationSeedAccept A s x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (U.nonneg y) (tal_seed_accept_nonneg A s y))).mp
      h x (Finset.mem_univ x)
  unfold forrelationFourierWeight
  simp only [forrelation_uniform_coeff_expect, FinDist.expect, ← mul_assoc, hz, zero_mul,
    Finset.sum_const_zero, abs_zero]

/-- Tal's higher-level Fourier inequality for each deterministic seed.
The universal constant is explicit, and the profile retains the actual
uniform acceptance mass. -/
theorem forrelation_seed_tal_fourier_weight_le {m r d : ℕ} (A : RandDecisionTree (Fin m) r d)
    (s : Fin r) {l : ℕ} (hl : 0 < l) (hlm : l ≤ m) (hld : l ≤ d) :
    let p := (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s)
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedAccept A s) l ≤
      ((45 : ℝ) ^ l * Real.sqrt (d.choose l)) * p * forrelationTalLogProduct m l 0 p := by
  dsimp only
  induction l generalizing r d with
  | zero => omega
  | succ l ih =>
    let p := (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s)
    have hp : 0 ≤ p := by
      unfold p FinDist.expect
      exact Finset.sum_nonneg fun x _ => mul_nonneg ((uniformLaw (Fin m → Bool)).nonneg x)
        (tal_seed_accept_nonneg A s x)
    change forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedAccept A s) (l + 1) ≤
      ((45 : ℝ) ^ (l + 1) * Real.sqrt (d.choose (l + 1))) * p * forrelationTalLogProduct m (l + 1) 0 p
    by_cases hp₀ : p = 0
    · rw [tal_seed_weight_eq_zero_of_mass_eq_zero A s hp₀, hp₀, mul_zero, zero_mul]
    have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp₀)
    by_cases hl₀ : l = 0
    · subst l
      have hfirst := forrelation_seed_first_fourier_weight_le A s
      dsimp only at hfirst
      refine hfirst.trans ?_
      change p * Real.sqrt (2 * (d : ℝ) * (1 - Real.log p)) ≤
        ((45 : ℝ) ^ (0 + 1 : ℕ) * Real.sqrt (d.choose (0 + 1))) * p * forrelationTalLogProduct m (0 + 1) 0 p
      have hP : forrelationTalLogProduct m 1 0 p = Real.sqrt (1 - Real.log p) := by
        have h := forrelation_tal_log_product_succ m 0 p
        rw [show forrelationTalLogProduct m 0 1 p = 1 by simp [forrelationTalLogProduct], mul_one] at h
        exact h
      simp only [Nat.zero_add, pow_one, Nat.choose_one_right, hP]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (d : ℝ)), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      have htwo : Real.sqrt 2 ≤ 45 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
      calc
        _ = (Real.sqrt 2 * Real.sqrt (d : ℝ)) * p * Real.sqrt (1 - Real.log p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo (Real.sqrt_nonneg _)) hp)
          (Real.sqrt_nonneg _)
    have hl' : 0 < l := Nat.pos_of_ne_zero hl₀
    have hlm' : l ≤ m := by omega
    have hm : 0 < m := by omega
    have hlow (e : ℕ) (T : RandDecisionTree (Fin m) 1 e) :
        let q := (uniformLaw (Fin m → Bool)).expect T.acceptProb
        forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤
          ((45 : ℝ) ^ l * Real.sqrt (e.choose l)) * q * forrelationTalLogProduct m l 0 q := by
      dsimp only
      by_cases he : l ≤ e
      · rw [one_seed_accept_eq T]
        exact ih T 0 hl' hlm' he
      · rw [forrelation_uniform_fourier_weight_eq_zero_of_depth_lt T (Nat.lt_of_not_ge he), one_seed_accept_eq T]
        apply mul_nonneg (mul_nonneg (by positivity) ?_) (forrelation_tal_log_product_nonneg ..)
        unfold FinDist.expect
        exact Finset.sum_nonneg fun x _ => mul_nonneg ((uniformLaw (Fin m → Bool)).nonneg x)
          (tal_seed_accept_nonneg T 0 x)
    simpa only [pow_succ'] using
      forrelation_seed_tal_fourier_step hm A s hl' hlm' hld (45 ^ l) (by positivity) hp' hlow

end
end
end QuantumMachineLearning.Papers.MassiveData26
