module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite geometric compression of overlap strata

The square-root tail containing all capacities accessible from a level is
bounded by a single weighted sum of level masses and an absolute geometric
factor. This is the deterministic summation step after counting traces.

-/

open scoped BigOperators Classical

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The square root of a finite sum of nonnegative masses is at most the sum of their roots. -/
private theorem sqrt_finset_sum_le {I : Type} (s : Finset I) (u : I → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) : Real.sqrt (∑ i ∈ s, u i) ≤ ∑ i ∈ s, Real.sqrt (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hrest : ∀ k ∈ s, 0 ≤ u k := fun k hk => hu k (Finset.mem_insert_of_mem hk)
    have h₀ := hu i (Finset.mem_insert_self i s)
    have h₁ : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg hrest
    have hroot : Real.sqrt (u i + ∑ j ∈ s, u j) ≤
        Real.sqrt (u i) + Real.sqrt (∑ j ∈ s, u j) := by
      apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
      nlinarith only [Real.sq_sqrt h₀, Real.sq_sqrt h₁,
        mul_nonneg (Real.sqrt_nonneg (u i)) (Real.sqrt_nonneg (∑ j ∈ s, u j))]
    simpa only [Finset.sum_insert hi] using hroot.trans (add_le_add_right (ih hrest) _)

/-- Dropping initial terms from a nonnegative, finitely supported list cannot
increase its sum on a window of the original length. -/
private theorem sum_shift_le (u : ℕ → ℝ) (n k : ℕ) (hu : ∀ i, 0 ≤ u i)
    (hzero : ∀ i, n ≤ i → u i = 0) :
    (∑ i ∈ Finset.range n, u (i + k)) ≤ ∑ i ∈ Finset.range n, u i := by
  have htail : (∑ i ∈ Finset.range k, u (n + i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact hzero _ (Nat.le_add_right n i)
  have hsplit : (∑ i ∈ Finset.range (k + n), u i) = ∑ i ∈ Finset.range n, u i := by
    rw [Nat.add_comm k n, Finset.sum_range_add, htail, add_zero]
  have h := Finset.sum_range_add u k n
  rw [hsplit] at h
  simp only [Nat.add_comm _ k]
  have hp : 0 ≤ ∑ i ∈ Finset.range k, u i := Finset.sum_nonneg fun i _ => hu i
  linarith only [h, hp]

/-- Every fixed lag has overlap at most the total mass, by the arithmetic-geometric mean inequality. -/
private theorem sum_sqrt_shift_le (u : ℕ → ℝ) (n k : ℕ) (hu : ∀ i, 0 ≤ u i)
    (hzero : ∀ i, n ≤ i → u i = 0) :
    (∑ i ∈ Finset.range n, Real.sqrt (u i * u (i + k))) ≤ ∑ i ∈ Finset.range n, u i := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (u i + u (i + k)) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (Real.sqrt_le_left (div_nonneg (add_nonneg (hu i) (hu (i + k))) (by norm_num))).2
      nlinarith only [sq_nonneg (u i - u (i + k))]
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← div_eq_mul_inv]
      linarith only [sum_shift_le u n k hu hzero]

/-- The finite lag sum pays at most one geometric factor times the total mass. -/
public theorem sum_geometric_overlap_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (u : ℕ → ℝ) (n : ℕ) (hu : ∀ i, 0 ≤ u i) (hzero : ∀ i, n ≤ i → u i = 0) :
    (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
      q ^ k * Real.sqrt (u i * u (i + k))) ≤ (∑ i ∈ Finset.range n, u i) / (1 - q) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ Finset.range n, q ^ k *
        (∑ i ∈ Finset.range n, Real.sqrt (u i * u (i + k))) := by simp only [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range n, q ^ k * (∑ i ∈ Finset.range n, u i) :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (sum_sqrt_shift_le u n k hu hzero) (pow_nonneg hq0 _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => hu i)
      simpa only [Nat.Ico_zero_eq_range, pow_zero, one_div] using
        (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq0 hq1)

/-- A geometric view of the capacities in a suffix costs only one weighted
sum of bucket masses. The dyadic application uses the inverse fourth root of two. -/
public theorem sum_geometric_capacity_tail_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (P : ℕ → ℝ) (n : ℕ) (hP : ∀ i, 0 ≤ P i) (hzero : ∀ i, n ≤ i → P i = 0) :
    (∑ i ∈ Finset.range n, Real.sqrt
      (P i * ∑ k ∈ Finset.range n, q ^ (4 * (i + k)) * P (i + k))) ≤
      (∑ i ∈ Finset.range n, q ^ (2 * i) * P i) / (1 - q) := by
  let b (i : ℕ) := q ^ (2 * i) * P i
  have hb i : 0 ≤ b i := mul_nonneg (pow_nonneg hq0 _) (hP i)
  have hbzero (i : ℕ) (hi : n ≤ i) : b i = 0 := by simp [b, hzero i hi]
  refine le_trans ?_ (sum_geometric_overlap_le q hq0 hq1 b n hb hbzero)
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  refine (sqrt_finset_sum_le _ _ (fun k _ =>
    mul_nonneg (hP i) (mul_nonneg (pow_nonneg hq0 _) (hP (i + k))))).trans_eq ?_
  apply Finset.sum_congr rfl
  intro k _
  apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (hP i)
    (mul_nonneg (pow_nonneg hq0 _) (hP (i + k))))
    (mul_nonneg (pow_nonneg hq0 _) (Real.sqrt_nonneg _))).2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (hb i) (hb (i + k)))]
  calc
    _ = (q ^ (4 * (i + k))) * (P i * P (i + k)) := by ring
    _ = (q ^ k) ^ 2 * (b i * b (i + k)) := by
      have hexp : 4 * (i + k) = k * 2 + 2 * i + 2 * (i + k) := by omega
      rw [hexp, pow_add, pow_add, pow_mul]
      dsimp [b]
      ring


/-- Regional mass on each least-load bucket is the sum of its allocated column masses. -/
@[expose] public noncomputable def overlapBucketMass {G : Type} [Fintype G]
    (mass : G → ℝ) (level : G → ℕ) (i : ℕ) : ℝ :=
  ∑ g ∈ Finset.univ.filter (fun g => level g = i), mass g

/-- After replacing cumulative trace entropy by the mass-weighted dyadic tail,
its entire sum is bounded by the unsaturated columns' own profile. -/
public theorem geometric_capacity_le_column_profile {G : Type} [Fintype G]
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (mass ratio : G → ℝ)
    (level : G → ℕ) (hm : ∀ g, 0 ≤ mass g) (hlevel : ∀ g, level g < n)
    (hratio : ∀ g, q ^ (4 * (level g + 1)) ≤ ratio g) :
    (∑ i ∈ Finset.range n, Real.sqrt
      (overlapBucketMass mass level i * ∑ k ∈ Finset.range n,
        q ^ (4 * (i + k)) * overlapBucketMass mass level (i + k))) ≤
      (∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q)) := by
  let P := overlapBucketMass mass level
  have hP (i : ℕ) : 0 ≤ P i := Finset.sum_nonneg fun g _ => hm g
  have hz (i : ℕ) (hi : n ≤ i) : P i = 0 := by
    have hdiff (g : G) : level g ≠ i := ne_of_lt ((hlevel g).trans_le hi)
    simp [P, overlapBucketMass, hdiff]
  have hledger :
      (∑ i ∈ Finset.range n, q ^ (2 * i) * P i) = ∑ g, q ^ (2 * level g) * mass g := by
    calc
      _ = ∑ i ∈ Finset.range n, ∑ g, if level g = i then q ^ (2 * i) * mass g else 0 := by
        simp only [P, overlapBucketMass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ g, ∑ i ∈ Finset.range n, if level g = i then q ^ (2 * i) * mass g else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_eq_single (level g)]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · exact fun hh => (hh (Finset.mem_range.mpr (hlevel g))).elim
  have hcompare : q ^ 2 * (∑ i ∈ Finset.range n, q ^ (2 * i) * P i) ≤
      ∑ g, mass g * Real.sqrt (ratio g) := by
    rw [hledger, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    have hroot : q ^ (2 * (level g + 1)) ≤ Real.sqrt (ratio g) := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul, show 2 * (level g + 1) * 2 = 4 * (level g + 1) by omega]
      exact hratio g
    calc
      _ = mass g * q ^ (2 * (level g + 1)) := by rw [Nat.mul_add, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot (hm g)
  calc
    _ ≤ (∑ i ∈ Finset.range n, q ^ (2 * i) * P i) / (1 - q) :=
      sum_geometric_capacity_tail_le q hq0.le hq1 P n hP hz
    _ ≤ _ := by
      have hden : 0 < 1 - q := sub_pos.mpr hq1
      apply (div_le_div_iff₀ hden (mul_pos (pow_pos hq0 2) hden)).2
      calc
        _ = (q ^ 2 * (∑ i ∈ Finset.range n, q ^ (2 * i) * P i)) * (1 - q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcompare hden.le


end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
