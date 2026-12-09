module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTask
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchMoments
import Qatlib.Concepts.WalkFind.SearchAlgorithm.Algorithm3IsolationQuan
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Flattening by polynomial-seeded random signs and Walsh transforms

The finite failure event ranges over all coordinates of the actual transform.
The logarithmic budget handles the fractional part of the base-two logarithm
in Lemma D.27 of arXiv:2604.07639v2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open scoped BigOperators Classical Matrix

noncomputable section
@[expose] public section

/-- The normalized Walsh transform after multiplying the input by the supplied signs. -/
def stateSketchSignedHadamard (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) : Fin (2 ^ n) → ℝ :=
  forrelationHadamard n *ᵥ (fun j => boolSign (x j) * b j)

/-- Each Walsh output coordinate is a linear signed sum. -/
theorem state_sketch_hadamard_coord (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (i : Fin (2 ^ n)) :
    stateSketchSignedHadamard n b x i =
      stateSketchSignedSum (fun j => forrelationHadamard n i j * b j) x := by
  simp only [stateSketchSignedHadamard, Matrix.mulVec, dotProduct, stateSketchSignedSum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Multiplying by the signs and applying the normalized Walsh transform preserves the squared norm. -/
theorem state_sketch_hadamard_norm_sq (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) :
    (∑ i, stateSketchSignedHadamard n b x i ^ 2) = ∑ i, b i ^ 2 := by
  let H := forrelationHadamard n
  let y (i : Fin (2 ^ n)) := boolSign (x i) * b i
  have he : y ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ y)) = (H *ᵥ y) ⬝ᵥ (H *ᵥ y) :=
    Matrix.dotProduct_transpose_mulVec H y (H *ᵥ y)
  rw [Matrix.mulVec_mulVec, forrelationHadamard_orthogonal n, Matrix.one_mulVec] at he
  change (∑ i, (H *ᵥ y) i ^ 2) = _
  simp only [pow_two]
  change (H *ᵥ y) ⬝ᵥ (H *ᵥ y) = _
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> simp [y, hx, boolSign]

/-- All rows give the same variance, namely the squared input norm divided by the dimension. -/
theorem state_sketch_hadamard_row_variance (n : ℕ) (b : Fin (2 ^ n) → ℝ) (i : Fin (2 ^ n)) :
    (∑ j, (forrelationHadamard n i j * b j) ^ 2) = (∑ j, b j ^ 2) / (2 : ℝ) ^ n := by
  simp_rw [mul_pow, forrelationHadamard_entry_sq, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- Markov's inequality and the finite union bound for all coordinates of the signed transform. -/
theorem state_sketch_hadamard_tail {Ω : Type} [Fintype Ω] [Nonempty Ω] (n k : ℕ)
    (b : Fin (2 ^ n) → ℝ) (X : Ω → SignCube (Fin (2 ^ n))) (hX : KWiseIndependent X (2 * k))
    (hk : 0 < k) (w : ℝ) (hw : 0 < w) :
    uniformMean (fun ω => if ∃ i, w < |stateSketchSignedHadamard n b (X ω) i| then 1 else 0) ≤
      (2 : ℝ) ^ n * (((k : ℝ) * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n)) / w ^ 2) ^ k := by
  let Y (i : Fin (2 ^ n)) (ω : Ω) := stateSketchSignedHadamard n b (X ω) i
  have hterm (i : Fin (2 ^ n)) (ω : Ω) : 0 ≤ (w ^ (2 * k))⁻¹ * Y i ω ^ (2 * k) := by
    apply mul_nonneg (inv_nonneg.mpr (pow_nonneg hw.le _))
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hpoint (ω : Ω) :
      (if ∃ i, w < |Y i ω| then 1 else 0) ≤ ∑ i, (w ^ (2 * k))⁻¹ * Y i ω ^ (2 * k) := by
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      calc
        1 ≤ (w ^ (2 * k))⁻¹ * Y i ω ^ (2 * k) := by
          rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hw _), one_mul, ← pow_abs_two_mul (Y i ω)]
          exact pow_le_pow_left₀ hw.le hi.le _
        _ ≤ _ := Finset.single_le_sum (fun j _ => hterm j ω) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun j _ => hterm j ω
  change uniformMean (fun ω => if ∃ i, w < |Y i ω| then 1 else 0) ≤ _
  calc
    _ ≤ uniformMean (fun ω => ∑ i, (w ^ (2 * k))⁻¹ * Y i ω ^ (2 * k)) := by
      unfold uniformMean
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hpoint ω) (by positivity)
    _ = ∑ i, (w ^ (2 * k))⁻¹ * uniformMean (fun ω => Y i ω ^ (2 * k)) := uniformMean_sum_mul _ _
    _ ≤ ∑ _i : Fin (2 ^ n), (w ^ (2 * k))⁻¹ *
        ((k : ℝ) * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n)) ^ k := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [Y, state_sketch_hadamard_coord]
      simpa only [state_sketch_hadamard_row_variance] using
        state_sketch_seeded_even_moment (fun j => forrelationHadamard n i j * b j) X hX hk
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, div_pow, ← pow_mul]
      congr 1
      exact (div_eq_inv_mul _ _).symm

/-- The logarithmic threshold compensates exactly for rounding the moment order down. -/
private theorem state_sketch_floor_log_budget (L : ℝ) (hL : 1 ≤ L) :
    (2 : ℝ) ^ L ≤ (2 * L / (⌊L⌋₊ : ℝ)) ^ ⌊L⌋₊ := by
  let k := ⌊L⌋₊
  let r := L - (k : ℝ)
  have hk : 0 < k := Nat.floor_pos.mpr hL
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hr₁ : r ≤ 1 := by
    dsimp [r, k]
    linarith [Nat.lt_floor_add_one L]
  have hchord := (convexOn_rpow_left (b := 2) (by norm_num)).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hr₁) hr
    (sub_add_cancel 1 r)
  have h₁ : (2 : ℝ) ^ r ≤ 1 + r := by
    norm_num [smul_eq_mul] at hchord
    linarith
  have h₂ : 1 + r ≤ (L / (k : ℝ)) ^ k := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r / (k : ℝ) by linarith [div_nonneg hr hk'.le]) k
    have hm : (k : ℝ) * (r / (k : ℝ)) = r := by field_simp [hk'.ne']
    have he : 1 + r / (k : ℝ) = L / (k : ℝ) := by
      dsimp [r]
      field_simp [hk'.ne']
      ring
    rwa [hm, he] at h
  change (2 : ℝ) ^ L ≤ (2 * L / (k : ℝ)) ^ k
  calc
    _ = (2 : ℝ) ^ k * (2 : ℝ) ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [r]
      ring
    _ ≤ (2 : ℝ) ^ k * (L / (k : ℝ)) ^ k := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)
    _ = _ := by rw [← mul_pow, mul_div_assoc]

/-- For any sign distribution of the required independence order, the
failure probability at the threshold of Lemma D.27 is at most `δ`. -/
theorem state_sketch_log_flatten {Ω : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ) (hn : 0 < n)
    (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (X : Ω → SignCube (Fin (2 ^ n)))
    (hX : KWiseIndependent X (2 * ⌊Real.logb 2 ((2 : ℝ) ^ n / δ)⌋₊))
    (b : Fin (2 ^ n) → ℝ) :
    let L := Real.logb 2 ((2 : ℝ) ^ n / δ)
    uniformMean (fun s => if ∃ i, Real.sqrt (2 * L * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n)) <
      |stateSketchSignedHadamard n b (X s) i| then 1 else 0) ≤ δ := by
  let N := (2 : ℝ) ^ n
  let L := Real.logb 2 (N / δ)
  let k := ⌊L⌋₊
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₂ : 2 ≤ N := by
    simpa [N] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n by omega))
  have hL : 1 ≤ L := by
    dsimp [L]
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (div_pos hN hδ)).mpr
    rw [Real.rpow_one, le_div_iff₀ hδ]
    linarith
  have hk : 0 < k := Nat.floor_pos.mpr hL
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hL' : 0 < L := by linarith
  let v := (∑ j, b j ^ 2) / N
  have hv : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN.le
  change uniformMean (fun s => if ∃ i, Real.sqrt (2 * L * v) <
    |stateSketchSignedHadamard n b (X s) i| then 1 else 0) ≤ δ
  rcases hv.eq_or_lt with hv | hv
  · have hz : (∑ j, b j ^ 2) = 0 := (div_eq_zero_iff.mp hv.symm).resolve_right hN.ne'
    have hb (j : Fin (2 ^ n)) : b j = 0 := by
      have hsq := Finset.single_le_sum (s := Finset.univ) (f := fun j => b j ^ 2)
        (fun j _ => sq_nonneg (b j)) (Finset.mem_univ j)
      rw [hz] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hzero (x : SignCube (Fin (2 ^ n))) : stateSketchSignedHadamard n b x = 0 := by
      unfold stateSketchSignedHadamard
      have h : (fun j => boolSign (x j) * b j) = 0 := by
        funext j
        simp [hb]
      rw [h, mulVec_zero]
    simpa [← hv, hzero, uniformMean] using hδ.le
  · have hw : 0 < 2 * L * v := by positivity
    have htail := state_sketch_hadamard_tail n k b X hX hk _
      (Real.sqrt_pos.2 hw)
    change _ ≤ N * (((k : ℝ) * v) / (Real.sqrt (2 * L * v)) ^ 2) ^ k at htail
    rw [Real.sq_sqrt hw.le] at htail
    have hratio : (k : ℝ) * v / (2 * L * v) = (2 * L / (k : ℝ))⁻¹ := by
      field_simp [hk'.ne', hv.ne', hL'.ne']
    rw [hratio, inv_pow, ← div_eq_mul_inv] at htail
    have hbudget : N / δ ≤ (2 * L / (k : ℝ)) ^ k := by
      have he : (2 : ℝ) ^ L = N / δ := Real.rpow_logb (by norm_num) (by norm_num) (div_pos hN hδ)
      rw [← he]
      exact state_sketch_floor_log_budget L hL
    have hp : 0 < (2 * L / (k : ℝ)) ^ k := by positivity
    apply htail.trans
    rw [div_le_iff₀ hp]
    simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp hbudget

/-- The same polynomial seed works for every fixed real input. A larger seed
also works, including the `4*k*n` bits used in the state preparation proof. -/
theorem state_sketch_polynomial_flatten (n t : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ht : 2 * ⌊Real.logb 2 ((2 : ℝ) ^ n / δ)⌋₊ ≤ t) :
    let L := Real.logb 2 ((2 : ℝ) ^ n / δ)
    ∃ h : Fin (2 ^ (t * n)) → Fin (2 ^ n) → Bool,
      KWiseIndependent (fun s j => !(h s j)) t ∧
      ∀ b : Fin (2 ^ n) → ℝ,
        eventProbability (fun s => ∃ i, Real.sqrt (2 * L * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n)) <
          |stateSketchSignedHadamard n b (fun j => !(h s j)) i|) ≤ δ := by
  obtain ⟨h, _, hX⟩ := state_sketch_exact_polynomial_seed n t hn
  refine ⟨h, hX, fun b => ?_⟩
  have hX' : KWiseIndependent (fun s j => !(h s j)) (2 * ⌊Real.logb 2 ((2 : ℝ) ^ n / δ)⌋₊) :=
    fun S hS g => hX S (hS.trans ht) g
  have hm := state_sketch_log_flatten n hn δ hδ hδ₁ (fun s j => !(h s j)) hX' b
  simp only [uniformMean, Fintype.card_fin] at hm
  simp only [eventProbability_indicator]
  refine le_trans ?_ hm
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro s _
  split_ifs <;> norm_num


end
end
end QuantumMachineLearning.Papers.MassiveData26
