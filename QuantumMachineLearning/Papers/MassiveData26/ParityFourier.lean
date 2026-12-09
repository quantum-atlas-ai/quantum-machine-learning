module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import QuantumMachineLearning.Papers.MassiveData26.NoisyEncoding
public import QuantumMachineLearning.Papers.MassiveData26.IndependentXor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fourier coefficients of a finite bit-string law

Lemmas E.14 and E.15 of arXiv:2604.07639v2. The latter is the
small-parity-bias criterion in Chattopadhyay et al.
(arXiv:1904.13056, Lemma 2.5).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The unnormalized coefficient of a finite distribution, equal to its mean character value. -/
def parityCoefficient {m : ℕ} (μ : FinDist (BitString m)) (mask : BitString m) : ℝ :=
  μ.expect fun x => walshKernel x mask

/-- The parity coefficient divided by `2^m` has magnitude equal to scaled parity bias (E.14). -/
theorem normalized_parityCoefficient_abs {m : ℕ} (μ : FinDist (BitString m))
    (mask : BitString m) :
    |parityCoefficient μ mask / (2 : ℝ) ^ m| = bitBias μ (fun x => innerProductNoise x mask) /
      (2 : ℝ) ^ m := by
  rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ m)]
  simp only [parityCoefficient, bitBias, xorBitSign, sign_innerProductNoise]

/-- Walsh inversion for a probability mass function with the coefficient normalization
used in the paper's Fourier expansion. -/
theorem parityCoefficient_inversion {m : ℕ} (μ : FinDist (BitString m)) (x : BitString m) :
    (∑ mask, parityCoefficient μ mask * walshKernel x mask) = μ.prob x * (2 : ℝ) ^ m := by
  classical
  calc
    _ = ∑ mask : BitString m, ∑ y : BitString m, μ.prob y * (walshKernel y mask * walshKernel x mask) := by
      simp only [parityCoefficient, FinDist.expect, Finset.sum_mul, mul_assoc]
    _ = ∑ y : BitString m, μ.prob y * (∑ mask, walshKernel y mask * walshKernel x mask) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [walsh_orthogonality, mul_ite, mul_zero]
      simp

/-- A bound on the sum of nonconstant parity biases yields pointwise closeness to uniform.
The constant character contributes exactly one to the unnormalized inversion. -/
theorem pointwise_uniform_of_parity_mass {m : ℕ} (μ : FinDist (BitString m)) (x : BitString m) {ε : ℝ}
    (h : (∑ mask ∈ Finset.univ.erase (fun _ : Fin m => false), |parityCoefficient μ mask|) ≤ ε) :
    |μ.prob x * (2 : ℝ) ^ m - 1| ≤ ε := by
  classical
  let zeroMask : BitString m := fun _ => false
  have hzero (y : BitString m) : walshKernel y zeroMask = 1 := by simp [walshKernel, zeroMask]
  have hc : parityCoefficient μ zeroMask = 1 := by
    simp only [parityCoefficient, FinDist.expect, hzero, mul_one, μ.sum_one]
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (BitString m))
    (fun mask => parityCoefficient μ mask * walshKernel x mask) (Finset.mem_univ zeroMask)
  rw [parityCoefficient_inversion, hc, hzero, mul_one] at hsplit
  rw [← hsplit, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, walshKernel, Finset.abs_prod,
    show ∀ b : Bool, |(if b then (-1 : ℝ) else 1)| = 1 by
      intro b
      cases b <;> norm_num,
    Finset.prod_const_one, mul_one] using h

/-- The size of the coordinate subset encoded by the mask. -/
def paritySupportSize {m : ℕ} (mask : BitString m) : ℕ := (Finset.univ.filter fun i => mask i).card

/-- The generating function for all masks factors one coordinate at a time. -/
private theorem sum_mask_weights (m : ℕ) (w : ℝ) :
    (∑ mask : BitString m, w ^ paritySupportSize mask) = (1 + w) ^ m := by
  classical
  have hp (mask : BitString m) :
      (∏ i, if mask i then w else 1) = w ^ paritySupportSize mask := by
    simpa [paritySupportSize] using
      (Finset.prod_ite_mem_eq (Finset.univ.filter fun i => mask i) (fun _ => w))
  rw [← Finset.sum_congr rfl (fun mask _ => hp mask)]
  rw [show (∑ mask : BitString m, ∏ i, if mask i then w else 1) =
      ∏ _ : Fin m, ∑ b : Bool, if b then w else 1 by
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (t := fun _ : Fin m => (Finset.univ : Finset Bool))
        (f := fun _ b => if b then w else 1)).symm]
  simp [add_comm]

/-- Nonempty masks have total weight at most one when a selected coordinate has weight
`1 / (2m)`. The empty cube has no nonempty masks. -/
private theorem sum_nonempty_mask_weights_le_one (m : ℕ) :
    (∑ mask ∈ Finset.univ.erase (fun _ : Fin m => false),
      ((2 : ℝ) * m)⁻¹ ^ paritySupportSize mask) ≤ 1 := by
  classical
  let zeroMask : BitString m := fun _ => false
  let w := ((2 : ℝ) * m)⁻¹
  have hz : paritySupportSize zeroMask = 0 := by simp [paritySupportSize, zeroMask]
  have htotal : (1 + w) ^ m ≤ 2 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have h1 : 1 + w ≤ Real.exp w := by simpa [add_comm] using Real.add_one_le_exp w
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + w) h1 m
      rw [← Real.exp_nat_mul] at h
      have hhalf : (m : ℝ) * w = 1 / 2 := by dsimp [w]; field_simp [hm']
      rw [hhalf] at h
      refine h.trans ?_
      have hs : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra! hbad
      nlinarith [Real.exp_one_lt_three, mul_pos (sub_pos.mpr hbad)
        (by positivity : 0 < Real.exp (1 / 2) + 2)]
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (BitString m))
    (fun mask => w ^ paritySupportSize mask) (Finset.mem_univ zeroMask)
  rw [sum_mask_weights, hz, pow_zero] at hsplit
  linarith

/-- Lemma E.15: geometric parity-bias decay forces every point probability to lie within
the relative error interval around the uniform probability. -/
theorem pointwise_uniform_of_geometric_parity_bias {m : ℕ} (μ : FinDist (BitString m))
    (x : BitString m) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ mask ≠ (fun _ : Fin m => false),
      bitBias μ (fun y => innerProductNoise y mask) ≤
        ε * (((2 : ℝ) * m)⁻¹ ^ paritySupportSize mask)) :
    (1 - ε) / (2 : ℝ) ^ m ≤ μ.prob x ∧ μ.prob x ≤ (1 + ε) / (2 : ℝ) ^ m := by
  classical
  have hm :
      (∑ mask ∈ Finset.univ.erase (fun _ : Fin m => false), |parityCoefficient μ mask|) ≤ ε := by
    have hstep : ∀ mask ∈ Finset.univ.erase (fun _ : Fin m => false),
        |parityCoefficient μ mask| ≤ ε * (((2 : ℝ) * m)⁻¹ ^ paritySupportSize mask) := by
      intro mask hmask
      simpa only [parityCoefficient, bitBias, xorBitSign, sign_innerProductNoise] using
        h mask (Finset.mem_erase.mp hmask).1
    have hsum := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum] at hsum
    exact hsum.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (sum_nonempty_mask_weights_le_one m) hε)
  obtain ⟨hl, hu⟩ := abs_le.mp (pointwise_uniform_of_parity_mass μ x hm)
  exact ⟨(div_le_iff₀ (by positivity)).2 (by linarith),
    (le_div_iff₀ (by positivity)).2 (by linarith)⟩

private theorem sum_range_pow_le_pow {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    (∑ j ∈ Finset.range t, m ^ j) ≤ m ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ m ^ t + m ^ t := Nat.add_le_add_right ih _
      _ = 2 * m ^ t := (two_mul _).symm
      _ ≤ m * m ^ t := Nat.mul_le_mul_right _ hm
      _ = _ := (pow_succ' m t).symm

private theorem card_small_parity_masks {m : ℕ} (t : ℕ) :
    (Finset.univ.filter fun mask : BitString m => paritySupportSize mask < t).card ≤
      ∑ j ∈ Finset.range t, m ^ j := by
  classical
  let support (mask : BitString m) := Finset.univ.filter (fun i => mask i)
  let layers := (Finset.range t).biUnion fun j => (Finset.univ : Finset (Fin m)).powersetCard j
  have hcard : (Finset.univ.filter fun mask : BitString m => paritySupportSize mask < t).card ≤
      layers.card := by
    refine Finset.card_le_card_of_injOn support ?_ ?_
    · intro mask hmask
      have hsmall := (Finset.mem_filter.mp hmask).2
      exact Finset.mem_biUnion.mpr ⟨paritySupportSize mask, Finset.mem_range.mpr hsmall,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · intro a _ b _ hab
      funext i
      have hh : a i = true ↔ b i = true := by
        simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using
          (show i ∈ support a ↔ i ∈ support b from by rw [hab])
      cases ha : a i <;> cases hb : b i <;> simp_all
  refine hcard.trans (Finset.card_biUnion_le.trans ?_)
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_le_sum fun j _ => Nat.choose_le_pow m j

private theorem pointwise_upper_of_short_parity_count {m t : ℕ} (ht : 0 < t)
    (μ : FinDist (BitString m)) (x : BitString m)
    (h : ∀ mask, t ≤ paritySupportSize mask →
      bitBias μ (fun y => innerProductNoise y mask) ≤ (((2 : ℝ) * m)⁻¹) ^ paritySupportSize mask) :
    μ.prob x ≤ ((∑ j ∈ Finset.range t, (m : ℝ) ^ j) + 1) / (2 : ℝ) ^ m := by
  classical
  let low := Finset.univ.filter fun mask : BitString m => paritySupportSize mask < t
  let high := Finset.univ.filter fun mask : BitString m => ¬ paritySupportSize mask < t
  have habs (v u : BitString m) : |walshKernel v u| = 1 := by
    simp only [walshKernel, Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    cases v i <;> cases u i <;> norm_num
  have hcoeff (mask : BitString m) : |parityCoefficient μ mask| ≤ 1 := by
    unfold parityCoefficient FinDist.expect
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (μ.nonneg _), habs, mul_one, μ.sum_one]
    exact le_rfl
  have hshort : (∑ mask ∈ low, |parityCoefficient μ mask|) ≤ ∑ j ∈ Finset.range t, (m : ℝ) ^ j := by
    calc
      _ ≤ ∑ _ ∈ low, (1 : ℝ) := Finset.sum_le_sum fun mask _ => hcoeff mask
      _ = (low.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_small_parity_masks (m := m) t
  have hlong : (∑ mask ∈ high, |parityCoefficient μ mask|) ≤ 1 := by
    let w := ((2 : ℝ) * m)⁻¹
    have hbound (mask : BitString m) (hmask : mask ∈ high) :
        |parityCoefficient μ mask| ≤ w ^ paritySupportSize mask := by
      have hs := h mask (le_of_not_gt (Finset.mem_filter.mp hmask).2)
      simpa only [parityCoefficient, bitBias, xorBitSign, sign_innerProductNoise] using hs
    have hnonempty : high ⊆ Finset.univ.erase (fun _ : Fin m => false) := by
      intro mask hmask
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro he
      subst mask
      have hh := (Finset.mem_filter.mp hmask).2
      exact hh (by simpa [paritySupportSize] using ht)
    exact (Finset.sum_le_sum hbound).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hnonempty (fun _ _ _ => by positivity)).trans
        (sum_nonempty_mask_weights_le_one m))
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ m)).mpr
  rw [← parityCoefficient_inversion]
  calc
    _ ≤ |∑ mask, parityCoefficient μ mask * walshKernel x mask| := le_abs_self _
    _ ≤ ∑ mask, |parityCoefficient μ mask * walshKernel x mask| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ mask ∈ low, |parityCoefficient μ mask|) + (∑ mask ∈ high, |parityCoefficient μ mask|) := by
      simp only [abs_mul, habs, mul_one]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add hshort hlong

/-- An integer-cutoff form of E.16 retaining a separate unit budget for the
geometric Fourier tail. -/
theorem pointwise_upper_of_tail_parity_bias {m t : ℕ} (hm : 2 ≤ m) (ht : 0 < t)
    (μ : FinDist (BitString m)) (x : BitString m)
    (h : ∀ mask, t ≤ paritySupportSize mask →
      bitBias μ (fun y => innerProductNoise y mask) ≤ (((2 : ℝ) * m)⁻¹) ^ paritySupportSize mask) :
    μ.prob x ≤ ((m : ℝ) ^ t + 1) / (2 : ℝ) ^ m := by
  refine (pointwise_upper_of_short_parity_count ht μ x h).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ j ∈ Finset.range t, (m : ℝ) ^ j) ≤ (m : ℝ) ^ t := by
    exact_mod_cast sum_range_pow_le_pow hm t
  exact add_le_add hsum le_rfl

private theorem one_add_sum_range_pow_le {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), m ^ j) + 1 ≤ 2 * m ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have h := Nat.mul_le_mul_right (m ^ r) hm
    rw [pow_succ' m r]
    omega

/-- Equation (426) of E.16 with the source's real degree cutoff.
The excess factor is at most twice m raised to the real cutoff. -/
theorem pointwise_upper_of_real_tail_parity_bias {m : ℕ} {t : ℝ} (hm : 2 ≤ m) (ht : 0 < t)
    (μ : FinDist (BitString m)) (x : BitString m)
    (h : ∀ mask, t ≤ (paritySupportSize mask : ℝ) →
      bitBias μ (fun y => innerProductNoise y mask) ≤ (((2 : ℝ) * m)⁻¹) ^ paritySupportSize mask) :
    μ.prob x ≤ 2 * (m : ℝ) ^ t / (2 : ℝ) ^ m := by
  let r := ⌈t⌉₊ - 1
  have htceil : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr ht
  have hr : r + 1 = ⌈t⌉₊ := by
    dsimp only [r]
    omega
  have hrt : (r : ℝ) < t := Nat.lt_ceil.mp (by omega)
  have hcard (mask : BitString m) (hs : r + 1 ≤ paritySupportSize mask) :
      bitBias μ (fun y => innerProductNoise y mask) ≤ (((2 : ℝ) * m)⁻¹) ^ paritySupportSize mask :=
    h mask (Nat.ceil_le.mp (hr ▸ hs))
  refine (pointwise_upper_of_short_parity_count (Nat.succ_pos r) μ x hcard).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 2 * (m : ℝ) ^ r := by exact_mod_cast one_add_sum_range_pow_le hm r
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ m by omega)) hrt.le) (by norm_num)

end
end
end QuantumMachineLearning.Papers.MassiveData26
