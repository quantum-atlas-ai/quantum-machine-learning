module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianChainDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terms with matching coordinates at every interior block

If the two incident links select the same coordinate in an interior
block, they delete the same coordinate of the chain character. This
is the order-`k+1` contribution of (5.16) for `k` links.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

private theorem flat_entry_abs {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) (a b : Fin N) :
    |H a b| = (Real.sqrt (N : ℝ))⁻¹ := by
  rw [← Real.sqrt_sq_eq_abs, hflat, Real.sqrt_inv]

/-- The normalized density weight of an aligned term. It depends on
the chosen path and rows, independently of the original character. -/
def forrelationGaussianAlignedWeight {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (t : Fin k → ℝ) (a : Fin (k + 1) → Fin N) (record : Fin k → Row (Fin N)) : ℝ :=
  ∏ j : Fin k,
    (Real.sqrt (N : ℝ) * H (a j.castSucc) (a j.succ) / (1 + t j)) *
      (gaussDensity ((forrelationScaledRows t record j) (a j.castSucc)) *
        gaussDensity (forrelationGaussianRight H (forrelationScaledRows t record j) (a j.succ)))

/-- The normalized weight in (5.16) has absolute value at most one. -/
theorem forrelation_gaussian_aligned_weight_abs_le {N k : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (t : Fin k → ℝ) (ht : ∀ j, 0 ≤ t j) (a : Fin (k + 1) → Fin N)
    (record : Fin k → Row (Fin N)) :
    |forrelationGaussianAlignedWeight H t a record| ≤ 1 := by
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have hγ (x : ℝ) : |gaussDensity x| ≤ 1 := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, zero_div, Real.rpow_zero] using
      forrelation_gaussDensity_iteratedDeriv_abs_le 0 x
  unfold forrelationGaussianAlignedWeight
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)).trans_eq
    Finset.prod_const_one
  rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (N : ℝ)),
    flat_entry_abs H hflat, mul_inv_cancel₀ (Real.sqrt_pos.mpr hnr).ne',
    abs_of_nonneg (by linarith [ht j] : 0 ≤ 1 + t j)]
  have hcoef : (1 : ℝ) / (1 + t j) ≤ 1 :=
    div_le_self zero_le_one (by linarith [ht j])
  have hden := (mul_le_mul (hγ ((forrelationScaledRows t record j) (a j.castSucc)))
    (hγ (forrelationGaussianRight H (forrelationScaledRows t record j) (a j.succ)))
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (mul_le_mul hcoef hden (by positivity) zero_le_one).trans_eq (one_mul _)

/-- Equation (5.16) for the summand in which adjacent links have
matching selected coordinates. One coordinate per block is deleted. -/
theorem forrelation_gaussian_aligned_term {N k : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (a : Fin (k + 1) → Fin N) :
    (∏ j : Fin k, forrelationGaussianLinkTerm H S j (t j) (a j.castSucc) (a j.succ)) =
      ((Real.sqrt (N : ℝ))⁻¹) ^ k *
        ∫ record : Fin k → Row (Fin N),
          forrelationChainCharacter (fun j => (S j).erase (a j))
            (forrelationGaussianMeans H (forrelationScaledRows t record)) *
          forrelationGaussianAlignedWeight H t a record
          ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  let c := (Real.sqrt (N : ℝ))⁻¹
  let γ := stdGaussian (Row (Fin N))
  let d (j : Fin k) (x : Row (Fin N)) :=
    (Real.sqrt (N : ℝ) * H (a j.castSucc) (a j.succ) / (1 + t j)) *
      (gaussDensity ((Real.sqrt (t j) • x) (a j.castSucc)) *
        gaussDensity (forrelationGaussianRight H (Real.sqrt (t j) • x) (a j.succ)))
  let q (j : Fin k) (x : Row (Fin N)) :=
    forrelationSmoothedBlockCharacter H ((S j.castSucc).erase (a j.castSucc))
      ((S j.succ).erase (a j.succ)) (Real.sqrt (t j) • x)
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcoef (j : Fin k) : H (a j.castSucc) (a j.succ) / (1 + t j) =
      c * (Real.sqrt (N : ℝ) * H (a j.castSucc) (a j.succ) / (1 + t j)) := by
    unfold c
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hnr).ne', one_mul]
  have hterm (j : Fin k) : forrelationGaussianLinkTerm H S j (t j) (a j.castSucc) (a j.succ) =
      c * ∫ x, q j x * d j x ∂γ := by
    unfold forrelationGaussianLinkTerm
    rw [hcoef, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [forrelationSmoothedBlockMixed, q, d]
    ring
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← integral_fintype_prod_eq_prod (fun j x => q j x * d j x)]
  refine integral_congr_ae (ae_of_all _ fun record => ?_)
  simp only [forrelation_gaussian_chain_character_factor, forrelationGaussianAlignedWeight,
    forrelationScaledRows, Finset.prod_mul_distrib, q, d]

end
end
end QuantumMachineLearning.Papers.MassiveData26
