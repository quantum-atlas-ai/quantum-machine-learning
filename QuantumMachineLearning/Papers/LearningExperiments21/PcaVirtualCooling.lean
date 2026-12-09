module

public import QuantumMachineLearning.Papers.LearningExperiments21.VirtualCoolingEstimate
public import QuantumMachineLearning.Papers.LearningExperiments21.PcaHardStates
public import QuantumMachineLearning.Papers.LearningExperiments21.PauliOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Near-term PCA upper bound from a spectral gap

Theorem 9 of arXiv:2112.00778v1 promises a positive gap over the other
eigenvalues. A gap lower bound gives a purity lower bound. The estimator
then measures the normalized quadratic Z statistic using a fixed number
of two-copy tests depending only on the gap promise.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped BigOperators ComplexOrder Matrix

noncomputable section
@[expose] public section

/-- The first-qubit Z is a Hermitian involution in the block register. -/
theorem pcaFirstZ_adjoint_mul (d : ℕ) :
    (pcaFirstZ d)ᴴ = pcaFirstZ d ∧ (pcaFirstZ d)ᴴ * pcaFirstZ d = 1 := by
  have hstar : (pcaFirstZ d)ᴴ = pcaFirstZ d := by
    rw [pcaFirstZ, blockDiagonal_conjTranspose]
    congr 1
    funext b
    cases b <;> simp
  refine ⟨hstar, ?_⟩
  rw [hstar, pcaFirstZ, ← blockDiagonal_mul, ← blockDiagonal_one]
  congr 1
  funext b
  cases b <;> simp

private theorem observable_quadratic_abs_le_purity {I : Type} [Fintype I] [DecidableEq I]
    (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hstar : Aᴴ = A) (hA : Aᴴ * A = 1) :
    |(trace (A * (ρ * ρ))).re| ≤ (trace (ρ * ρ)).re := by
  have hD := posSemidef_conjTranspose_mul_self ρ
  rw [hρ.1.eq] at hD
  have hplus := trace_mul_nonneg (posSemidef_conjTranspose_mul_self (1 + A)) hD
  have hminus := trace_mul_nonneg (posSemidef_conjTranspose_mul_self (1 - A)) hD
  rw [conjTranspose_add, conjTranspose_one, add_mul, one_mul, mul_add, mul_one, hA,
    hstar] at hplus
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, mul_sub, mul_one, hA,
    hstar] at hminus
  simp only [add_mul, sub_mul, one_mul, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
    at hplus hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A lower bound on the gap between two eigenvalues of a positive state
gives the square of that gap as a lower bound on purity. -/
theorem pca_purity_of_gap {I : Type} [Fintype I] [DecidableEq I]
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (i j : I) {g : ℝ} (hg : 0 < g)
    (hgap : hρ.1.eigenvalues j + g ≤ hρ.1.eigenvalues i) :
    g ^ 2 ≤ (trace (ρ * ρ)).re := by
  rw [trace_square_eq_sum_eigenvalues_sq ρ hρ.1]
  refine (pow_le_pow_left₀ hg.le ?_ 2).trans (Finset.single_le_sum (f := fun k =>
    hρ.1.eigenvalues k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i))
  linarith [hρ.eigenvalues_nonneg j]

/-- The upper bound of Theorem 9 for a supplied gap lower bound g.
Four copies per record and the displayed number of records suffice
to achieve the accuracy and success probability of the source. -/
theorem pca_virtual_cooling_upper_bound {d : ℕ}
    (ρ : Matrix (Fin d × Bool) (Fin d × Bool) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (top other : Fin d × Bool)
    {g : ℝ} (hg : 0 < g) (hgap : hρ.1.eigenvalues other + g ≤ hρ.1.eigenvalues top) :
    let m := ⌈4000 / g ^ 4⌉₊
    (coolingRecordLaw ρ (pcaFirstZ d) hρ htr (pcaFirstZ_adjoint_mul d).2).probEvent
      (fun record : Fin m → Bool × Bool => (1 : ℝ) / 4 ≤
        |coolingRatio record - (trace (pcaFirstZ d * (ρ * ρ))).re / (trace (ρ * ρ)).re|) ≤ 1 / 5 := by
  let m := ⌈4000 / g ^ 4⌉₊
  have hceil : 4000 / g ^ 4 ≤ (m : ℝ) := Nat.le_ceil _
  have hden : 0 < g ^ 4 := pow_pos hg _
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.cast_zero] at hceil
    exact (not_le.mpr (div_pos (by norm_num) hden)) hceil
  have htail := coolingRatio_quarter_tail ρ (pcaFirstZ d) hρ htr (pcaFirstZ_adjoint_mul d).2
    (pow_pos hg 2) (pca_purity_of_gap ρ hρ top other hg hgap)
    (observable_quadratic_abs_le_purity ρ _ hρ (pcaFirstZ_adjoint_mul d).1
      (pcaFirstZ_adjoint_mul d).2) hm
  have hsample := (div_le_iff₀ hden).mp hceil
  have hexp : -(m : ℝ) * (g ^ 2 / 10) ^ 2 / 2 ≤ -20 := by
    rw [show -(m : ℝ) * (g ^ 2 / 10) ^ 2 / 2 = -((m : ℝ) * g ^ 4) / 200 by ring]
    linarith
  refine htail.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)).trans ?_)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith [Real.add_one_le_exp 20]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
