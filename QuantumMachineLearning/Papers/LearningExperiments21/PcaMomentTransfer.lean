module

public import QuantumMachineLearning.Papers.LearningExperiments21.MaskedLikelihood
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PCA likelihood lower bound from mixed overlap moments

Equations (E11)–(E25) of arXiv:2112.00778v1 expand each adaptive
leaf's likelihood ratio into a nonnegative combination of joint
overlap moments. This module proves that transfer for a finite state
ensemble. The overlap moments and one-step Born representation are inputs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.NoisyLearn26.MainResults (tvDist)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- A seed is drawn once for all experimental rounds at the leaf. Each
factor mixes the null weight with the hidden-state overlap weight. -/
def pcaLeafRatio {Z : Type*} {t : ℕ} (mix : Fin t → ℝ) (overlap : Z → Fin t → ℝ) (z : Z) : ℝ :=
  ∏ i, (mix i * overlap z i + (1 - mix i))

/-- Expand each likelihood factor over its two blocks. Lower bounds on all
selected overlap products then bound the whole adaptive leaf ratio. -/
theorem pcaLeafRatio_expect_lower {Z : Type*} [Fintype Z] {t : ℕ}
    (prior : FinDist Z) (mix : Fin t → ℝ) (overlap : Z → Fin t → ℝ) (c : ℝ)
    (hmix : ∀ i, mix i ∈ Set.Icc (0 : ℝ) 1)
    (hmoment : ∀ S : Finset (Fin t), c ≤ prior.expect (fun z => ∏ i ∈ S, overlap z i)) :
    c ≤ prior.expect (pcaLeafRatio mix overlap) := by
  let coeff (S : Finset (Fin t)) := (∏ i ∈ S, mix i) * (∏ i ∈ Sᶜ, (1 - mix i))
  have hcoeff (S : Finset (Fin t)) : 0 ≤ coeff S :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => (hmix i).1))
      (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hmix i).2))
  have hnorm : (∑ S, coeff S) = 1 := by
    unfold coeff
    rw [← Fintype.prod_add]
    simp
  have hexpand (z : Z) : pcaLeafRatio mix overlap z =
      ∑ S : Finset (Fin t), coeff S * ∏ i ∈ S, overlap z i := by
    rw [pcaLeafRatio, Fintype.prod_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_mul_distrib]
    dsimp only [coeff]
    ring
  have hsum : prior.expect (pcaLeafRatio mix overlap) =
      ∑ S : Finset (Fin t), coeff S * prior.expect (fun z => ∏ i ∈ S, overlap z i) := by
    simp only [FinDist.expect, hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum, ← one_mul c, ← hnorm, Finset.sum_mul]
  exact Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (hmoment S) (hcoeff S))

/-- The actual finite mixture of the alternative leaf laws. -/
def pcaMixtureLaw {Z X : Type*} [Fintype Z] [Fintype X] (prior : FinDist Z)
    (alternative : Z → FinDist X) : FinDist X where
  prob x := prior.expect (fun z => (alternative z).prob x)
  nonneg x := Finset.sum_nonneg (fun z _ => mul_nonneg (prior.nonneg z) ((alternative z).nonneg x))
  sum_one := by
    unfold FinDist.expect
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, FinDist.sum_one, mul_one, prior.sum_one]

/-- Equations (E24)–(E25): the null-versus-mixture variation is at most
the common deficit implied by the mixed overlap bounds at the leaves. -/
theorem pcaMixtureLaw_tv_of_moments {Z X : Type*} [Fintype Z] [Fintype X] {t : ℕ}
    (prior : FinDist Z) (null : FinDist X) (alternative : Z → FinDist X)
    (mix : X → Fin t → ℝ) (overlap : X → Z → Fin t → ℝ) (c : ℝ) (hc : c ≤ 1)
    (hmix : ∀ x i, mix x i ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ x (S : Finset (Fin t)), c ≤ prior.expect (fun z => ∏ i ∈ S, overlap x z i))
    (hfactor : ∀ x z, (alternative z).prob x = null.prob x * pcaLeafRatio (mix x) (overlap x) z) :
    tvDist null.prob (pcaMixtureLaw prior alternative).prob ≤ 1 - c := by
  rw [tvDist_eq_positive_deficit]
  have hlo (x : X) : null.prob x * c ≤ (pcaMixtureLaw prior alternative).prob x := by
    have h := pcaLeafRatio_expect_lower prior (mix x) (overlap x) c (hmix x) (hmom x)
    simp only [pcaMixtureLaw, FinDist.expect, hfactor, mul_left_comm (prior.prob _) (null.prob x),
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (null.nonneg x)
  calc
    _ ≤ ∑ x, null.prob x * (1 - c) := by
      apply Finset.sum_le_sum
      intro x _
      exact max_le (mul_nonneg (null.nonneg x) (sub_nonneg.mpr hc)) (by
        rw [mul_sub, mul_one]
        linarith [hlo x])
    _ = _ := by rw [← Finset.sum_mul, null.sum_one, one_mul]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
