module

public import QuantumMachineLearning.Papers.LearningExperiments21.VirtualCoolingReadout
public import QuantumMachineLearning.Papers.InformationBounds21.FiniteTrainingRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finite-copy accuracy for the near-term PCA estimator

The two scores in one record come from separate input pairs. The denominator
is purity, and its promised positive lower bound is used to control the ratio.
This supplies a dimension-independent sample bound for the upper-bound task
of Theorem 9 of arXiv:2112.00778v1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open QuantumMachineLearning.Papers.InformationBounds21
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (independent)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono eventMass_or_le)
open scoped BigOperators ComplexOrder Matrix

noncomputable section
@[expose] public section

/-- The real score of a binary Hadamard-test outcome. -/
def coolingSign (b : Bool) : ℝ := if b then 1 else -1

private theorem coolingSign_mem (b : Bool) : coolingSign b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> norm_num [coolingSign]

private theorem ratio_error {γ n d x y : ℝ} (hγ : 0 < γ) (hd : γ ≤ d) (hn : |n| ≤ d)
    (hx : |x - n| ≤ γ / 10) (hy : |y - d| ≤ γ / 10) :
    |x / y - n / d| ≤ 2 / 9 := by
  have hd' : 0 < d := by linarith
  have hy' : 9 * γ / 10 ≤ y := by linarith [(abs_le.mp hy).1]
  have hypos : 0 < y := by linarith
  have hnd : |n / d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd']
    exact (div_le_one hd').mpr hn
  rw [show x / y - n / d = ((x - n) - n / d * (y - d)) / y by
    field_simp [hd'.ne', hypos.ne']
    ring]
  rw [abs_div, abs_of_pos hypos]
  apply (div_le_iff₀ hypos).mpr
  calc
    _ ≤ |x - n| + |n / d * (y - d)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x - n) (-(n / d * (y - d)))
    _ ≤ γ / 10 + γ / 10 := by
      rw [abs_mul]
      have hproduct := mul_le_mul hnd hy (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
      rw [one_mul] at hproduct
      exact add_le_add hx hproduct
    _ ≤ _ := by linarith

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One record consists of two independent binary Hadamard tests, one with
the supplied observable and one with the identity. It consumes four copies. -/
def coolingRecordLaw (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hA : Aᴴ * A = 1) : FinDist (Bool × Bool) :=
  trainingPairLaw
    (coolingLaw ρ hρ htr (coolingUnitary A) (coolingUnitary_conjTranspose_mul A hA))
    (fun _ => coolingLaw ρ hρ htr (coolingUnitary 1)
      (coolingUnitary_conjTranspose_mul 1 (by simp)))

private theorem trainingPairLaw_const_expect (p q : FinDist Bool) (f : Bool → ℝ) :
    (trainingPairLaw p (fun _ => q)).expect (fun x => f x.1) = p.expect f ∧
    (trainingPairLaw p (fun _ => q)).expect (fun x => f x.2) = q.expect f := by
  constructor
  · simp only [FinDist.expect, trainingPairLaw, Fintype.sum_prod_type, mul_right_comm,
      ← Finset.mul_sum, q.sum_one, mul_one]
  · simp only [FinDist.expect, trainingPairLaw, Fintype.sum_prod_type,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, p.sum_one, one_mul]

/-- Divide the sample mean of the observable-weighted SWAP score by the
sample mean of the purity score. -/
def coolingRatio {m : ℕ} (record : Fin m → Bool × Bool) : ℝ :=
  empiricalScore (fun b => coolingSign b.1) record /
    empiricalScore (fun b => coolingSign b.2) record

/-- A quantitative purity promise gives a dimension-independent concentration
bound on the quadratic ratio. The two binary scores each contribute one
two-sided Hoeffding tail. -/
theorem coolingRatio_quarter_tail (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hA : Aᴴ * A = 1) {γ : ℝ} (hγ : 0 < γ) (hpurity : γ ≤ (trace (ρ * ρ)).re)
    (hbounded : |(trace (A * (ρ * ρ))).re| ≤ (trace (ρ * ρ)).re) {m : ℕ} (hm : 0 < m) :
    (coolingRecordLaw ρ A hρ htr hA).probEvent (fun record : Fin m → Bool × Bool =>
      (1 : ℝ) / 4 ≤ |coolingRatio record - (trace (A * (ρ * ρ))).re /
        (trace (ρ * ρ)).re|) ≤ 4 * Real.exp (-(m : ℝ) * (γ / 10) ^ 2 / 2) := by
  classical
  let law := coolingRecordLaw ρ A hρ htr hA
  let n := (trace (A * (ρ * ρ))).re
  let d := (trace (ρ * ρ)).re
  let scoreN : Bool × Bool → ℝ := fun b => coolingSign b.1
  let scoreD : Bool × Bool → ℝ := fun b => coolingSign b.2
  have hmean := trainingPairLaw_const_expect
    (coolingLaw ρ hρ htr (coolingUnitary A) (coolingUnitary_conjTranspose_mul A hA))
    (coolingLaw ρ hρ htr (coolingUnitary 1) (coolingUnitary_conjTranspose_mul 1 (by simp)))
    coolingSign
  have hn : law.expect scoreN = n := hmean.1.trans (coolingLaw_quadratic_mean ρ A hρ htr hA)
  have hidentity := coolingLaw_quadratic_mean ρ (1 : Matrix I I ℂ) hρ htr (by simp)
  have htraceIdentity : (trace ((1 : Matrix I I ℂ) * (ρ * ρ))).re = d := by simp [d]
  have hd : law.expect scoreD = d := hmean.2.trans (hidentity.trans htraceIdentity)
  have hu : (0 : ℝ) < γ / 10 := div_pos hγ (by norm_num)
  have htailN := empiricalScore_tail law scoreN hm
    (fun b => coolingSign_mem b.1) hu
  have htailD := empiricalScore_tail law scoreD hm
    (fun b => coolingSign_mem b.2) hu
  rw [hn] at htailN
  rw [hd] at htailD
  let p := independent (fun _ : Fin m => law)
  let badN (record : Fin m → Bool × Bool) := γ / 10 ≤ |empiricalScore scoreN record - n|
  let badD (record : Fin m → Bool × Bool) := γ / 10 ≤ |empiricalScore scoreD record - d|
  have hsub := eventMass_mono p
    (fun record => (1 : ℝ) / 4 ≤ |coolingRatio record - n / d|)
    (fun record => badN record ∨ badD record) (by
      intro record hbad
      by_contra h
      simp only [badN, badD, not_or, not_le] at h
      have hratio := ratio_error hγ hpurity hbounded h.1.le h.2.le
      change (1 : ℝ) / 4 ≤ |empiricalScore scoreN record / empiricalScore scoreD record - n / d|
        at hbad
      linarith)
  refine hsub.trans ((eventMass_or_le p badN badD).trans ((add_le_add htailN htailD).trans ?_))
  linarith

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
