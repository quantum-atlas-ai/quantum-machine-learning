module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaClockCalibration
public import QuantumMachineLearning.Papers.InformationBounds21.MagnitudeEstimation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Measurement after principal-component selection

Each fresh copy phase-estimation run returns either rejection or the
observable measurement on the retained data. The ratio of the two sample
means estimates the retained-state mean using the same execution record.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.HspRecovery.SieveLaw (normalizedPositiveBranch)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore empiricalScore_tail)
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- Accept with probability `a` and, on acceptance, return a sample
from the specified conditional law. -/
def pcaAcceptedLaw {O : Type*} [Fintype O] (p : FinDist O) (a : ℝ)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) : FinDist (Option O) where
  prob
    | none => 1 - a
    | some i => a * p.prob i
  nonneg
    | none => sub_nonneg.mpr ha₁
    | some i => mul_nonneg ha (p.nonneg i)
  sum_one := by
    rw [Fintype.sum_option]
    change 1 - a + (∑ i, a * p.prob i) = 1
    rw [← Finset.mul_sum, p.sum_one, mul_one]
    ring

/-- The observable readout of a single actual copy-PCA run. The retained
branch is measured with the observable's spectral POVM. -/
def pcaObservableRun {D M n : ℕ} (hM : 2 ≤ M) (hn : 0 < n)
    (ρ : Operator D) (hρ : IsDensityOperator ρ)
    (A : Operator D) (hA : A.IsHermitian) (E : Finset (Fin M)) : FinDist (Option (Fin D)) :=
  let X := sineActual D M n hM ρ
  let kept := sineSelected (n := n) hM ρ E
  have hx := sine_actual_error hM hn ρ hρ
  have hpd : kept.PosSemidef := selectClock_pos E X hx.1
  have ha₁ : kept.trace.re ≤ 1 :=
    (selectClock_tni E X hx.1).trans_eq (by rw [show trace X = 1 from hx.2.1, Complex.one_re])
  if hp : 0 < kept.trace.re then
    pcaAcceptedLaw (povmLaw (observablePOVM A hA) (normalizedPositiveBranch kept)
      (normalize_density kept hpd hp)) kept.trace.re hp.le ha₁
  else
    pcaAcceptedLaw (povmLaw (observablePOVM A hA) ρ hρ) 0 (by norm_num) (by norm_num)

/-- The probability of rejection and each accepted label is the Born
probability of measuring the actual clock-selected data block. -/
theorem pca_observable_born {D M n : ℕ} (hM : 2 ≤ M) (hn : 0 < n)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (A : Operator D) (hA : A.IsHermitian)
    (E : Finset (Fin M)) :
    let kept := sineSelected (n := n) hM ρ E
    let law := pcaObservableRun hM hn ρ hρ A hA E
    law.prob none = 1 - kept.trace.re ∧ ∀ i : Fin D,
      law.prob (some i) = (trace (((observablePOVM A hA).mats i).mat * kept)).re := by
  let kept := sineSelected (n := n) hM ρ E
  have hpd : kept.PosSemidef := selectClock_pos E _ (sine_actual_error hM hn ρ hρ).1
  change (pcaObservableRun hM hn ρ hρ A hA E).prob none = 1 - kept.trace.re ∧ _
  by_cases hp : 0 < kept.trace.re
  · unfold pcaObservableRun
    rw [dite_eq_left hp]
    refine ⟨rfl, fun i => ?_⟩
    change kept.trace.re * (povmLaw (observablePOVM A hA) (normalizedPositiveBranch kept)
      (normalize_density kept hpd hp)).prob i = _
    rw [povmLaw_prob]
    have hscale : ((kept.trace.re : ℂ) • normalizedPositiveBranch kept) = kept := by
      rw [normalizedPositiveBranch, ite_eq_left hp, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hp.ne'), one_smul]
    calc
      _ = (trace (((observablePOVM A hA).mats i).mat *
          (((kept.trace.re : ℂ) • normalizedPositiveBranch kept)))).re := by
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := by rw [hscale]
  · have hre : kept.trace.re = 0 :=
      le_antisymm (le_of_not_gt hp) (RCLike.nonneg_iff.mp hpd.trace_nonneg).1
    have him : kept.trace.im = 0 := (RCLike.nonneg_iff.mp hpd.trace_nonneg).2
    have hzero : kept = 0 := hpd.trace_eq_zero_iff.mp (Complex.ext hre him)
    unfold pcaObservableRun
    rw [dite_eq_right hp]
    constructor
    · change (1 - 0 : ℝ) = 1 - kept.trace.re
      rw [hre]
    · intro i
      change (0 : ℝ) * _ = (trace (((observablePOVM A hA).mats i).mat * kept)).re
      simp [hzero]

/-- The observable score uses zero on rejected runs. -/
def pcaObservableScore {D : ℕ} {A : Operator D} (hA : A.IsHermitian) :
    Option (Fin D) → ℝ
  | none => 0
  | some i => hA.eigenvalues i

/-- The empirical denominator counts accepted runs. -/
def pcaAcceptanceScore {D : ℕ} : Option (Fin D) → ℝ
  | none => 0
  | some _ => 1

/-- The mean score divided by the empirical acceptance frequency. -/
def pcaObservableEstimate {D s : ℕ} {A : Operator D} (hA : A.IsHermitian)
    (record : Fin s → Option (Fin D)) : ℝ :=
  empiricalScore (pcaObservableScore hA) record /
    empiricalScore pcaAcceptanceScore record

/-- The observable and acceptance scores have the unnormalized means
of the actual selected branch. -/
theorem pca_observable_means {D M n : ℕ} (hM : 2 ≤ M) (hn : 0 < n)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (A : Operator D) (hA : A.IsHermitian)
    (E : Finset (Fin M)) (hp : 0 < (sineSelected (n := n) hM ρ E).trace.re) :
    let kept := sineSelected (n := n) hM ρ E
    let law := pcaObservableRun hM hn ρ hρ A hA E
    law.expect pcaAcceptanceScore = kept.trace.re ∧
    law.expect (pcaObservableScore hA) = kept.trace.re *
      (trace (A * normalizedPositiveBranch kept)).re := by
  let kept := sineSelected (n := n) hM ρ E
  let p := povmLaw (observablePOVM A hA) (normalizedPositiveBranch kept)
    (normalize_density kept (selectClock_pos E _ (sine_actual_error hM hn ρ hρ).1) hp)
  have ha₁ : kept.trace.re ≤ 1 := by
    have hx := sine_actual_error hM hn ρ hρ
    exact (selectClock_tni E _ hx.1).trans_eq (by rw [hx.2.1, Complex.one_re])
  change (pcaObservableRun hM hn ρ hρ A hA E).expect pcaAcceptanceScore = _ ∧
    (pcaObservableRun hM hn ρ hρ A hA E).expect (pcaObservableScore hA) = _
  have hl : pcaObservableRun hM hn ρ hρ A hA E = pcaAcceptedLaw p kept.trace.re hp.le ha₁ := by
    unfold pcaObservableRun
    exact dite_eq_left hp
  rw [hl]
  constructor
  · rw [FinDist.expect, Fintype.sum_option]
    change (1 - kept.trace.re) * 0 + (∑ i, (kept.trace.re * p.prob i) * 1) = _
    rw [mul_zero, zero_add]
    simp only [mul_one, ← Finset.mul_sum, p.sum_one]
    rfl
  · rw [FinDist.expect, Fintype.sum_option]
    change (1 - kept.trace.re) * 0 + (∑ i, (kept.trace.re * p.prob i) * hA.eigenvalues i) = _
    simp only [mul_zero, zero_add, mul_assoc, ← Finset.mul_sum]
    rw [← observable_mean A (normalizedPositiveBranch kept) hA
      (normalize_density kept (selectClock_pos E _ (sine_actual_error hM hn ρ hρ).1) hp)]
    rfl


/-- Outcomes of the spectral measurement lie in the unit interval
when the observable has operator norm at most one. -/
private theorem observable_abs_le_one {D : ℕ} {A : Operator D} (hA : A.IsHermitian)
    (hAn : ‖A‖ ≤ 1) (i : Fin D) : |hA.eigenvalues i| ≤ 1 := by
  let : Nonempty (Fin D) := ⟨i⟩
  have h := spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i)
  exact (by simpa only [Real.norm_eq_abs] using h : |hA.eigenvalues i| ≤ ‖A‖).trans hAn

/-- The expectation of any score bounded in absolute value by one
is itself bounded in absolute value by one. -/
private theorem abs_expect_le_one {O : Type} [Fintype O] (p : FinDist O)
    (f : O → ℝ) (hf : ∀ o, |f o| ≤ 1) : |p.expect f| ≤ 1 := by
  calc
    _ ≤ ∑ o, |p.prob o * f o| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o, p.prob o := by
      apply Finset.sum_le_sum
      intro o _
      rw [abs_mul, abs_of_nonneg (p.nonneg o)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf o) (p.nonneg o)
    _ = 1 := p.sum_one

/-- With both score means resolved to `γ/32`, the quotient resolves
the conditional mean to within one eighth. -/
private theorem retained_ratio_error {γ a μ x y : ℝ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hμ : |μ| ≤ 1)
    (hx : |x - a * μ| ≤ γ / 32) (hy : |y - a| ≤ γ / 32) :
    |x / y - μ| ≤ 1 / 8 := by
  have hlow : 31 * γ / 32 ≤ y := by linarith [(abs_le.mp hy).1]
  have hypos : 0 < y := by linarith
  rw [show x / y - μ = ((x - a * μ) - μ * (y - a)) / y by field_simp [hypos.ne']; ring]
  rw [abs_div, abs_of_pos hypos]
  apply (div_le_iff₀ hypos).2
  calc
    _ ≤ |x - a * μ| + |μ * (y - a)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x - a * μ) (-(μ * (y - a)))
    _ ≤ γ / 32 + γ / 32 := by
      rw [abs_mul]
      have hmul := mul_le_mul hμ hy (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
      rw [one_mul] at hmul
      exact add_le_add hx hmul
    _ ≤ _ := by linarith

/-- From the actual retained-branch records, the prediction is within
one quarter of the principal expectation except for two Hoeffding tails. -/
theorem pca_observable_readout_tail {D M n s : ℕ} (hM : 2 ≤ M) (hn : 0 < n)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (A R : Operator D)
    (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1) (E : Finset (Fin M)) (hs : 0 < s)
    (γ : ℝ) (hγ : 0 < γ) (ha : γ ≤ (sineSelected (n := n) hM ρ E).trace.re)
    (herr : (normalizedPositiveBranch (sineSelected (n := n) hM ρ E) - R).traceNorm ≤ 1 / 8) :
    let law := pcaObservableRun hM hn ρ hρ A hA E
    law.probEvent (fun y : Fin s → Option (Fin D) =>
      (1 : ℝ) / 4 < |pcaObservableEstimate hA y - (trace (A * R)).re|) ≤
      4 * Real.exp (-(s : ℝ) * (γ / 32) ^ 2 / 2) := by
  classical
  let law := pcaObservableRun hM hn ρ hρ A hA E
  let kept := sineSelected (n := n) hM ρ E
  let μ := (trace (A * normalizedPositiveBranch kept)).re
  have hp : 0 < kept.trace.re := hγ.trans_le ha
  have hσ := normalize_density kept (selectClock_pos E _ (sine_actual_error hM hn ρ hρ).1) hp
  have hmean := observable_mean A (normalizedPositiveBranch kept) hA hσ
  have hμ : |μ| ≤ 1 := by
    change |(trace (A * normalizedPositiveBranch kept)).re| ≤ 1
    rw [← hmean]
    exact abs_expect_le_one _ _ (observable_abs_le_one hA hAn)
  have hbias : |μ - (trace (A * R)).re| ≤ 1 / 8 := by
    change |(trace (A * normalizedPositiveBranch kept)).re - (trace (A * R)).re| ≤ 1 / 8
    rw [← hmean]
    exact (observable_bias A _ R hA hσ).trans
      ((mul_le_mul hAn herr (Matrix.traceNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _))
  have hN (o : Option (Fin D)) : pcaObservableScore hA o ∈ Set.Icc (-1 : ℝ) 1 := by
    cases o with
    | none => norm_num [pcaObservableScore, Set.mem_Icc]
    | some i => exact abs_le.mp (observable_abs_le_one hA hAn i)
  have hD (o : Option (Fin D)) : pcaAcceptanceScore o ∈ Set.Icc (-1 : ℝ) 1 := by
    cases o <;> norm_num [pcaAcceptanceScore, Set.mem_Icc]
  obtain ⟨hmD, hmN⟩ := pca_observable_means hM hn ρ hρ A hA E hp
  have hu : 0 < γ / 32 := by positivity
  have htN := empiricalScore_tail law (pcaObservableScore hA) hs hN hu
  have htD := empiricalScore_tail law pcaAcceptanceScore hs hD hu
  change law.expect pcaAcceptanceScore = kept.trace.re at hmD
  change law.expect (pcaObservableScore hA) = kept.trace.re * μ at hmN
  rw [hmN] at htN
  rw [hmD] at htD
  let Q := independent (fun _ : Fin s => law)
  let badN (y : Fin s → Option (Fin D)) :=
    γ / 32 ≤ |empiricalScore (pcaObservableScore hA) y - kept.trace.re * μ|
  let badD (y : Fin s → Option (Fin D)) :=
    γ / 32 ≤ |empiricalScore pcaAcceptanceScore y - kept.trace.re|
  apply (eventMass_mono Q _ (fun y => badN y ∨ badD y) ?_).trans
    ((eventMass_or_le Q badN badD).trans ((add_le_add htN htD).trans ?_))
  · intro y hy
    by_contra h
    simp only [badN, badD, not_or, not_le] at h
    have hratio : |pcaObservableEstimate hA y - μ| ≤ 1 / 8 :=
      retained_ratio_error hγ ha hμ h.1.le h.2.le
    have htriangle := abs_sub_le (pcaObservableEstimate hA y) μ (trace (A * R)).re
    linarith
  · linarith

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
