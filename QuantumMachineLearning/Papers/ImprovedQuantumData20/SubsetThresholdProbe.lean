module

public import QuantumMachineLearning.Papers.ImprovedQuantumData20.HypothesisCompatibility
import Mathlib.Tactic.Linarith

/-!
# A counted measurement for a subset threshold query

We amplify the individual comparison predicates as empirical tests on
the same tensor block. A scaled resolvent of the sum of the amplified
effects gives the actual binary POVM for a subset query. The measurement
is fixed from the candidate effects and the two thresholds before any
copy of the unknown state is used.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.ImprovedQuantumData20

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore)
open scoped RealInnerProductSpace

noncomputable section
@[expose] public section

variable {I K : Type} [Fintype I] [DecidableEq I]

/-- The effect that accepts when the empirical acceptance frequency strictly exceeds the cutoff. -/
def frequencyThresholdEffect (E : HermitianMat I ℂ) (hE : 0 ≤ E) (hE₁ : E ≤ 1)
    (q : ℕ) (cutoff : ℝ) : HermitianMat (Fin q → I) ℂ :=
  copyEventEffect (hypothesisBinaryMeasurement E hE hE₁) q
    (fun r => cutoff < empiricalScore hypothesisBit r)

/-- If the true mean is below the cutoff by the margin, false acceptance has a Hoeffding tail. -/
theorem frequencyThresholdEffect_low (ρ : MState I) (E : HermitianMat I ℂ)
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) {q : ℕ} (hq : 0 < q)
    (cutoff u : ℝ) (hu : 0 < u) (h : hypothesisBorn ρ E + u ≤ cutoff) :
    hypothesisBorn (ρ.npow q) (frequencyThresholdEffect E hE hE₁ q cutoff) ≤
      2 * Real.exp (-(q : ℝ) * u ^ 2 / 2) := by
  let M := hypothesisBinaryMeasurement E hE hE₁
  let mean := (hypothesisFiniteLaw (M.measure ρ)).expect hypothesisBit
  have hm : mean = hypothesisBorn ρ E := hypothesisBit_mean ρ E hE hE₁
  have hle : frequencyThresholdEffect E hE hE₁ q cutoff ≤
      copyEventEffect M q (fun r => u ≤ |empiricalScore hypothesisBit r - mean|) := by
    apply copyEventEffect_mono
    intro r hr
    change cutoff < empiricalScore hypothesisBit r at hr
    exact (by linarith : u ≤ empiricalScore hypothesisBit r - mean).trans (le_abs_self _)
  exact (hypothesisBorn_mono _ hle).trans
    (copyEventEffect_deviation_tail M ρ hq hypothesisBit hypothesisBit_bounded hu)

/-- If the true mean exceeds the cutoff by the margin, false rejection has a Hoeffding tail. -/
theorem frequencyThresholdEffect_high (ρ : MState I) (E : HermitianMat I ℂ)
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) {q : ℕ} (hq : 0 < q)
    (cutoff u : ℝ) (hu : 0 < u) (h : cutoff + u ≤ hypothesisBorn ρ E) :
    1 - 2 * Real.exp (-(q : ℝ) * u ^ 2 / 2) ≤
      hypothesisBorn (ρ.npow q) (frequencyThresholdEffect E hE hE₁ q cutoff) := by
  let M := hypothesisBinaryMeasurement E hE hE₁
  let mean := (hypothesisFiniteLaw (M.measure ρ)).expect hypothesisBit
  have hm : mean = hypothesisBorn ρ E := hypothesisBit_mean ρ E hE hE₁
  have hle : 1 - frequencyThresholdEffect E hE hE₁ q cutoff ≤
      copyEventEffect M q (fun r => u ≤ |empiricalScore hypothesisBit r - mean|) := by
    unfold frequencyThresholdEffect
    rw [← copyEventEffect_complement]
    apply copyEventEffect_mono
    intro r hr
    change ¬ cutoff < empiricalScore hypothesisBit r at hr
    exact (by linarith [le_of_not_gt hr] :
      u ≤ -(empiricalScore hypothesisBit r - mean)).trans (neg_le_abs _)
  have hb := (hypothesisBorn_mono _ hle).trans
    (copyEventEffect_deviation_tail M ρ hq hypothesisBit hypothesisBit_bounded hu)
  rw [hypothesisBorn_complement] at hb
  linarith

/-- The same counted copy block tests whether a selected subset contains a high-accepting effect. -/
theorem subsetThresholdProbe (s : Finset K) (E : K → HermitianMat I ℂ)
    (hE : ∀ j, 0 ≤ E j) (hE₁ : ∀ j, E j ≤ 1)
    {q : ℕ} (hq : 0 < q) (cutoff u c : ℝ) (hu : 0 < u) (hc : 0 ≤ c) :
    let tail := 2 * Real.exp (-(q : ℝ) * u ^ 2 / 2)
    ∃ M : POVM Bool (Fin q → I), ∀ ρ : MState I,
      ((∀ j ∈ s, hypothesisBorn ρ (E j) + u ≤ cutoff) →
        ((M.measure (ρ.npow q)) true : ℝ) ≤ c * s.card * tail) ∧
      ((∃ j ∈ s, cutoff + u ≤ hypothesisBorn ρ (E j)) →
        (c / (1 + c)) * (1 - tail) ≤ ((M.measure (ρ.npow q)) true : ℝ)) := by
  classical
  dsimp only
  let A j := frequencyThresholdEffect (E j) (hE j) (hE₁ j) q cutoff
  let S := ∑ j ∈ s, A j
  let tail := 2 * Real.exp (-(q : ℝ) * u ^ 2 / 2)
  have hv (j : K) : 0 ≤ A j ∧ A j ≤ 1 := copyEventEffect_valid _ _ _
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => (hv j).1
  have hR := thresholdDecisionEffect_valid (c • S) (smul_nonneg hc hS)
  refine ⟨hypothesisBinaryMeasurement _ hR.1 hR.2, fun ρ => ?_⟩
  simp only [hypothesisBinaryMeasurement_true]
  constructor
  · intro h
    have hb (j) (hj : j ∈ s) : hypothesisBorn (ρ.npow q) (A j) ≤ tail :=
      frequencyThresholdEffect_low ρ (E j) (hE j) (hE₁ j) hq cutoff u hu (h j hj)
    have hsum : hypothesisBorn (ρ.npow q) S ≤ s.card * tail := by
      rw [show S = ∑ j ∈ s, A j from rfl, hypothesisBorn_finset_sum]
      calc
        _ ≤ ∑ _ ∈ s, tail := Finset.sum_le_sum hb
        _ = _ := by simp
    have hup := hypothesisBorn_mono (ρ.npow q) (thresholdDecisionEffect_le_sum _ (smul_nonneg hc hS))
    simp only [hypothesisBorn, HermitianMat.inner_smul_left] at hup
    exact hup.trans (by simpa only [hypothesisBorn, mul_assoc] using mul_le_mul_of_nonneg_left hsum hc)
  · rintro ⟨j, hj, h⟩
    have hb : 1 - tail ≤ hypothesisBorn (ρ.npow q) (A j) :=
      frequencyThresholdEffect_high ρ (E j) (hE j) (hE₁ j) hq cutoff u hu h
    have hAs : A j ≤ S := Finset.single_le_sum (fun k _ => (hv k).1) hj
    have hlocal := scaled_le_thresholdDecisionEffect (A j) (hv j).1 (hv j).2 hc
    have hm := thresholdDecisionEffect_mono (smul_nonneg hc (hv j).1) (smul_le_smul_of_nonneg_left hAs hc)
    have hlower := hypothesisBorn_mono (ρ.npow q) (hlocal.trans hm)
    simp only [hypothesisBorn, HermitianMat.inner_smul_left] at hlower
    exact (mul_le_mul_of_nonneg_left hb (div_nonneg hc (by linarith))).trans hlower

end
end
end QuantumMachineLearning.Papers.ImprovedQuantumData20
