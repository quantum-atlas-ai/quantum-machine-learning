module

public import QuantumMachineLearning.Papers.ImprovedQuantumData20.CopyEventTests
public import QuantumMachineLearning.Papers.ImprovedQuantumData20.ThresholdDecision
import Mathlib.Tactic.Linarith

/-!
# A copy-block compatibility test for a candidate

A pairwise test rejects a candidate when its predicted acceptance
probability disagrees with the measured empirical mean. The resolvent
of the sum of rejection effects combines all comparisons on a single
tensor register. This is an offline implementation of the score test
used in Sections 5.1 and 5.2 of arXiv:2011.10908v1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.ImprovedQuantumData20

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore)
open scoped RealInnerProductSpace

noncomputable section
@[expose] public section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

/-- Express a binary outcome as its real-valued indicator. -/
def hypothesisBit (b : Bool) : ℝ := if b then 1 else 0

/-- A binary indicator is bounded in the interval used by the empirical tail theorem. -/
theorem hypothesisBit_bounded (b : Bool) : hypothesisBit b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> norm_num [hypothesisBit]

/-- The complement of an effect has the complementary Born weight. -/
theorem hypothesisBorn_complement (ρ : MState I) (E : HermitianMat I ℂ) :
    hypothesisBorn ρ (1 - E) = 1 - hypothesisBorn ρ E := by
  simp only [hypothesisBorn, HermitianMat.inner_sub_right, HermitianMat.one_inner, ρ.tr]

/-- The mean of the binary indicator is exactly the designated Born weight. -/
theorem hypothesisBit_mean (ρ : MState I) (E : HermitianMat I ℂ) (hE : 0 ≤ E) (hE₁ : E ≤ 1) :
    (hypothesisFiniteLaw ((hypothesisBinaryMeasurement E hE hE₁).measure ρ)).expect hypothesisBit =
      hypothesisBorn ρ E := by
  unfold FinDist.expect
  rw [Fintype.sum_bool]
  simp [hypothesisFiniteLaw, hypothesisBit]

/-- The actual binary POVM used for a pairwise comparison. -/
def pairHypothesisMeasurement (ρ σ : MState I) : POVM Bool I :=
  hypothesisBinaryMeasurement _ (hypothesisHelstrom_effect ρ σ).1 (hypothesisHelstrom_effect ρ σ).2

/-- A test rejects the second candidate if its predicted mean is more than
the tolerance from the empirical mean. -/
def pairHypothesisRejection (ρ σ : MState I) (n : ℕ) (tolerance : ℝ) :
    HermitianMat (Fin n → I) ℂ :=
  copyEventEffect (pairHypothesisMeasurement ρ σ) n
    (fun r => tolerance < |empiricalScore hypothesisBit r -
      hypothesisBorn σ (hypothesisHelstrom ρ σ)|)

/-- The pairwise rejection event is a valid binary effect on the shared register. -/
theorem pairHypothesisRejection_valid (ρ σ : MState I) (n : ℕ) (tolerance : ℝ) :
    0 ≤ pairHypothesisRejection ρ σ n tolerance ∧ pairHypothesisRejection ρ σ n tolerance ≤ 1 :=
  copyEventEffect_valid _ _ _

/-- Close pairwise predictions have a small chance of rejection. -/
theorem pairHypothesisRejection_low (ρ τ σ : MState I) {n : ℕ} (hn : 0 < n)
    {tolerance u : ℝ} (hu : 0 < u)
    (h : |hypothesisBorn ρ (hypothesisHelstrom τ σ) -
        hypothesisBorn σ (hypothesisHelstrom τ σ)| + u ≤ tolerance) :
    hypothesisBorn (ρ.npow n) (pairHypothesisRejection τ σ n tolerance) ≤
      2 * Real.exp (-(n : ℝ) * u ^ 2 / 2) := by
  let E := hypothesisHelstrom τ σ
  let M := pairHypothesisMeasurement τ σ
  let mean := (hypothesisFiniteLaw (M.measure ρ)).expect hypothesisBit
  have hmean : mean = hypothesisBorn ρ E := hypothesisBit_mean ρ E
    (hypothesisHelstrom_effect τ σ).1 (hypothesisHelstrom_effect τ σ).2
  have hmono : pairHypothesisRejection τ σ n tolerance ≤
      copyEventEffect M n (fun r => u ≤ |empiricalScore hypothesisBit r - mean|) := by
    apply copyEventEffect_mono
    intro r hr
    change tolerance < |empiricalScore hypothesisBit r - hypothesisBorn σ E| at hr
    have htri := abs_sub_le (empiricalScore hypothesisBit r) mean (hypothesisBorn σ E)
    rw [← hmean] at h
    linarith
  exact (hypothesisBorn_mono _ hmono).trans
    (copyEventEffect_deviation_tail M ρ hn hypothesisBit hypothesisBit_bounded hu)

/-- A discrepancy exceeding the tolerance by the margin is rejected with high probability. -/
theorem pairHypothesisRejection_high (ρ τ σ : MState I) {n : ℕ} (hn : 0 < n)
    {tolerance u : ℝ} (hu : 0 < u)
    (h : tolerance + u ≤ |hypothesisBorn ρ (hypothesisHelstrom τ σ) -
        hypothesisBorn σ (hypothesisHelstrom τ σ)|) :
    1 - 2 * Real.exp (-(n : ℝ) * u ^ 2 / 2) ≤
      hypothesisBorn (ρ.npow n) (pairHypothesisRejection τ σ n tolerance) := by
  let E := hypothesisHelstrom τ σ
  let M := pairHypothesisMeasurement τ σ
  let mean := (hypothesisFiniteLaw (M.measure ρ)).expect hypothesisBit
  have hmean : mean = hypothesisBorn ρ E := hypothesisBit_mean ρ E
    (hypothesisHelstrom_effect τ σ).1 (hypothesisHelstrom_effect τ σ).2
  have hmono : 1 - pairHypothesisRejection τ σ n tolerance ≤
      copyEventEffect M n (fun r => u ≤ |empiricalScore hypothesisBit r - mean|) := by
    unfold pairHypothesisRejection
    rw [← copyEventEffect_complement]
    apply copyEventEffect_mono
    intro r hr
    change ¬ tolerance < |empiricalScore hypothesisBit r - hypothesisBorn σ E| at hr
    have htri := abs_sub_le mean (empiricalScore hypothesisBit r) (hypothesisBorn σ E)
    rw [abs_sub_comm mean (empiricalScore hypothesisBit r)] at htri
    rw [← hmean] at h
    linarith [le_of_not_gt hr]
  have hb := (hypothesisBorn_mono (ρ.npow n) hmono).trans
    (copyEventEffect_deviation_tail M ρ hn hypothesisBit hypothesisBit_bounded hu)
  rw [hypothesisBorn_complement] at hb
  linarith

/-- Accept a candidate using the complement of the decision effect for all its rejections. -/
def hypothesisCompatibility (σ : K → MState I) (k : K) (n : ℕ) (tolerance : ℝ) :
    HermitianMat (Fin n → I) ℂ :=
  1 - thresholdDecisionEffect (∑ j, pairHypothesisRejection (σ j) (σ k) n tolerance)

/-- The compatibility rule is an actual binary measurement effect. -/
theorem hypothesisCompatibility_valid (σ : K → MState I) (k : K) (n : ℕ) (tolerance : ℝ) :
    0 ≤ hypothesisCompatibility σ k n tolerance ∧ hypothesisCompatibility σ k n tolerance ≤ 1 := by
  have hR := thresholdDecisionEffect_valid (∑ j, pairHypothesisRejection (σ j) (σ k) n tolerance)
    (Finset.sum_nonneg fun j _ => (pairHypothesisRejection_valid (σ j) (σ k) n tolerance).1)
  exact ⟨sub_nonneg.mpr hR.2, sub_le_self _ hR.1⟩

/-- A candidate with small score passes its actual block test with high probability. -/
theorem hypothesisCompatibility_high (ρ : MState I) (σ : K → MState I) (k : K)
    {n : ℕ} (hn : 0 < n) {tolerance u : ℝ} (hu : 0 < u)
    (h : hypothesisScore ρ σ k + u ≤ tolerance) :
    1 - Fintype.card K * (2 * Real.exp (-(n : ℝ) * u ^ 2 / 2)) ≤
      hypothesisBorn (ρ.npow n) (hypothesisCompatibility σ k n tolerance) := by
  let E (j : K) := pairHypothesisRejection (σ j) (σ k) n tolerance
  have hpos : 0 ≤ ∑ j, E j :=
    Finset.sum_nonneg fun j _ => (pairHypothesisRejection_valid (σ j) (σ k) n tolerance).1
  have hreject : hypothesisBorn (ρ.npow n) (thresholdDecisionEffect (∑ j, E j)) ≤
      Fintype.card K * (2 * Real.exp (-(n : ℝ) * u ^ 2 / 2)) := by
    refine (hypothesisBorn_mono _ (thresholdDecisionEffect_le_sum _ hpos)).trans ?_
    rw [hypothesisBorn_finset_sum]
    calc
      _ ≤ ∑ _ : K, 2 * Real.exp (-(n : ℝ) * u ^ 2 / 2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hscore : |hypothesisBorn ρ (hypothesisHelstrom (σ j) (σ k)) -
            hypothesisBorn (σ k) (hypothesisHelstrom (σ j) (σ k))| ≤ hypothesisScore ρ σ k :=
          Finset.le_sup' (fun l => |hypothesisBorn ρ (hypothesisHelstrom (σ l) (σ k)) -
            hypothesisBorn (σ k) (hypothesisHelstrom (σ l) (σ k))|) hj
        exact pairHypothesisRejection_low ρ (σ j) (σ k) hn hu
          ((add_le_add_left hscore u).trans h)
      _ = _ := by simp
  unfold hypothesisCompatibility
  rw [hypothesisBorn_complement]
  exact sub_le_sub_left hreject 1

/-- A candidate with large score has compatibility weight at most one half plus the tail allowance. -/
theorem hypothesisCompatibility_low (ρ : MState I) (σ : K → MState I) (k : K)
    {n : ℕ} (hn : 0 < n) {tolerance u : ℝ} (hu : 0 < u)
    (h : tolerance + u ≤ hypothesisScore ρ σ k) :
    hypothesisBorn (ρ.npow n) (hypothesisCompatibility σ k n tolerance) ≤
      1 / 2 + Real.exp (-(n : ℝ) * u ^ 2 / 2) := by
  classical
  let f (j : K) := |hypothesisBorn ρ (hypothesisHelstrom (σ j) (σ k)) -
    hypothesisBorn (σ k) (hypothesisHelstrom (σ j) (σ k))|
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' ⟨k, Finset.mem_univ k⟩ f
  change hypothesisScore ρ σ k = f j at hmax
  let E (l : K) := pairHypothesisRejection (σ l) (σ k) n tolerance
  have hE (l : K) : 0 ≤ E l := (pairHypothesisRejection_valid (σ l) (σ k) n tolerance).1
  have hle : E j ≤ ∑ l, E l := Finset.single_le_sum (fun l _ => hE l) hj
  have hmono := (half_le_thresholdDecisionEffect (E j) (hE j)
    (pairHypothesisRejection_valid (σ j) (σ k) n tolerance).2).trans
    (thresholdDecisionEffect_mono (hE j) hle)
  have hb := hypothesisBorn_mono (ρ.npow n) hmono
  have hbad := pairHypothesisRejection_high ρ (σ j) (σ k) hn hu (h.trans_eq hmax)
  unfold hypothesisCompatibility
  rw [hypothesisBorn_complement]
  simp only [hypothesisBorn, HermitianMat.inner_smul_left] at hb
  change (1 / 2 : ℝ) * hypothesisBorn (ρ.npow n) (E j) ≤
    hypothesisBorn (ρ.npow n) (thresholdDecisionEffect (∑ l, E l)) at hb
  change _ ≤ hypothesisBorn (ρ.npow n) (E j) at hbad
  linarith

end
end
end QuantumMachineLearning.Papers.ImprovedQuantumData20
