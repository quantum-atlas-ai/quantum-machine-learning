module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalSamples
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Frequency estimates for hierarchical data

A finite stretch of the stream consists of independent copies of the
complete refresh block. We use the common marginal, nonnegative pair
covariances, and the actual constant row sum to prove Lemma C.4 of
arXiv:2604.07639v2, also for any selection of distinct sample positions.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open Qatlib.Papers.QRegression21.MainResults (independentSampleLaw_expect_coord_mul)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace HierarchicalSamples

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Sample the independent refresh blocks and read the selected positions. Each position
consists of a refresh index and its chronological index within the block. -/
def windowLaw {scales : List ℕ} (H : HierarchicalSamples A Z scales) {cycles M : ℕ}
    (select : Fin M → Fin cycles × Fin scales.prod) : FinDist (Fin M → Z) :=
  observe (independentSampleLaw (fun _ : Fin cycles => H.blockLaw)) fun blocks i =>
    blocks (select i).1 (select i).2

/-- Each observation in the selected window has the original marginal. -/
theorem window_expect_coord {scales : List ℕ} (H : HierarchicalSamples A Z scales) {cycles M : ℕ}
    (select : Fin M → Fin cycles × Fin scales.prod) (i : Fin M) (f : Z → ℝ) :
    (H.windowLaw select).expect (fun w => f (w i)) = H.marginal.expect f := by
  rw [windowLaw, observe_expect]
  exact (independentSampleLaw_expect_coord _ (select i).1 (fun block : Fin scales.prod → Z => f (block (select i).2))).trans
    (H.block_expect_coord (select i).2 f)

/-- The covariance kernel of the actual stream is the within-block covariance
when two observations share a refresh block, and vanishes across distinct blocks. -/
theorem window_covariance {scales : List ℕ} (H : HierarchicalSamples A Z scales) {cycles M : ℕ}
    (select : Fin M → Fin cycles × Fin scales.prod) (f : Z → ℝ) (i j : Fin M) :
    (H.windowLaw select).expect (fun w => f (w i) * f (w j)) - (H.marginal.expect f) ^ 2 =
      if (select i).1 = (select j).1 then H.blockCovariance f (select i).2 (select j).2 else 0 := by
  rw [windowLaw, observe_expect]
  by_cases h : (select i).1 = (select j).1
  · rw [ite_eq_left h]
    change (independentSampleLaw (fun _ : Fin cycles => H.blockLaw)).expect
      (fun blocks => f (blocks (select i).1 (select i).2) * f (blocks (select j).1 (select j).2)) -
        (H.marginal.expect f) ^ 2 = _
    rw [← h]
    rw [independentSampleLaw_expect_coord _ (select i).1 (fun w : Fin scales.prod → Z => f (w (select i).2) * f (w (select j).2))]
    rfl
  · rw [ite_eq_right h]
    change (independentSampleLaw (fun _ : Fin cycles => H.blockLaw)).expect
      (fun blocks => f (blocks (select i).1 (select i).2) * f (blocks (select j).1 (select j).2)) -
        (H.marginal.expect f) ^ 2 = _
    rw [independentSampleLaw_expect_coord_mul _ h (fun w : Fin scales.prod → Z => f (w (select i).2)) (fun w => f (w (select j).2)),
      block_expect_coord, block_expect_coord, pow_two, sub_self]


/-- Consecutive samples at a zero-based start in the chronological enumeration
of complete refresh blocks. -/
def consecutivePositions {cycles count length : ℕ} (start : ℕ) (hfit : start + length ≤ cycles * count) :
    Fin length ↪ Fin cycles × Fin count where
  toFun i := finProdFinEquiv.symm ⟨start + i, by omega⟩
  inj' := by
    intro i j h
    have he := finProdFinEquiv.symm.injective h
    apply Fin.ext
    have hv := congrArg Fin.val he
    exact Nat.add_left_cancel hv

/-- The normalized conditional excess count from Eq. (32). The caller supplies a
reference position in the block, which may be its first sample. -/
def repetitionAt {scales : List ℕ} (H : HierarchicalSamples A Z scales) (i : Fin scales.prod)
    (z : Z) : ℝ :=
  (∑ j, H.blockLaw.expect (fun w => (if w i = z then (1 : ℝ) else 0) *
          (if w j = z then (1 : ℝ) else 0))) / H.marginal.prob z -
    (scales.prod : ℝ) * H.marginal.prob z

/-- The repetition number is the maximum of the conditional excess count over sample values. -/
def repetitionNumber {scales : List ℕ} [Nonempty Z] (H : HierarchicalSamples A Z scales)
    (i : Fin scales.prod) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (H.repetitionAt i)

/-- A single-value indicator has mean equal to its mass. -/
theorem expect_address_indicator (p : FinDist Z) (z : Z) :
    p.expect (fun v => if v = z then 1 else 0) = p.prob z := by
  simp [FinDist.expect, mul_ite]

/-- Multiplying the repetition number at a sample value by its marginal mass
gives the within-block covariance row sum. Zero-mass values have zero row sum. -/
theorem block_covariance_row_repetition {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (i : Fin scales.prod) (z : Z) :
    (∑ j, H.blockCovariance (fun v => if v = z then 1 else 0) i j) =
      H.marginal.prob z * H.repetitionAt i z := by
  let f (v : Z) : ℝ := if v = z then 1 else 0
  have hf : H.marginal.expect f = H.marginal.prob z := expect_address_indicator H.marginal z
  change (∑ j, H.blockCovariance f i j) =
    H.marginal.prob z * ((∑ j, H.blockLaw.expect (fun w => f (w i) * f (w j))) /
      H.marginal.prob z - (scales.prod : ℝ) * H.marginal.prob z)
  by_cases hp : H.marginal.prob z = 0
  · have hz (j : Fin scales.prod) : H.blockCovariance f i j = 0 := by
      apply le_antisymm _ (H.block_covariance_nonneg f i j)
      rw [blockCovariance, hf, hp, zero_pow two_ne_zero, sub_zero]
      calc
        _ ≤ H.blockLaw.expect (fun w => f (w i)) := by
          unfold FinDist.expect
          apply Finset.sum_le_sum
          intro w _
          apply mul_le_mul_of_nonneg_left _ (H.blockLaw.nonneg w)
          dsimp only [f]
          split_ifs <;> norm_num
        _ = 0 := by rw [block_expect_coord, hf, hp]
    simp only [hz, Finset.sum_const_zero, hp, zero_mul]
  · simp only [blockCovariance, hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, mul_div_cancel₀ _ hp]
    ring

/-- The repetition count is nonnegative, including at zero-mass values. -/
theorem repetition_at_nonneg {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (i : Fin scales.prod) (z : Z) : 0 ≤ H.repetitionAt i z := by
  by_cases hp : H.marginal.prob z = 0
  · simp [repetitionAt, hp]
  · have hprod : 0 ≤ H.marginal.prob z * H.repetitionAt i z := by
      rw [← H.block_covariance_row_repetition i z]
      exact Finset.sum_nonneg fun j _ => H.block_covariance_nonneg _ i j
    exact nonneg_of_mul_nonneg_right hprod (lt_of_le_of_ne (H.marginal.nonneg z) (Ne.symm hp))

/-- The maximum repetition count is nonnegative. -/
theorem repetition_number_nonneg {scales : List ℕ} [Nonempty Z] (H : HierarchicalSamples A Z scales)
    (i : Fin scales.prod) : 0 ≤ H.repetitionNumber i := by
  let z : Z := Classical.choice inferInstance
  exact (H.repetition_at_nonneg i z).trans (Finset.le_sup' _ (Finset.mem_univ z))

/-- State C.4's expectation identity for an arbitrary finite selection with length at least one. -/
theorem window_frequency_expect {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (hM : 0 < M) (select : Fin M → Fin cycles × Fin scales.prod) (z : Z) :
    (H.windowLaw select).expect (FinDist.avg (fun v => if v = z then 1 else 0)) = H.marginal.prob z := by
  let f (v : Z) : ℝ := if v = z then 1 else 0
  let p := H.windowLaw select
  have hm (i : Fin M) : p.expect (fun w => f (w i)) = H.marginal.prob z := by
    rw [window_expect_coord, expect_address_indicator]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  change p.expect (FinDist.avg f) = _
  calc
    _ = (∑ i : Fin M, p.expect (fun w => f (w i))) / (M : ℝ) := by
      simp only [FinDist.avg, FinDist.expect, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [show (∑ i : Fin M, p.expect (fun w => f (w i))) = (M : ℝ) * H.marginal.prob z by simp [hm]]
      exact mul_div_cancel_left₀ _ hM'

/-- The variance of an empirical frequency is the sum of the selected pair covariances,
normalized by the squared window length. -/
private theorem window_frequency_variance_eq {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (hM : 0 < M) (select : Fin M → Fin cycles × Fin scales.prod) (z : Z) :
    (H.windowLaw select).variance (FinDist.avg (fun v => if v = z then 1 else 0)) =
      (∑ i : Fin M, ∑ j : Fin M, if (select i).1 = (select j).1 then
        H.blockCovariance (fun v => if v = z then 1 else 0) (select i).2 (select j).2 else 0) /
        (M : ℝ) ^ 2 := by
  let f (v : Z) : ℝ := if v = z then 1 else 0
  let p := H.windowLaw select
  let μ := H.marginal.prob z
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hm (i : Fin M) : p.expect (fun w => f (w i)) = μ := by
    rw [window_expect_coord, expect_address_indicator]
  have hcenter (i j : Fin M) :
      p.expect (fun w => (f (w i) - μ) * (f (w j) - μ)) =
      p.expect (fun w => f (w i) * f (w j)) - μ ^ 2 := by
    have he (w : Fin M → Z) :
        (f (w i) - μ) * (f (w j) - μ) = f (w i) * f (w j) - f (w i) * μ - f (w j) * μ + μ ^ 2 := by
      ring
    simp only [he, FinDist.expect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← mul_assoc, ← Finset.sum_mul, p.sum_one, one_mul]
    change _ - p.expect (fun w => f (w i)) * μ - p.expect (fun w => f (w j)) * μ + μ ^ 2 = _
    rw [hm, hm]
    ring
  have havg (w : Fin M → Z) :
      (FinDist.avg f w - μ) ^ 2 =
        (∑ i : Fin M, ∑ j : Fin M, (f (w i) - μ) * (f (w j) - μ)) / (M : ℝ) ^ 2 := by
    have h : (FinDist.avg f w - μ) = (∑ i : Fin M, (f (w i) - μ)) / (M : ℝ) := by
      simp only [FinDist.avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hM']
    rw [h, div_pow, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hmean : p.expect (FinDist.avg f) = μ := H.window_frequency_expect hM select z
  change p.variance (FinDist.avg f) = _
  rw [FinDist.variance, hmean]
  calc
    _ = (∑ i : Fin M, ∑ j : Fin M, p.expect (fun w => (f (w i) - μ) * (f (w j) - μ))) /
        (M : ℝ) ^ 2 := by
      simp only [havg, FinDist.expect, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm]
      apply congrArg (fun u : ℝ => u / (M : ℝ) ^ 2)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      have hc (i j : Fin M) :
          p.expect (fun w => f (w i) * f (w j)) - μ ^ 2 =
          if (select i).1 = (select j).1 then H.blockCovariance f (select i).2 (select j).2 else 0 := by
        have hμ : H.marginal.expect f = μ := expect_address_indicator H.marginal z
        simpa only [hμ] using H.window_covariance select f i j
      simp_rw [hcenter, hc]
      rfl

/-- The sum of the selected same-value covariances in one row is bounded by the
sample's marginal mass times the repetition number. -/
theorem window_covariance_row_le {scales : List ℕ} [Nonempty Z] (H : HierarchicalSamples A Z scales)
    (i₀ : Fin scales.prod) {cycles M : ℕ} (select : Fin M ↪ Fin cycles × Fin scales.prod)
    (z : Z) (i : Fin M) :
    (∑ j : Fin M, if (select i).1 = (select j).1 then
      H.blockCovariance (fun v => if v = z then 1 else 0) (select i).2 (select j).2 else 0) ≤
      H.marginal.prob z * H.repetitionNumber i₀ := by
  let f (v : Z) : ℝ := if v = z then 1 else 0
  let cov (i j : Fin cycles × Fin scales.prod) : ℝ :=
    if i.1 = j.1 then H.blockCovariance f i.2 j.2 else 0
  have hcov (i j : Fin cycles × Fin scales.prod) : 0 ≤ cov i j := by
    dsimp only [cov]
    split_ifs
    · exact H.block_covariance_nonneg f i.2 j.2
    · exact le_rfl
  calc
    _ = ∑ j ∈ Finset.univ.map select, cov (select i) j := by rw [Finset.sum_map]
    _ ≤ ∑ j, cov (select i) j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun j _ _ => hcov (select i) j
    _ = ∑ j, H.blockCovariance f (select i).2 j := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [cov]
    _ = H.marginal.prob z * H.repetitionAt i₀ z := by
      rw [H.block_covariance_row_constant f (select i).2 i₀]
      exact H.block_covariance_row_repetition i₀ z
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ z))
      (H.marginal.nonneg z)

/-- Lemma C.4 for the actual recursive hierarchical sampler. Any distinct selection
has frequency variance at most its marginal mass times the repetition number over its length. -/
theorem window_frequency_variance_le {scales : List ℕ} [Nonempty Z] (H : HierarchicalSamples A Z scales)
    (i₀ : Fin scales.prod) {cycles M : ℕ} (hM : 0 < M)
    (select : Fin M ↪ Fin cycles × Fin scales.prod) (z : Z) :
    (H.windowLaw select).variance (FinDist.avg (fun v => if v = z then 1 else 0)) ≤
      H.marginal.prob z * H.repetitionNumber i₀ / (M : ℝ) := by
  rw [H.window_frequency_variance_eq hM]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc
    _ ≤ (∑ _i : Fin M, H.marginal.prob z * H.repetitionNumber i₀) / (M : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => H.window_covariance_row_le i₀ select z i) (sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM']

/-- C.4 for a chronological interval starting anywhere in the stream, using the
first sample of a refresh block to define the repetition number. -/
theorem consecutive_frequency_variance_le {scales : List ℕ} [Nonempty Z]
    (H : HierarchicalSamples A Z scales) (hτ : 0 < scales.prod)
    {cycles M : ℕ} (hM : 0 < M) (start : ℕ) (hfit : start + M ≤ cycles * scales.prod) (z : Z) :
    (H.windowLaw (consecutivePositions start hfit)).variance
        (FinDist.avg (fun v => if v = z then 1 else 0)) ≤
      H.marginal.prob z * H.repetitionNumber ⟨0, hτ⟩ / (M : ℝ) :=
  H.window_frequency_variance_le ⟨0, hτ⟩ hM (consecutivePositions start hfit) z


end HierarchicalSamples

end

end
end QuantumMachineLearning.Papers.MassiveData26
