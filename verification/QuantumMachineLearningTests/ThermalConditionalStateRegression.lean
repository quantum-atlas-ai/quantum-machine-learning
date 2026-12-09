import QuantumMachineLearning.ThermalSamplingAdvantage.PathGrouping
import QuantumMachineLearning.ThermalSamplingAdvantage.CQMatrix
import QuantumMachineLearning.ThermalSamplingAdvantage.ConditionalState
import Qatlib.Concepts.GibbsMetropolis.RationalBath.ApproximateRationalGibbs
import Mathlib.Tactic.FinCases
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Tests.ThermalConditionalState

open Qatlib Matrix
open QuantumAlgorithmOpenQuestion.ThermalSamplingAdvantage
open scoped BigOperators ComplexOrder

-- Independent literal expected types, including the concrete endpoint type,
-- actual block matrices, legal states and the direction of the probability law.
example {L N d : ℕ} (ideal native : SourceCQ L N d) :
    (∑ r : Fin L → Fin (2 * N + 1), native.law.prob r *
      ((native.state r).val - (ideal.state r).val).traceNorm) ≤
      4 * ((1 / 2 : ℝ) * ∑ r : Fin L → Fin (2 * N + 1),
        ((native.law.prob r : ℂ) • (native.state r).val -
          (ideal.law.prob r : ℂ) • (ideal.state r).val).traceNorm) :=
  conditional_traceNorm_sum_le ideal native

example {L N d : ℕ} (ideal native : SourceCQ L N d)
    (target : (Fin L → Fin (2 * N + 1)) → DensityOperator d) (epsilon delta : ℝ)
    (heps : 0 < epsilon) (heps_one : epsilon ≤ 1) (hdelta : 0 < delta)
    (hideal : eventMass ideal.law (fun r => epsilon / 2 <
      ((ideal.state r).val - (target r).val).traceNorm) ≤ delta / 4)
    (hcq : (1 / 2 : ℝ) * ∑ r : Fin L → Fin (2 * N + 1),
      ((native.law.prob r : ℂ) • (native.state r).val -
        (ideal.law.prob r : ℂ) • (ideal.state r).val).traceNorm ≤ delta * epsilon / 64) :
    eventMass native.law (fun r => epsilon <
      ((native.state r).val - (target r).val).traceNorm) < delta :=
  exact_label_budget_transfer ideal native target epsilon delta heps heps_one hdelta hideal hcq

private def diagonalDensity (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : DensityOperator 2 :=
  ⟨Matrix.diagonal (fun i : Fin 2 => if i = 0 then ((1 - t : ℝ) : ℂ) else (t : ℂ)), by
    constructor
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      split_ifs
      · exact_mod_cast sub_nonneg.mpr ht1
      · exact_mod_cast ht0
    · simp [Matrix.trace_diagonal, Fin.sum_univ_two]⟩

private def source (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : SourceCQ 1 1 2 := by
  classical
  exact {
    law := {
      prob := fun r => if r = (fun _ => 0) then 1 else 0
      nonneg := fun r => by split_ifs <;> norm_num
      sum_one := by simp }
    state := fun _ => diagonalDensity t ht0 ht1 }

-- This is a nonzero perturbation of the maximally mixed qubit state, the
-- Gibbs state of a scalar Hamiltonian. Only the one original endpoint is
-- public; all other legal labels are ideal/native null records.
private def ideal : SourceCQ 1 1 2 := source (1 / 2) (by norm_num) (by norm_num)
private def native : SourceCQ 1 1 2 := source (1 / 2 + 1 / 1024) (by norm_num) (by norm_num)

private theorem concrete_cq_error : cqError ideal native = 1 / 1024 := by
  classical
  have hm : ((diagonalDensity (1 / 2 + 1 / 1024) (by norm_num) (by norm_num)).val -
      (diagonalDensity (1 / 2) (by norm_num) (by norm_num)).val) =
      Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then -(1 / 1024) else 1 / 1024 : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonalDensity, Matrix.diagonal_apply]
  have hn : ((diagonalDensity (1 / 2 + 1 / 1024) (by norm_num) (by norm_num)).val -
      (diagonalDensity (1 / 2) (by norm_num) (by norm_num)).val).traceNorm = 1 / 512 := by
    rw [hm, real_diagonal_traceNorm]
    norm_num [Fin.sum_univ_two]
  have hpoint (r : EndpointLabel 1 1) : (blockDifference ideal native r).traceNorm =
      if r = (fun _ => 0) then 1 / 512 else 0 := by
    by_cases h : r = (fun _ => 0)
    · simp only [blockDifference, ideal, native, source, h, ite_true,
        Complex.ofReal_one, one_smul]
      exact hn
    · simp [blockDifference, ideal, native, source, h]
  unfold cqError
  simp_rw [hpoint]
  norm_num

example : cqError ideal native = 1 / 1024 := concrete_cq_error

example : badMass native ideal.state (1 / 4) < 1 / 2 := by
  apply exact_label_budget_transfer ideal native ideal.state (1 / 4) (1 / 2)
  · norm_num
  · norm_num
  · norm_num
  · norm_num [badMass, eventMass]
  · rw [concrete_cq_error]
    norm_num

-- Full CQ matrices are physically legal and their actual difference norm
-- agrees with the explicit record-block computation above.
example {L N d : ℕ} (source : SourceCQ L N d) :
    (Matrix.blockDiagonal fun r : Fin L → Fin (2 * N + 1) =>
      (source.law.prob r : ℂ) • (source.state r).val).PosSemidef :=
  cqMatrix_posSemidef source

example {L N d : ℕ} (source : SourceCQ L N d) :
    Matrix.trace (Matrix.blockDiagonal fun r : Fin L → Fin (2 * N + 1) =>
      (source.law.prob r : ℂ) • (source.state r).val) = 1 :=
  cqMatrix_trace source

example : (cqMatrix native - cqMatrix ideal).traceNorm = 1 / 512 := by
  have h := cqError_eq_matrix ideal native
  rw [concrete_cq_error] at h
  linarith

example {L N d : ℕ} (ideal native : SourceCQ L N d)
    (target : (Fin L → Fin (2 * N + 1)) → DensityOperator d) (epsilon delta : ℝ)
    (heps : 0 < epsilon) (heps_one : epsilon ≤ 1) (hdelta : 0 < delta)
    (hideal : eventMass ideal.law (fun r => epsilon / 2 <
      ((ideal.state r).val - (target r).val).traceNorm) ≤ delta / 4)
    (hmatrix : (1 / 2 : ℝ) *
      ((Matrix.blockDiagonal fun r : Fin L → Fin (2 * N + 1) =>
        (native.law.prob r : ℂ) • (native.state r).val) -
       (Matrix.blockDiagonal fun r : Fin L → Fin (2 * N + 1) =>
        (ideal.law.prob r : ℂ) • (ideal.state r).val)).traceNorm ≤ delta * epsilon / 64) :
    eventMass native.law (fun r => epsilon <
      ((native.state r).val - (target r).val).traceNorm) < delta :=
  full_matrix_budget_transfer ideal native target epsilon delta heps heps_one hdelta hideal hmatrix

example : badMass native ideal.state (1 / 4) < 1 / 2 := by
  apply full_matrix_budget_transfer ideal native ideal.state (1 / 4) (1 / 2)
  · norm_num
  · norm_num
  · norm_num
  · norm_num [badMass, eventMass]
  · rw [← cqError_eq_matrix, concrete_cq_error]
    norm_num

-- Two actual ordered index/sign histories have the same complete S.
private def pathOfBit (b : Bool) : SuccessfulPath 2 2 :=
  if b then (fun k => if k = 0 then (0, true) else (1, true))
    else (fun k => if k = 0 then (1, true) else (0, true))

private def retained : EndpointLabel 2 2 := fun _ => 3

private theorem report_two_paths (b : Bool) : successfulEndpoint (pathOfBit b) = retained := by
  cases b <;> decide

private def twoPathLaw : FinDist Bool := {
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num }

private def pathStates (b : Bool) : DensityOperator 2 :=
  if b then diagonalDensity (1 / 2 - 1 / 1024) (by norm_num) (by norm_num)
    else diagonalDensity (1 / 2 + 1 / 1024) (by norm_num) (by norm_num)

private def report (b : Bool) : EndpointLabel 2 2 := successfulEndpoint (pathOfBit b)
private def reference (_ : EndpointLabel 2 2) : DensityOperator 2 :=
  diagonalDensity (1 / 2) (by norm_num) (by norm_num)

private def grouped : SourceCQ 2 2 2 := groupedSource twoPathLaw pathStates report reference

private theorem concrete_fiber_mass (r : EndpointLabel 2 2) :
    fiberMass twoPathLaw report r = if r = retained then 1 else 0 := by
  classical
  unfold fiberMass fiberWeight report
  simp_rw [report_two_paths]
  by_cases h : r = retained
  · simp [h, twoPathLaw]
  · simp [h, Ne.symm h]

private theorem concrete_fiber_block :
    fiberBlock twoPathLaw pathStates report retained = (reference retained).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fiberBlock, fiberWeight, report, report_two_paths, twoPathLaw,
      pathStates, reference, diagonalDensity, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]

example : grouped.law.prob retained = 1 := by
  exact (concrete_fiber_mass retained).trans (ite_eq_left rfl)

example : ((grouped.state retained).val) = (reference retained).val := by
  have h := groupedSource_block twoPathLaw pathStates report reference retained
  change ((fiberMass twoPathLaw report retained : ℝ) : ℂ) •
    (grouped.state retained).val = fiberBlock twoPathLaw pathStates report retained at h
  rw [concrete_fiber_mass, ite_eq_left rfl, Complex.ofReal_one, one_smul, concrete_fiber_block] at h
  exact h

-- This type consumes the derived path grouping and actual full CQ matrices;
-- the path-to-S map is the physical count map, not an uninterpreted label.
example {L N d : ℕ} (p : FinDist (Fin N → Fin L × Bool))
    (states : (Fin N → Fin L × Bool) → DensityOperator d)
    (target : (Fin L → Fin (2 * N + 1)) → DensityOperator d)
    (native : SourceCQ L N d) (epsilon delta : ℝ)
    (heps : 0 < epsilon) (heps_one : epsilon ≤ 1) (hdelta : 0 < delta)
    (hpath : pathBadMass p states successfulEndpoint target (epsilon / 4) ≤ delta * epsilon / 32)
    (hmatrix : (1 / 2 : ℝ) *
      (cqMatrix native - cqMatrix (groupedSource p states successfulEndpoint target)).traceNorm ≤
        delta * epsilon / 64) :
    eventMass native.law (fun r => epsilon <
      ((native.state r).val - (target r).val).traceNorm) < delta :=
  successful_path_native_budget p states target native epsilon delta heps heps_one hdelta hpath hmatrix

example : grouped.law.prob (fun _ => 0) = 0 := by
  have hn : (fun _ : Fin 2 => (0 : Fin 5)) ≠ retained := by decide
  exact (concrete_fiber_mass (fun _ => 0)).trans (ite_eq_right hn)

example : (grouped.state (fun _ => 0)).val = (reference (fun _ => 0)).val := by
  have hn : (fun _ : Fin 2 => (0 : Fin 5)) ≠ retained := by decide
  have hz : fiberMass twoPathLaw report (fun _ => 0) = 0 :=
    (concrete_fiber_mass (fun _ => 0)).trans (ite_eq_right hn)
  simp only [grouped, groupedSource, groupedState, hz, dite_true]

private theorem diagonalDensity_distance (t u : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((diagonalDensity t ht0 ht1).val - (diagonalDensity u hu0 hu1).val).traceNorm =
      2 * |t - u| := by
  have hm : ((diagonalDensity t ht0 ht1).val - (diagonalDensity u hu0 hu1).val) =
      Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then u - t else t - u : ℝ) : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalDensity]
  rw [hm, real_diagonal_traceNorm]
  simp [Fin.sum_univ_two, abs_sub_comm u t]
  ring

private theorem concrete_path_error (b : Bool) :
    ((pathStates b).val - (reference (report b)).val).traceNorm = 1 / 512 := by
  cases b <;> simp only [pathStates, Bool.false_eq_true, ite_false, ite_true, reference] <;>
    rw [diagonalDensity_distance] <;> norm_num

example : pathBadMass twoPathLaw pathStates report reference ((1 / 4) / 4) = 0 := by
  classical
  simp only [pathBadMass, eventMass]
  simp_rw [concrete_path_error]
  norm_num

-- The grouped native budget is now used on the constructed two-history
-- mixture. The path error and full CQ error are proved in this consumer.
example : badMass grouped reference (1 / 4) < 1 / 2 := by
  apply grouped_path_native_budget twoPathLaw pathStates report reference grouped
    (1 / 4) (1 / 2)
  · norm_num
  · norm_num
  · norm_num
  · simp only [pathBadMass, eventMass]
    simp_rw [concrete_path_error]
    norm_num
  · change (1 / 2 : ℝ) * (cqMatrix grouped - cqMatrix grouped).traceNorm ≤ _
    norm_num

end Tests.ThermalConditionalState
