import QuantumMachineLearning.ThermalSamplingAdvantage.CQMatrix
import Qatlib.Concepts.SketchArith.TransposeAccess.FinDistTransport
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SketchArith.TransposeAccess.FinDist

/-! # Constructing the retained endpoint density from successful path data

The finite path law/states are inputs. This file constructs their actual
fiber mixture; it does not assume an endpoint accuracy field or prove the
Pauli Born law, native controller or Gaussian limit theorem.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmOpenQuestion.ThermalSamplingAdvantage
open Qatlib Matrix
open scoped BigOperators ComplexOrder

/-- The original successful index and physical signed outcome at each step. -/
abbrev SuccessfulPath (L N : ℕ) := Fin N → Fin L × Bool

/-- Number of the positive/negative physical outcomes at one original index. -/
def pathCount {L N : ℕ} (path : SuccessfulPath L N) (j : Fin L) (sign : Bool) : ℕ :=
  (Finset.univ.filter fun k => (path k).1 = j ∧ (path k).2 = sign).card

private theorem pathCount_le {L N : ℕ} (path : SuccessfulPath L N) (j : Fin L) (s : Bool) :
    pathCount path j s ≤ N := by
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)

/-- All original endpoint coordinates, with the same S+N encoding as (78). -/
def successfulEndpoint {L N : ℕ} (path : SuccessfulPath L N) : EndpointLabel L N :=
  fun j => ⟨N + pathCount path j true - pathCount path j false, by
    have h := pathCount_le path j true
    omega⟩

/-- The finite label encoding really represents the signed original count. -/
theorem successfulEndpoint_value {L N : ℕ} (path : SuccessfulPath L N) (j : Fin L) :
    ((successfulEndpoint path j).val : ℤ) - (N : ℤ) =
      (pathCount path j true : ℤ) - (pathCount path j false : ℤ) := by
  have h := pathCount_le path j false
  simp only [successfulEndpoint]
  omega

/-- The explicit probability weight on a report fiber. -/
def fiberWeight {W : Type} [Fintype W] {L N : ℕ} (p : FinDist W)
    (report : W → EndpointLabel L N) (r : EndpointLabel L N) (w : W) : ℝ := by
  classical exact if report w = r then p.prob w else 0

def fiberMass {W : Type} [Fintype W] {L N : ℕ} (p : FinDist W)
    (report : W → EndpointLabel L N) (r : EndpointLabel L N) : ℝ :=
  ∑ w, fiberWeight p report r w

private theorem fiberWeight_nonneg {W : Type} [Fintype W] {L N : ℕ} (p : FinDist W)
    (report : W → EndpointLabel L N) (r : EndpointLabel L N) (w : W) :
    0 ≤ fiberWeight p report r w := by
  classical
  unfold fiberWeight
  split_ifs
  · exact p.nonneg w
  · rfl

/-- The marginal is a constructed fiber sum, including null report labels. -/
def groupedLaw {W : Type} [Fintype W] [DecidableEq W] {L N : ℕ} (p : FinDist W)
    (report : W → EndpointLabel L N) : FinDist (EndpointLabel L N) where
  prob := fiberMass p report
  nonneg := fun r => Finset.sum_nonneg fun w _ => fiberWeight_nonneg p report r w
  sum_one := by
    classical
    obtain ⟨q, hq⟩ := Qatlib.Concepts.SketchArith.TransposeAccess.FinDist.exists_pushforward p report
    calc
      (∑ r, fiberMass p report r) = ∑ r, q.prob r := by
        apply Finset.sum_congr rfl
        intro r _
        exact (hq r).symm
      _ = 1 := q.sum_one

/-- The actual unnormalized system block, before any conditional division. -/
def fiberBlock {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (r : EndpointLabel L N) : Operator d :=
  ∑ w, (fiberWeight p report r w : ℂ) • (states w).val

private theorem fiberBlock_pos {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N) (r : EndpointLabel L N) :
    (fiberBlock p states report r).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro w _
  exact (states w).property.1.smul (RCLike.ofReal_nonneg.mpr (fiberWeight_nonneg p report r w))

private theorem fiberBlock_trace {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N) (r : EndpointLabel L N) :
    Matrix.trace (fiberBlock p states report r) = (fiberMass p report r : ℂ) := by
  unfold fiberBlock fiberMass
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, fun w => (states w).property.2]
  simp [← Complex.ofReal_sum]

/-- Normalize only nonnull fibers; null fibers use the specified legal state. -/
def groupedState {W : Type} [Fintype W] [DecidableEq W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (reference : EndpointLabel L N → DensityOperator d) (r : EndpointLabel L N) :
    DensityOperator d := by
  classical
  by_cases hz : fiberMass p report r = 0
  · exact reference r
  · refine ⟨(((fiberMass p report r)⁻¹ : ℝ) : ℂ) • fiberBlock p states report r, ?_, ?_⟩
    · exact (fiberBlock_pos p states report r).smul
        (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr ((groupedLaw p report).nonneg r)))
    · rw [Matrix.trace_smul, fiberBlock_trace]
      change (((fiberMass p report r)⁻¹ : ℝ) : ℂ) * (fiberMass p report r : ℂ) = 1
      exact_mod_cast inv_mul_cancel₀ hz

/-- The actual retained endpoint ensemble, not a caller-supplied conditional state. -/
def groupedSource {W : Type} [Fintype W] [DecidableEq W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (reference : EndpointLabel L N → DensityOperator d) : SourceCQ L N d where
  law := groupedLaw p report
  state := groupedState p states report reference

private theorem fiberBlock_zero {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N) (r : EndpointLabel L N)
    (hz : fiberMass p report r = 0) : fiberBlock p states report r = 0 := by
  have hw : ∀ w, fiberWeight p report r w = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w (_ : w ∈ Finset.univ) => fiberWeight_nonneg p report r w)).mp hz
    exact fun w => h w (Finset.mem_univ w)
  simp [fiberBlock, hw]

/-- Correct conditional mixture identity also at zero-mass endpoints. -/
theorem groupedSource_block {W : Type} [Fintype W] [DecidableEq W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (reference : EndpointLabel L N → DensityOperator d) (r : EndpointLabel L N) :
    ((groupedSource p states report reference).law.prob r : ℂ) •
      ((groupedSource p states report reference).state r).val = fiberBlock p states report r := by
  classical
  by_cases hz : fiberMass p report r = 0
  · simp [groupedSource, groupedLaw, groupedState, hz, fiberBlock_zero p states report r hz]
  · simp only [groupedSource, groupedLaw, groupedState, hz, dite_false, smul_smul]
    have hc : (fiberMass p report r : ℂ) * (((fiberMass p report r)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hz
    rw [hc, one_smul]


private theorem traceNorm_finite_sum_le {W : Type} [Fintype W] {d : ℕ} (A : W → Operator d) :
    (∑ w, A w).traceNorm ≤ ∑ w, (A w).traceNorm := by
  classical
  have h (s : Finset W) : (∑ w ∈ s, A w).traceNorm ≤ ∑ w ∈ s, (A w).traceNorm := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert w s hw ih =>
      simp only [Finset.sum_insert hw]
      exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (le_refl _) ih)
  exact h Finset.univ

private theorem density_norm_one {d : ℕ} (rho : DensityOperator d) : rho.val.traceNorm = 1 := by
  have h := congrArg Complex.re rho.property.1.traceNorm_eq_trace
  simpa [rho.property.2] using h

private theorem density_distance_le_two {d : ℕ} (rho sigma : DensityOperator d) :
    (rho.val - sigma.val).traceNorm ≤ 2 := by
  have h := Matrix.traceNorm_add_le rho.val (-sigma.val)
  simp only [← sub_eq_add_neg, Matrix.traceNorm_neg, density_norm_one] at h
  norm_num at h
  exact h

/-- Convexity is derived from the actual normalized fiber mixture, not an
accuracy assumption on that mixture. The statement includes null fibers. -/
theorem grouped_conditional_error_le {W : Type} [Fintype W] [DecidableEq W] {L N d : ℕ}
    (p : FinDist W) (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (r : EndpointLabel L N) :
    fiberMass p report r *
      (((groupedSource p states report target).state r).val - (target r).val).traceNorm ≤
      ∑ w, fiberWeight p report r w * ((states w).val - (target r).val).traceNorm := by
  have hb := groupedSource_block p states report target r
  change (fiberMass p report r : ℂ) •
    ((groupedSource p states report target).state r).val = fiberBlock p states report r at hb
  have he : (fiberMass p report r : ℂ) •
      (((groupedSource p states report target).state r).val - (target r).val) =
      ∑ w, (fiberWeight p report r w : ℂ) • ((states w).val - (target r).val) := by
    rw [smul_sub, hb]
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib]
    unfold fiberBlock
    rw [← Finset.sum_smul, ← Complex.ofReal_sum]
    rfl
  have h := traceNorm_finite_sum_le
    (fun w => (fiberWeight p report r w : ℂ) • ((states w).val - (target r).val))
  rw [← he] at h
  have hs (w : W) :
      ((fiberWeight p report r w : ℂ) • ((states w).val - (target r).val)).traceNorm =
        fiberWeight p report r w * ((states w).val - (target r).val).traceNorm := by
    rw [Matrix.traceNorm_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fiberWeight_nonneg p report r w)]
  simp_rw [hs] at h
  rw [Matrix.traceNorm_smul] at h
  have hm : 0 ≤ fiberMass p report r := (groupedLaw p report).nonneg r
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm] using h

/-- Bad mass in the original path law at its own reported target state. -/
def pathBadMass {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (threshold : ℝ) : ℝ :=
  eventMass p fun w => threshold < ((states w).val - (target (report w)).val).traceNorm

private def fiberBadMass {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (threshold : ℝ) (r : EndpointLabel L N) : ℝ := by
  classical
  exact ∑ w, if threshold < ((states w).val - (target (report w)).val).traceNorm
    then fiberWeight p report r w else 0

private theorem fiberBadMass_nonneg {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (t : ℝ) (r : EndpointLabel L N) :
    0 ≤ fiberBadMass p states report target t r := by
  classical
  apply Finset.sum_nonneg
  intro w _
  split_ifs
  · exact fiberWeight_nonneg p report r w
  · rfl

private theorem fiberBadMass_sum {W : Type} [Fintype W] {L N d : ℕ} (p : FinDist W)
    (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (t : ℝ) :
    (∑ r, fiberBadMass p states report target t r) = pathBadMass p states report target t := by
  classical
  unfold fiberBadMass pathBadMass eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : t < ((states w).val - (target (report w)).val).traceNorm
  · simp [h, fiberWeight]
  · simp [h]


private theorem fiber_linear_bound {W : Type} [Fintype W] [DecidableEq W] {L N d : ℕ}
    (p : FinDist W) (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (epsilon : ℝ) (heps : 0 ≤ epsilon)
    (r : EndpointLabel L N) :
    fiberMass p report r *
      (((groupedSource p states report target).state r).val - (target r).val).traceNorm ≤
      fiberMass p report r * (epsilon / 4) + 2 * fiberBadMass p states report target (epsilon / 4) r := by
  classical
  have hpoint (w : W) : fiberWeight p report r w * ((states w).val - (target r).val).traceNorm ≤
      fiberWeight p report r w * (epsilon / 4) +
      2 * (if epsilon / 4 < ((states w).val - (target (report w)).val).traceNorm
        then fiberWeight p report r w else 0) := by
    by_cases hr : report w = r
    · have hw := fiberWeight_nonneg p report r w
      by_cases hb : epsilon / 4 < ((states w).val - (target (report w)).val).traceNorm
      · simp only [hb, if_true]
        have hd := mul_le_mul_of_nonneg_left (density_distance_le_two (states w) (target r)) hw
        have hp : 0 ≤ fiberWeight p report r w * (epsilon / 4) :=
          mul_nonneg hw (by linarith)
        nlinarith
      · simp only [hb, if_false, mul_zero, add_zero]
        have hd : ((states w).val - (target r).val).traceNorm ≤ epsilon / 4 := by
          simpa only [hr] using not_lt.mp hb
        exact mul_le_mul_of_nonneg_left hd hw
    · simp [fiberWeight, hr]
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hpoint w)
  have he : (∑ w, (fiberWeight p report r w * (epsilon / 4) +
      2 * (if epsilon / 4 < ((states w).val - (target (report w)).val).traceNorm
        then fiberWeight p report r w else 0))) =
      fiberMass p report r * (epsilon / 4) + 2 * fiberBadMass p states report target (epsilon / 4) r := by
    simp only [fiberMass, fiberBadMass, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  exact (grouped_conditional_error_le p states report target r).trans (hsum.trans_eq he)

/-- A path high-probability state bound passes to the ACTUALLY CONSTRUCTED
conditional endpoint density, paying the explicit failure loss 8/epsilon.
No minimum endpoint probability, conditional-mixture assumption or controller
error is hidden in the inputs. -/
theorem grouping_bad_mass_le {W : Type} [Fintype W] [DecidableEq W] {L N d : ℕ}
    (p : FinDist W) (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (epsilon : ℝ) (heps : 0 < epsilon) :
    badMass (groupedSource p states report target) target (epsilon / 2) ≤
      8 * pathBadMass p states report target (epsilon / 4) / epsilon := by
  classical
  let group := groupedSource p states report target
  have hpoint (r : EndpointLabel L N) : (epsilon / 8) *
      (if epsilon / 2 < ((group.state r).val - (target r).val).traceNorm
        then group.law.prob r else 0) ≤ fiberBadMass p states report target (epsilon / 4) r := by
    by_cases hb : epsilon / 2 < ((group.state r).val - (target r).val).traceNorm
    · simp only [hb, if_true]
      have hl := fiber_linear_bound p states report target epsilon heps.le r
      change group.law.prob r * ((group.state r).val - (target r).val).traceNorm ≤
        group.law.prob r * (epsilon / 4) + 2 * fiberBadMass p states report target (epsilon / 4) r at hl
      have hm := mul_le_mul_of_nonneg_left hb.le (group.law.nonneg r)
      nlinarith
    · simp only [hb, if_false, mul_zero]
      exact fiberBadMass_nonneg p states report target (epsilon / 4) r
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hpoint r)
  rw [fiberBadMass_sum] at hsum
  have hmass : (epsilon / 8) * badMass group target (epsilon / 2) ≤
      pathBadMass p states report target (epsilon / 4) := by
    simpa only [badMass, eventMass, Finset.mul_sum] using hsum
  apply (le_div_iff₀ heps).2
  change badMass group target (epsilon / 2) * epsilon ≤
    8 * pathBadMass p states report target (epsilon / 4)
  nlinarith

/-- Compose the derived path grouping with the actual full CQ matrix bridge.
The path-law and native channel estimates remain distinct external obligations. -/
theorem grouped_path_native_budget {W : Type} [Fintype W] [DecidableEq W] {L N d : ℕ}
    (p : FinDist W) (states : W → DensityOperator d) (report : W → EndpointLabel L N)
    (target : EndpointLabel L N → DensityOperator d) (native : SourceCQ L N d) (epsilon delta : ℝ)
    (heps : 0 < epsilon) (heps_one : epsilon ≤ 1) (hdelta : 0 < delta)
    (hpath : pathBadMass p states report target (epsilon / 4) ≤ delta * epsilon / 32)
    (hmatrix : (1 / 2 : ℝ) *
      (cqMatrix native - cqMatrix (groupedSource p states report target)).traceNorm ≤ delta * epsilon / 64) :
    badMass native target epsilon < delta := by
  apply full_matrix_budget_transfer (groupedSource p states report target) native target
    epsilon delta heps heps_one hdelta _ hmatrix
  apply (grouping_bad_mass_le p states report target epsilon heps).trans
  apply (div_le_iff₀ heps).2
  nlinarith

/-- Original successful index/sign paths, reported as their FULL physical S.
No redefinition as Gaussian cells, altered quantiles or grouped-state input. -/
theorem successful_path_native_budget {L N d : ℕ} (p : FinDist (SuccessfulPath L N))
    (states : SuccessfulPath L N → DensityOperator d)
    (target : EndpointLabel L N → DensityOperator d) (native : SourceCQ L N d) (epsilon delta : ℝ)
    (heps : 0 < epsilon) (heps_one : epsilon ≤ 1) (hdelta : 0 < delta)
    (hpath : pathBadMass p states successfulEndpoint target (epsilon / 4) ≤ delta * epsilon / 32)
    (hmatrix : (1 / 2 : ℝ) *
      (cqMatrix native - cqMatrix (groupedSource p states successfulEndpoint target)).traceNorm ≤
        delta * epsilon / 64) :
    badMass native target epsilon < delta :=
  grouped_path_native_budget p states successfulEndpoint target native epsilon delta
    heps heps_one hdelta hpath hmatrix

end QuantumAlgorithmOpenQuestion.ThermalSamplingAdvantage
