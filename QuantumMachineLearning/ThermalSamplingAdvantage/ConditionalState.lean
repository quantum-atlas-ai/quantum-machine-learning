import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDistTV
import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! # Conditional state error for the actual thermal-source endpoint record

The record is the full integer endpoint S, encoded by S+N. Unreachable labels
may have zero mass; no minimum label probability is assumed. The source CQ
model contains legal finite density matrices and normalized probabilities,
without a correctness bound as a field. This module proves the CQ-to-conditional
bridge used by the research draft (76), not the Pauli controller's CQ bound,
path grouping, Gaussian labels, Azuma theorem or complete G1--G3.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmOpenQuestion.ThermalSamplingAdvantage

open Qatlib Matrix
open scoped BigOperators

/-- Full physical endpoint S_j in [-N,N], with S_j+N stored as a finite index. -/
abbrev EndpointLabel (L N : ℕ) := Fin L → Fin (2 * N + 1)

/-- The same-run public endpoint and live state; no accuracy is postulated. -/
structure SourceCQ (L N d : ℕ) where
  law : FinDist (EndpointLabel L N)
  state : EndpointLabel L N → DensityOperator d

/-- Event mass under a normalized source law. -/
def eventMass {R : Type*} [Fintype R] (p : FinDist R) (E : R → Prop) : ℝ :=
  by classical exact ∑ r, if E r then p.prob r else 0

/-- Actual difference of the unnormalized matrix blocks at one endpoint. -/
def blockDifference {L N d : ℕ} (ideal native : SourceCQ L N d)
    (r : EndpointLabel L N) : Operator d :=
  (native.law.prob r : ℂ) • (native.state r).val -
    (ideal.law.prob r : ℂ) • (ideal.state r).val

/-- Half trace distance in the explicit block-sum representation of this CQ law. -/
def cqError {L N d : ℕ} (ideal native : SourceCQ L N d) : ℝ :=
  (1 / 2 : ℝ) * ∑ r, (blockDifference ideal native r).traceNorm

/-- Bad mass uses raw trace norm, with the reference state at the SAME label. -/
def badMass {L N d : ℕ} (source : SourceCQ L N d)
    (target : EndpointLabel L N → DensityOperator d) (epsilon : ℝ) : ℝ :=
  eventMass source.law fun r => epsilon < ((source.state r).val - (target r).val).traceNorm

private theorem density_traceNorm {d : ℕ} (rho : DensityOperator d) :
    rho.val.traceNorm = 1 := by
  have h := congrArg Complex.re rho.property.1.traceNorm_eq_trace
  simpa [rho.property.2] using h

private theorem weight_difference_le {d : ℕ} (rho sigma : DensityOperator d)
    (p q : ℝ) : |q - p| ≤ ((q : ℂ) • sigma.val - (p : ℂ) • rho.val).traceNorm := by
  have h := Matrix.abs_trace_le_traceNorm ((q : ℂ) • sigma.val - (p : ℂ) • rho.val)
  simpa [Matrix.trace_sub, Matrix.trace_smul, rho.property.2, sigma.property.2,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

private theorem conditional_point_le {d : ℕ} (rho sigma : DensityOperator d)
    (p q : ℝ) (hq : 0 ≤ q) :
    q * (sigma.val - rho.val).traceNorm ≤
      ((q : ℂ) • sigma.val - (p : ℂ) • rho.val).traceNorm + |q - p| := by
  have he : (q : ℂ) • (sigma.val - rho.val) =
      ((q : ℂ) • sigma.val - (p : ℂ) • rho.val) + ((p - q : ℝ) : ℂ) • rho.val := by
    simp only [Complex.ofReal_sub, sub_smul, smul_sub]
    abel
  have ht := Matrix.traceNorm_add_le
    ((q : ℂ) • sigma.val - (p : ℂ) • rho.val) (((p - q : ℝ) : ℂ) • rho.val)
  rw [← he] at ht
  rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul] at ht
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq,
    density_traceNorm, mul_one, abs_sub_comm p q] using ht

/-- The native-weighted conditional RAW trace error is at most four CQ error.
Ideal null labels require no separate division or support promise. -/
theorem conditional_traceNorm_sum_le {L N d : ℕ} (ideal native : SourceCQ L N d) :
    (∑ r, native.law.prob r * ((native.state r).val - (ideal.state r).val).traceNorm)
      ≤ 4 * cqError ideal native := by
  have hpoint (r : EndpointLabel L N) :=
    (conditional_point_le (ideal.state r) (native.state r) (ideal.law.prob r)
      (native.law.prob r) (native.law.nonneg r)).trans
      (add_le_add (le_refl _) (weight_difference_le (ideal.state r) (native.state r)
        (ideal.law.prob r) (native.law.prob r)))
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hpoint r)
  simp only [Finset.sum_add_distrib] at hsum
  unfold cqError blockDifference
  linarith


private theorem finite_event_mass_le {R : Type*} [Fintype R]
    (p q : FinDist R) (E : R → Prop) :
    eventMass q E ≤ eventMass p E + (1 / 2 : ℝ) * ∑ r, |q.prob r - p.prob r| := by
  classical
  have hpoint (r : R) :
      2 * (if E r then q.prob r - p.prob r else 0) ≤
        |q.prob r - p.prob r| + (q.prob r - p.prob r) := by
    by_cases h : E r
    · simp only [h, if_true]
      linarith [le_abs_self (q.prob r - p.prob r)]
    · simp only [h, if_false]
      linarith [neg_le_abs (q.prob r - p.prob r)]
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hpoint r)
  have he : (∑ r, if E r then q.prob r - p.prob r else 0) = eventMass q E - eventMass p E := by
    unfold eventMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, q.sum_one, p.sum_one,
    sub_self, add_zero, ← Finset.mul_sum] at hsum
  rw [he] at hsum
  linarith

/-- Any event in the actual report changes by at most the joint CQ error. -/
theorem endpoint_event_mass_le {L N d : ℕ} (ideal native : SourceCQ L N d)
    (E : EndpointLabel L N → Prop) :
    eventMass native.law E ≤ eventMass ideal.law E + cqError ideal native := by
  have h := finite_event_mass_le ideal.law native.law E
  have hm : (1 / 2 : ℝ) * ∑ r, |native.law.prob r - ideal.law.prob r| ≤
      cqError ideal native := by
    unfold cqError
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun r _ =>
      weight_difference_le (ideal.state r) (native.state r) (ideal.law.prob r) (native.law.prob r)
  linarith

private theorem finite_markov {R : Type*} [Fintype R] (p : FinDist R)
    (f : R → ℝ) (hf : ∀ r, 0 ≤ f r) (t : ℝ) (ht : 0 < t) :
    eventMass p (fun r => t < f r) ≤ (∑ r, p.prob r * f r) / t := by
  classical
  have hpoint (r : R) : t * (if t < f r then p.prob r else 0) ≤ p.prob r * f r := by
    by_cases h : t < f r
    · simp only [h, if_true]
      nlinarith [mul_le_mul_of_nonneg_left h.le (p.nonneg r)]
    · simp only [h, if_false, mul_zero]
      exact mul_nonneg (p.nonneg r) (hf r)
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hpoint r)
  apply (le_div_iff₀ ht).2
  simpa [eventMass, Finset.mul_sum, mul_comm] using hsum

/-- The comparison is conditional on the actual native endpoint law, including
labels which had zero ideal probability. Raw trace norm is used throughout. -/
theorem conditional_bad_mass_le {L N d : ℕ} (ideal native : SourceCQ L N d)
    (t : ℝ) (ht : 0 < t) :
    badMass native ideal.state t ≤ 4 * cqError ideal native / t := by
  have hm := finite_markov native.law
    (fun r => ((native.state r).val - (ideal.state r).val).traceNorm)
    (fun r => Matrix.traceNorm_nonneg _) t ht
  exact hm.trans (div_le_div_of_nonneg_right
    (conditional_traceNorm_sum_le ideal native) ht.le)

private theorem raw_traceNorm_triangle {d : ℕ} (a b c : Operator d) :
    (a - c).traceNorm ≤ (a - b).traceNorm + (b - c).traceNorm := by
  have he : a - c = (a - b) + (b - c) := by abel
  rw [he]
  exact Matrix.traceNorm_add_le _ _

/-- The native same-label target guarantee follows from an ideal guarantee and
an unconditioned CQ bound. This does not assume a minimum endpoint mass. -/
theorem native_target_bad_mass_le {L N d : ℕ} (ideal native : SourceCQ L N d)
    (target : EndpointLabel L N → DensityOperator d) (epsilon : ℝ) (heps : 0 < epsilon) :
    badMass native target epsilon ≤ badMass ideal target (epsilon / 2) +
      cqError ideal native + 8 * cqError ideal native / epsilon := by
  classical
  let E := fun r => epsilon / 2 < ((ideal.state r).val - (target r).val).traceNorm
  let F := fun r => epsilon / 2 < ((native.state r).val - (ideal.state r).val).traceNorm
  have hsubset (r : EndpointLabel L N)
      (h : epsilon < ((native.state r).val - (target r).val).traceNorm) : E r ∨ F r := by
    have ht := raw_traceNorm_triangle (native.state r).val (ideal.state r).val (target r).val
    dsimp [E, F]
    by_cases hi : epsilon / 2 < ((ideal.state r).val - (target r).val).traceNorm
    · exact Or.inl hi
    · right
      by_contra hn
      have hi' := not_lt.mp hi
      have hn' := not_lt.mp hn
      linarith
  have hpoint (r : EndpointLabel L N) :
      (if epsilon < ((native.state r).val - (target r).val).traceNorm then native.law.prob r else 0) ≤
        (if E r then native.law.prob r else 0) + (if F r then native.law.prob r else 0) := by
    by_cases h : epsilon < ((native.state r).val - (target r).val).traceNorm
    · rcases hsubset r h with hi | hn
      · simp only [h, hi, if_true]
        split_ifs <;> linarith [native.law.nonneg r]
      · simp only [h, hn, if_true]
        split_ifs <;> linarith [native.law.nonneg r]
    · simp only [h, if_false]
      split_ifs <;> linarith [native.law.nonneg r]
  have hu : badMass native target epsilon ≤ eventMass native.law E +
      badMass native ideal.state (epsilon / 2) := by
    have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hpoint r)
    simpa [badMass, eventMass, F, Finset.sum_add_distrib] using hsum
  have he := endpoint_event_mass_le ideal native E
  have hc := conditional_bad_mass_le ideal native (epsilon / 2) (by linarith)
  have he' : eventMass native.law E ≤ badMass ideal target (epsilon / 2) + cqError ideal native := he
  have hdiv : 4 * cqError ideal native / (epsilon / 2) = 8 * cqError ideal native / epsilon := by ring
  rw [hdiv] at hc
  linarith

/-- Actual thermal-source budget (76d): native error at most delta*epsilon/64
and ideal retained-label failure at most delta/4 suffice for failure < delta.
The two accuracy inputs are separate claims, not fields of the source model. -/
theorem exact_label_budget_transfer {L N d : ℕ} (ideal native : SourceCQ L N d)
    (target : EndpointLabel L N → DensityOperator d) (epsilon delta : ℝ)
    (heps : 0 < epsilon) (heps_one : epsilon ≤ 1) (hdelta : 0 < delta)
    (hideal : badMass ideal target (epsilon / 2) ≤ delta / 4)
    (hcq : cqError ideal native ≤ delta * epsilon / 64) :
    badMass native target epsilon < delta := by
  have h := native_target_bad_mass_le ideal native target epsilon heps
  have hcq' : cqError ideal native ≤ delta / 64 := by
    nlinarith [mul_le_mul_of_nonneg_left heps_one hdelta.le]
  have hd : 8 * cqError ideal native / epsilon ≤ delta / 8 := by
    apply (div_le_iff₀ heps).2
    nlinarith
  linarith

end QuantumAlgorithmOpenQuestion.ThermalSamplingAdvantage
