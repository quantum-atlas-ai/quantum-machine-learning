module

public import QuantumMachineLearning.Papers.InformationBounds21.MajorityProjector
public import QuantumMachineLearning.Papers.InformationBounds21.MagnitudeEstimation
public import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
public import Qatlib.Concepts.PauliClifford.PauliBasis
import Mathlib.Tactic.Linarith

/-!
# Concentration of a majority sign projection

Appendix E.1(b) of arXiv:2101.02464v2 retains copies of the state for
sign readout. For one requested Pauli observable, the bad majority
projector has the same weight as the empirical-mean sign error of
independent one-copy measurements.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint word_unitary)
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (independent weightedSum)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)
open scoped BigOperators Classical ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- The numerical score associated with an eigenvalue sign. -/
def signScore (b : Bool) : ℝ := if b then 1 else -1

private theorem signScore_mem (b : Bool) : signScore b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> norm_num [signScore]

private theorem majoritySign_true_iff {m : ℕ} (hm : 0 < m) (r : Fin m → Bool) :
    majoritySign r = true ↔ 0 ≤ empiricalScore signScore r := by
  let S := Finset.univ.filter fun i : Fin m => r i
  have hpoint (i : Fin m) :
      signScore (r i) = 2 * (if r i then (1 : ℝ) else 0) - 1 := by
    cases h : r i <;> norm_num [signScore, h]
  have hcard : (∑ i : Fin m, if r i then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [S]
  have hscore : empiricalScore signScore r = (m : ℝ)⁻¹ * (2 * (S.card : ℝ) - m) := by
    unfold empiricalScore weightedSum
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcard]
    simp
  have hcast : (m ≤ 2 * S.card) ↔ (m : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast Iff.rfl
  rw [majoritySign, decide_eq_true_eq, hscore]
  change m ≤ 2 * S.card ↔ _
  have hreal : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hcast, mul_nonneg_iff_of_pos_left (inv_pos.mpr hreal), sub_nonneg]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The eigenvalue projectors of a Hermitian involution. -/
def signProjector (A : Matrix I I ℂ) (b : Bool) : Matrix I I ℂ :=
  (1 / 2 : ℂ) • (if b then 1 + A else 1 - A)

omit [Fintype I] in
theorem signProjector_adjoint (A : Matrix I I ℂ) (hstar : Aᴴ = A) (b : Bool) :
    (signProjector A b)ᴴ = signProjector A b := by
  cases b <;> norm_num [signProjector, conjTranspose_smul, conjTranspose_add, conjTranspose_sub, hstar]

theorem signProjector_mul (A : Matrix I I ℂ) (hA : A * A = 1) (b c : Bool) :
    signProjector A b * signProjector A c = if b = c then signProjector A b else 0 := by
  cases b <;> cases c <;>
    simp only [signProjector, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.smul_mul,
      Matrix.mul_smul, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, hA] <;>
    module

omit [Fintype I] in
theorem signProjector_sum (A : Matrix I I ℂ) : (∑ b, signProjector A b) = 1 := by
  rw [Fintype.sum_bool]
  simp only [signProjector, Bool.false_eq_true, ↓reduceIte]
  module

theorem signProjector_pos (A : Matrix I I ℂ) (hstar : Aᴴ = A) (hA : A * A = 1)
    (b : Bool) : (signProjector A b).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (signProjector A b)
  rw [signProjector_adjoint A hstar, signProjector_mul A hA b b, ite_eq_left rfl] at h
  exact h

/-- The single-copy Born law of the sign of an involution. -/
def signBornLaw (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hstar : Aᴴ = A) (hA : A * A = 1) : FinDist Bool where
  prob b := (trace (signProjector A b * ρ)).re
  nonneg b := trace_mul_nonneg (signProjector_pos A hstar hA b) hρ
  sum_one := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, signProjector_sum, one_mul, htr,
      Complex.one_re]

/-- The signed mean is the observable expectation on the input state. -/
theorem signBornLaw_expect (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hstar : Aᴴ = A) (hA : A * A = 1) :
    (signBornLaw ρ A hρ htr hstar hA).expect signScore = (trace (A * ρ)).re := by
  have hdiff : signProjector A true - signProjector A false = A := by
    simp only [signProjector, Bool.false_eq_true, ↓reduceIte]
    module
  unfold FinDist.expect
  rw [Fintype.sum_bool]
  simp only [signBornLaw, signScore, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
    ← sub_eq_add_neg, ← Complex.sub_re, ← trace_sub, ← sub_mul, hdiff]

private theorem trace_signProjector_mul_real (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef)
    (hstar : Aᴴ = A) (b : Bool) :
    ((trace (signProjector A b * ρ)).re : ℂ) = trace (signProjector A b * ρ) := by
  have h : star (trace (signProjector A b * ρ)) = trace (signProjector A b * ρ) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hρ.1.eq, signProjector_adjoint A hstar,
      trace_mul_comm]
  have him := congrArg Complex.im h
  change -(trace (signProjector A b * ρ)).im = (trace (signProjector A b * ρ)).im at him
  exact Complex.ext (Complex.ofReal_re _) (by simp only [Complex.ofReal_im]; linarith)

/-- The weight of a given majority projection is exactly its independent
sign-record probability, including for arbitrary mixed inputs. -/
theorem majorityProjector_born (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hstar : Aᴴ = A) (hA : A * A = 1) (m : ℕ) (b : Bool) :
    (trace (majorityProjector (m := m) (signProjector A) b * copyTensor (fun _ => ρ))).re =
      (signBornLaw ρ A hρ htr hstar hA).probEvent (fun r : Fin m → Bool => majoritySign r = b) := by
  rw [majorityProjector_trace, Complex.re_sum]
  change _ = Qatlib.Concepts.ProbabilityCore.Concentration.eventMass
    (independent (fun _ : Fin m => signBornLaw ρ A hρ htr hstar hA)) _
  unfold Qatlib.Concepts.ProbabilityCore.Concentration.eventMass
  refine Finset.sum_congr rfl fun r _ => ?_
  have hprod : (∏ i : Fin m, trace (signProjector A (r i) * ρ)) =
      ((∏ i : Fin m, (trace (signProjector A (r i) * ρ)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => (trace_signProjector_mul_real ρ A hρ hstar _).symm
  rw [hprod, Complex.ofReal_re]
  rfl

/-- The wrong majority outcome on the retained copies has exponentially
small Born weight whenever the expectation magnitude is bounded below. -/
theorem majorityProjector_wrong_sign_tail (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hstar : Aᴴ = A) (hA : A * A = 1) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε)
    (hgap : ε ≤ |(trace (A * ρ)).re|) :
    let correct := decide (0 ≤ (trace (A * ρ)).re)
    (trace (majorityProjector (m := m) (signProjector A) (!correct) *
      copyTensor (fun _ => ρ))).re ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 2) := by
  let law := signBornLaw ρ A hρ htr hstar hA
  let μ := (trace (A * ρ)).re
  let correct := decide (0 ≤ μ)
  change (trace (majorityProjector (m := m) (signProjector A) (!correct) *
    copyTensor (fun _ => ρ))).re ≤ _
  rw [majorityProjector_born ρ A hρ htr hstar hA]
  change law.probEvent _ ≤ _
  have htail := empiricalScore_tail law signScore hm signScore_mem hε
  rw [signBornLaw_expect] at htail
  refine (eventMass_mono (independent (fun _ : Fin m => law)) _ _ ?_).trans htail
  intro r hr
  change majoritySign r = !correct at hr
  change ε ≤ |empiricalScore signScore r - μ|
  by_cases hμ : 0 ≤ μ
  · have hre : ¬ 0 ≤ empiricalScore signScore r := by
      intro hh
      have ht := (majoritySign_true_iff hm r).mpr hh
      simp [correct, hμ, ht] at hr
    change ε ≤ |μ| at hgap
    rw [abs_of_nonneg hμ] at hgap
    exact (by linarith : ε ≤ -(empiricalScore signScore r - μ)).trans (neg_le_abs _)
  · have hre : 0 ≤ empiricalScore signScore r := by
      apply (majoritySign_true_iff hm r).mp
      simpa [correct, hμ] using hr
    change ε ≤ |μ| at hgap
    rw [abs_of_nonpos (le_of_not_ge hμ)] at hgap
    exact (by linarith : ε ≤ empiricalScore signScore r - μ).trans (le_abs_self _)

/-- The majority-sign bound uses the locked Pauli matrix on the actual
qubit register. -/
theorem pauli_majority_wrong_sign_tail {n m : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (word : Fin n → Fin 4)
    (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (hgap : ε ≤ |(trace (pauliWord word * ρ)).re|) :
    let correct := decide (0 ≤ (trace (pauliWord word * ρ)).re)
    (trace (majorityProjector (m := m) (signProjector (pauliWord word)) (!correct) *
      copyTensor (fun _ => ρ))).re ≤ 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 2) := by
  have hu := word_unitary word
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, word_adjoint] at hu
  exact majorityProjector_wrong_sign_tail ρ _ hρ htr (word_adjoint word) hu hm hε hgap

end
end
end QuantumMachineLearning.Papers.InformationBounds21
