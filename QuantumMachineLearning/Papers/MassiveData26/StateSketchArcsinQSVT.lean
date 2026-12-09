module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchArcsinPolynomial
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSineEncoding
public import Qatlib.Concepts.QsvtCore.QsVtMain.LengthQSVT
public import Qatlib.Concepts.CoherentSim.CoherentOAA.OddApproximation
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Exact real-QSVT consumer for the state-sketch arcsine polynomial

This module consumes the ideal real-QSVT theorem
`source_length_cpp_real_singular_transform` for the odd arcsine polynomial used after (373) of
Zhao et al., `arXiv:2604.07639v2`.  The signed diagonal bridge is essential: the sine encoding is
not replaced by its absolute-value spectrum, so negative diagonal entries keep their signs.

## Main statements

* `stateSketchArcsinEvenFactor_mul_square_eval`: the complex even factor recovers the real odd
  polynomial through `x ↦ x * q(x ^ 2)`.
* `stateSketchArcsin_oddSingularTransform_diagonal`: the odd singular transform of a signed real
  diagonal is the coordinatewise polynomial evaluation.
* `stateSketchArcsin_realQSVT`: an exact projected-unitary encoding of the polynomial diagonal,
  its half-angle operator-norm error, and the exact compiled instruction counts.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix Polynomial
open Qatlib.Concepts.RiskEstimation.PolyReadout (riskArcsinCoeff riskArcsinTail)
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.CoherentSim.CoherentOAA
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- The complex even factor whose coefficients are half the odd arcsine-series coefficients. -/
noncomputable def stateSketchArcsinEvenFactor (u : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (u + 1),
    Polynomial.C (((riskArcsinCoeff j / 2 : ℝ) : ℂ)) * Polynomial.X ^ j

/-- Multiplying the even factor by `x` after evaluating it at `x ^ 2` recovers the real odd
arcsine polynomial. -/
theorem stateSketchArcsinEvenFactor_mul_square_eval (u : ℕ) (x : ℝ) :
    (x : ℂ) * (stateSketchArcsinEvenFactor u).eval ((x : ℂ) ^ 2) =
      (((stateSketchArcsinPolynomial u).eval x : ℝ) : ℂ) := by
  have hdouble : (2 : ℂ) * (((stateSketchArcsinPolynomial u).eval x : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (u + 1), (riskArcsinCoeff j : ℂ) * (x : ℂ) ^ (2 * j + 1) := by
    have h := congrArg Complex.ofReal (stateSketchArcsinPolynomial_double_eval u x)
    push_cast at h
    exact h
  simp only [stateSketchArcsinEvenFactor, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  calc
    (x : ℂ) * ∑ j ∈ Finset.range (u + 1),
        (((riskArcsinCoeff j / 2 : ℝ) : ℂ)) * ((x : ℂ) ^ 2) ^ j
      = (1 / 2 : ℂ) * ∑ j ∈ Finset.range (u + 1),
          (riskArcsinCoeff j : ℂ) * (x : ℂ) ^ (2 * j + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hxpow : (x : ℂ) ^ (2 * j + 1) = ((x : ℂ) ^ 2) ^ j * (x : ℂ) :=
          (pow_succ (x : ℂ) (2 * j)).trans
            (congrArg (fun z : ℂ => z * (x : ℂ)) (pow_mul (x : ℂ) 2 j))
        rw [hxpow]
        push_cast
        ring
    _ = (((stateSketchArcsinPolynomial u).eval x : ℝ) : ℂ) := by
        linear_combination -(1 / 2 : ℂ) * hdouble

/-- Polynomial functional calculus commutes with complex diagonal matrices. -/
theorem aeval_diagonal_complex {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal z) p = Matrix.diagonal fun i => p.eval (z i) := by
  have heval : (Polynomial.aeval z) p = fun i => p.eval (z i) := by
    funext i
    rw [Polynomial.aeval_pi_apply₂]
    simp [Polynomial.aeval_def]
  have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℂ) z p
  rw [heval] at h
  exact h

/-- The odd singular transform of a signed real diagonal is coordinatewise evaluation of the
odd arcsine polynomial.  In particular, the proof retains the signs of the diagonal entries. -/
theorem stateSketchArcsin_oddSingularTransform_diagonal {I : Type*} [Fintype I]
    [DecidableEq I] (u : ℕ) (a : I → ℝ) :
    oddSingularTransform
      (Matrix.diagonal fun i => (a i : ℂ))
      (fun x : ℝ => (((stateSketchArcsinPolynomial u).eval x : ℝ) : ℂ)) =
    Matrix.diagonal fun i =>
      (((stateSketchArcsinPolynomial u).eval (a i) : ℝ) : ℂ) := by
  let A : Matrix I I ℂ := Matrix.diagonal fun i => (a i : ℂ)
  let q : Polynomial ℂ := stateSketchArcsinEvenFactor u
  have hgram := mul_gram_aeval_eq_oddSingularTransform A q
  have hAgram : Aᴴ * A = Matrix.diagonal fun i => ((a i : ℂ) ^ 2) := by
    dsimp [A]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  have haeval : Polynomial.aeval (Aᴴ * A) q =
      Matrix.diagonal fun i => q.eval ((a i : ℂ) ^ 2) := by
    rw [hAgram]
    exact aeval_diagonal_complex (fun i => (a i : ℂ) ^ 2) q
  have hmul : A * Polynomial.aeval (Aᴴ * A) q =
      Matrix.diagonal fun i => (a i : ℂ) * q.eval ((a i : ℂ) ^ 2) := by
    rw [haeval]
    dsimp [A]
    rw [Matrix.diagonal_mul_diagonal]
  have hfun :
      (fun x : ℝ => (((stateSketchArcsinPolynomial u).eval x : ℝ) : ℂ)) =
        (fun x : ℝ => (x : ℂ) * q.eval ((x : ℂ) ^ 2)) := by
    funext x
    exact (stateSketchArcsinEvenFactor_mul_square_eval u x).symm
  rw [hfun, ← hgram, hmul]
  congr 1
  funext i
  exact stateSketchArcsinEvenFactor_mul_square_eval u (a i)

/-- The arcsine phase table depends on the truncation order alone. It
encodes every admissible sine diagonal at that order. -/
theorem stateSketchArcsin_realQSVT_uniform (u : ℕ) :
    ∃ Φ : List ℝ,
      Φ.length = 2 * u + 1 ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2 * u + 1, 2 * u, 2 * (u + 1), 2 * u + 1) ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] (a : α → ℝ),
        (∀ i, |a i| ≤ 1) →
        ProjectedUnitaryEncoding
          (Matrix.diagonal fun i =>
            (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ))
          (sourceRealWord (select (stateSketchSineSelection a))
            (rangeProjector stateSketchSineRightFrame)
            (rangeProjector stateSketchSineLeftFrame) Φ)
          (sourceAverageClean stateSketchSineLeftFrame)
          (sourceAverageClean stateSketchSineRightFrame) ∧
        ‖(Matrix.diagonal fun i =>
            (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ)) -
          (1 / 2 : ℂ) • Matrix.diagonal fun i => (a i : ℂ)‖ ≤
          stateSketchArcsinApproxFactor *
            (riskArcsinTail u * Real.sin 1 ^ (2 * u + 3)) := by
  have hdegree :
      (stateSketchArcsinPolynomial u).degree ≤ ((2 * u + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_of_natDegree_le (stateSketchArcsinPolynomial_natDegree_le u)
  have hparity : HasRealParity (2 * u + 1) (stateSketchArcsinPolynomial u) := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [stateSketchArcsinPolynomial_eval_neg]
    have hodd : Odd (2 * u + 1) := ⟨u, by omega⟩
    rw [hodd.neg_one_pow]
    ring
  have hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(stateSketchArcsinPolynomial u).eval x| ≤ 1 := by
    intro x hx
    exact stateSketchArcsinPolynomial_abs_eval_le_one u x (abs_le.mpr hx)
  obtain ⟨Φ, hlen, hre⟩ := source_length_real_phase_existence
    (stateSketchArcsinPolynomial u) (2 * u + 1) (by omega) hdegree hparity hbound
  have hdiv₁ : (2 * u + 1) / 2 = u := by omega
  have hdiv₂ : (2 * u + 1 + 1) / 2 = u + 1 := by omega
  refine ⟨Φ, hlen, ?_, ?_⟩
  · simpa only [sourceRealFamily, List.length_map, hlen, hdiv₁, hdiv₂] using cppCompile_counts (sourceRealFamily Φ)
  intro α _ _ a ha
  have hmod : Φ.length % 2 = 1 := by rw [hlen]; omega
  have henc :=
    (source_cpp_real_singular_transform_of_response (Bool × α) α α
      (Matrix.diagonal fun i => (Real.sin (a i) : ℂ))
      (select (stateSketchSineSelection a))
      stateSketchSineLeftFrame stateSketchSineRightFrame
      (stateSketchArcsinPolynomial u) Φ
      (stateSketchSine_projectedUnitaryEncoding a) hre).1 hmod
  rw [stateSketchArcsin_oddSingularTransform_diagonal u (fun i => Real.sin (a i))] at henc
  exact ⟨henc, stateSketchArcsinPolynomial_diagonal_error u a ha⟩

/-- The odd arcsine polynomial gives an exact real-QSVT consumer for the sine encoding.  The
phase list has length `2 * u + 1`, its compiled instruction counts are exact, and its encoded
diagonal approximates the half-angle diagonal in operator norm. -/
theorem stateSketchArcsin_realQSVT {α : Type} [Fintype α] [DecidableEq α]
    (u : ℕ) (a : α → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ∃ Φ : List ℝ,
      Φ.length = 2 * u + 1 ∧
      ProjectedUnitaryEncoding
        (Matrix.diagonal fun i =>
          (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ))
        (sourceRealWord (select (stateSketchSineSelection a))
          (rangeProjector stateSketchSineRightFrame)
          (rangeProjector stateSketchSineLeftFrame) Φ)
        (sourceAverageClean stateSketchSineLeftFrame)
        (sourceAverageClean stateSketchSineRightFrame) ∧
      ‖(Matrix.diagonal fun i =>
          (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ)) -
        (1 / 2 : ℂ) • Matrix.diagonal fun i => (a i : ℂ)‖ ≤
        stateSketchArcsinApproxFactor *
          (riskArcsinTail u * Real.sin 1 ^ (2 * u + 3)) ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) =
        (2 * u + 1, 2 * u, 2 * (u + 1), 2 * u + 1) := by
  obtain ⟨Φ, hlen, hcounts, hphase⟩ := stateSketchArcsin_realQSVT_uniform u
  obtain ⟨henc, herr⟩ := hphase a ha
  exact ⟨Φ, hlen, henc, herr, hcounts⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
