module

public import QuantumMachineLearning.Papers.InformationBounds21.BellWordReadout
public import QuantumMachineLearning.Papers.InformationBounds21.MagnitudeEstimation
public import Qatlib.Foundations.PureStateMath.BornBridge.PhyslibStates
public import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
import Mathlib.Tactic.Linarith

/-!
# The Born law of the paired Bell experiment

The measurement probabilities in arXiv:2101.02464v2, Appendix E.1(a),
are the Born weights on two copies of an arbitrary trace-one positive
input. This connects the multi-observable concentration theorem to
the actual quantum measurement. The same law serves the single
observable task in arXiv:2112.00778v1, Appendix D.2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Matrix ComplexOrder Kronecker

noncomputable section
@[expose] public section

/-- Unnormalized amplitudes of a tensor Bell effect in two-copy register order. -/
def bellWordAmplitude {n : ℕ} (o : Fin n → Bool × Bool)
    (i : BellRegister n × BellRegister n) : ℂ :=
  ∏ k, bellAmplitude (o k) (i.1 k, i.2 k)

/-- Each product effect is a positive multiple of an outer product. -/
theorem bellWordEffect_posSemidef {n : ℕ} (o : Fin n → Bool × Bool) :
    (bellWordEffect o).PosSemidef := by
  let v := bellWordAmplitude o
  have hr : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  have he : bellWordEffect o = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) • Matrix.vecMulVec v (star v) := by
    ext i j
    change (∏ k, bellAmplitude (o k) (i.1 k, i.2 k) *
      bellAmplitude (o k) (j.1 k, j.2 k) / 2) =
      (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * (v i * starRingEnd ℂ (v j))
    simp only [v, bellWordAmplitude, map_prod, starRingEnd_apply, star_bellAmplitude, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_comm _ _
  rw [he]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr hr)

/-- The one-round law consists exactly of the positive, normalized two-copy Born weights. -/
def bellWordLaw {n : ℕ} (ρ : Matrix (BellRegister n) (BellRegister n) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) : FinDist (Fin n → Bool × Bool) where
  prob o := (twoCopyWeight ρ (bellWordEffect o)).re
  nonneg o :=
    Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion.trace_mul_nonneg
      (bellWordEffect_posSemidef o)
      (Qatlib.Foundations.PureStateMath.BornBridge.posSemidef_tensorGate hρ hρ)
  sum_one := by
    simp only [twoCopyWeight, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
    rw [sum_bellWordEffect, one_mul, Matrix.trace_kronecker, htrace, one_mul, Complex.one_re]

/-- Hermiticity of the state and observable makes the one-copy expectation real. -/
theorem pauliWord_trace_im_zero {n : ℕ} (ρ : Matrix (BellRegister n) (BellRegister n) ℂ)
    (hρ : ρ.PosSemidef) (a : Fin n → Fin 4) : (Matrix.trace (pauliWord a * ρ)).im = 0 := by
  have h : star (Matrix.trace (pauliWord a * ρ)) = Matrix.trace (pauliWord a * ρ) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliWord_conjTranspose,
      hρ.1.eq, Matrix.trace_mul_comm]
  have hi := congrArg Complex.im h
  change (starRingEnd ℂ (Matrix.trace (pauliWord a * ρ))).im =
    (Matrix.trace (pauliWord a * ρ)).im at hi
  rw [Complex.conj_im] at hi
  linarith

/-- The actual tensor Bell Born law has mean score equal to the squared Pauli expectation. -/
theorem bellWordLaw_score_mean {n : ℕ} (ρ : Matrix (BellRegister n) (BellRegister n) ℂ)
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (a : Fin n → Fin 4) :
    (bellWordLaw ρ hρ htrace).expect (bellWordScore a) = (Matrix.trace (pauliWord a * ρ)).re ^ 2 := by
  simpa only [FinDist.expect, bellWordLaw, mul_comm, sq_abs] using
    twoCopyWeight_real_signed_sum ρ (pauliWord a) bellWordEffect (bellWordScore a)
      (bellWordEffect_signed_resolution a) (pauliWord_trace_im_zero ρ hρ a)

/-- One common physical Bell record gives simultaneous magnitude estimates for all supplied
Pauli words, with probability of any estimate outside the tolerance bounded explicitly. -/
theorem bellWord_magnitudes_tail {n M m : ℕ} (hm : 0 < m)
    (ρ : Matrix (BellRegister n) (BellRegister n) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (a : Fin M → Fin n → Fin 4) {ε : ℝ} (hε : 0 < ε) :
    (bellWordLaw ρ hρ htrace).probEvent
      (fun record : Fin m → (Fin n → Bool × Bool) => ∃ j,
        ε ≤ abs (Real.sqrt (max 0 (empiricalScore (bellWordScore (a j)) record)) -
          abs (Matrix.trace (pauliWord (a j) * ρ)).re)) ≤
      M * (2 * Real.exp (-(m : ℝ) * ε ^ 4 / 2)) :=
  simultaneous_magnitude_tail (bellWordLaw ρ hρ htrace) hm
    (fun j => bellWordScore (a j)) (fun j o => abs_le.mp (abs_bellWordScore (a j) o).le)
    (fun j => (Matrix.trace (pauliWord (a j) * ρ)).re)
    (fun j => bellWordLaw_score_mean ρ hρ htrace (a j)) hε

end
end
end QuantumMachineLearning.Papers.InformationBounds21
