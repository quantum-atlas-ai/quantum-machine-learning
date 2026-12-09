module

public import QuantumMachineLearning.Papers.MassiveData26.ExactBlockCompletion
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFixedPointApplication

/-!
# Phase-sensitive exact target for state-sketch preparation

After fixed-point amplification, an exact reference unitary can map the
normalized input to the same prescribed phase of the normalized target.
The correction is used in the ideal channel analysis of equations (381)–(385)
of Zhao et al., arXiv:2604.07639v2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle)
open Qatlib.Concepts.NativeNumerics.LayeredMean (norm_controlOracle_sub)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

private def stateColumn {H : Type} (x : QState H) : Matrix H Unit ℂ :=
  Matrix.of fun i _ => x i

private theorem stateColumn_gram {H : Type} [Fintype H] (x : QState H) :
    (stateColumn x)ᴴ * stateColumn x = Inner x x • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  change (∑ i, (starRingEnd ℂ) (x i) * x i) = Inner x x * 1
  rw [mul_one, inner_apply]

private theorem stateColumn_norm {H : Type} [Fintype H] (x : QState H) :
    ‖stateColumn x‖ = ‖toEuclidean_fromVec x‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (stateColumn x)
  rw [stateColumn_gram, norm_smul, CStarRing.norm_one, mul_one, inner_self,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← norm_toEuclidean_fromVec_sq, ← pow_two] at h
  have hs := congrArg Real.sqrt h.symm
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
  exact hs

private theorem stateColumn_sub {H : Type} (x y : QState H) :
    stateColumn (x - y) = stateColumn x - stateColumn y := rfl

/-- A nearby reference prepares the target with its prescribed phase. The
constant four comes from the general isometry transport estimate. -/
theorem stateSketch_exact_target_unitary {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (W : Matrix H H ℂ) (hW : W ∈ Matrix.unitaryGroup H ℂ) {x y : QState H}
    (hx : Normalized x) (hy : Normalized y) {ε : ℝ}
    (hclose : ‖toEuclidean_fromVec y - toEuclidean_fromVec (W *ᵥ x)‖ ≤ ε) :
    ∃ P : Matrix H H ℂ, P ∈ Matrix.unitaryGroup H ℂ ∧ P *ᵥ x = y ∧
      ‖P - W‖ ≤ 4 * ε ∧ ‖Pᴴ - Wᴴ‖ ≤ 4 * ε ∧
      ‖controlOracle P - controlOracle W‖ ≤ 4 * ε ∧
      ‖controlOracle Pᴴ - controlOracle Wᴴ‖ ≤ 4 * ε := by
  let v := W *ᵥ x
  have hv : Normalized v := normalized_applyGate hW hx
  have hV : (stateColumn v)ᴴ * stateColumn v = 1 := by
    rw [stateColumn_gram, (normalized_iff_inner_self _).1 hv, one_smul]
  have hY : (stateColumn y)ᴴ * stateColumn y = 1 := by
    rw [stateColumn_gram, (normalized_iff_inner_self _).1 hy, one_smul]
  have hd : ‖stateColumn y - stateColumn v‖ ≤ ε := by
    rw [← stateColumn_sub, stateColumn_norm]
    exact hclose
  obtain ⟨R, hR₀, _, hRcol, hRdist⟩ := closeIsometry_transport hV hY hd
  have hR : R ∈ Matrix.unitaryGroup H ℂ := Matrix.mem_unitaryGroup_iff'.mpr hR₀
  have hdist : ‖R * W - W‖ ≤ 4 * ε := by
    rw [show R * W - W = (R - 1) * W by rw [Matrix.sub_mul, Matrix.one_mul]]
    have hn := norm_mul_le (R - 1) W
    rw [CStarRing.norm_of_mem_unitary hW, mul_one] at hn
    exact hn.trans hRdist
  have hdist' : ‖(R * W)ᴴ - Wᴴ‖ ≤ 4 * ε := by
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    exact hdist
  refine ⟨R * W, (Matrix.unitaryGroup H ℂ).mul_mem hR hW, ?_, hdist, hdist',
    (norm_controlOracle_sub _ _).trans hdist, (norm_controlOracle_sub _ _).trans hdist'⟩
  rw [← Matrix.mulVec_mulVec]
  funext i
  exact congrArg (fun M : Matrix H Unit ℂ => M i ()) hRcol

end
end
end QuantumMachineLearning.Papers.MassiveData26
