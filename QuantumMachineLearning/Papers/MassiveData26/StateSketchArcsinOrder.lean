module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchArcsinQSVT
public import Qatlib.Concepts.RiskEstimation.PolyReadout.PolyDepthConvergenceRateQuan

/-!
# Choosing the counted inverse-sine response accuracy

A finite order chosen from the geometric error bound in D.25 produces a
counted QSVT circuit whose signed half-angle diagonal has the requested
operator-norm error.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.RiskEstimation.PolyReadout
open scoped Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- The exponent required by the geometric inverse-sine error envelope. -/
def stateSketchArcsinRealOrder (ε : ℝ) : ℝ :=
  Real.log (stateSketchArcsinApproxFactor / ε) / (-Real.log (Real.sin 1 ^ 2))

private theorem stateSketchArcsinFactor_pos : 0 < stateSketchArcsinApproxFactor := by
  unfold stateSketchArcsinApproxFactor
  have hc : 0 < Real.cos ((Real.pi / 2 + 1) / 2) := by
    have hp := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

private theorem stateSketchSinOne_lt_one : Real.sin 1 < 1 := by
  have hp := Real.pi_gt_three
  have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (x := 1) (y := Real.pi / 2) (by linarith) le_rfl (by linarith)
  rwa [Real.sin_pi_div_two] at h

/-- A phase table chosen using the error tolerance alone has the
logarithmic length bound for every admissible sine encoding. -/
theorem stateSketchArcsin_counted_accuracy_uniform {ε : ℝ}
    (hε : 0 < ε) (hεC : ε ≤ stateSketchArcsinApproxFactor) :
    let u := ⌈stateSketchArcsinRealOrder ε⌉₊
    ∃ Φ : List ℝ,
      Φ.length = 2 * u + 1 ∧
      (Φ.length : ℝ) < 2 * stateSketchArcsinRealOrder ε + 3 ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) = (2 * u + 1, 2 * u, 2 * (u + 1), 2 * u + 1) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ),
        (∀ i, |a i| ≤ 1) →
        ProjectedUnitaryEncoding
          (diagonal fun i => (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ))
          (sourceRealWord (select (stateSketchSineSelection a))
            (rangeProjector stateSketchSineRightFrame) (rangeProjector stateSketchSineLeftFrame) Φ)
          (sourceAverageClean stateSketchSineLeftFrame) (sourceAverageClean stateSketchSineRightFrame) ∧
        ‖(diagonal fun i => (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ)) -
          (1 / 2 : ℂ) • diagonal fun i => (a i : ℂ)‖ ≤ ε := by
  let C := stateSketchArcsinApproxFactor
  let s := Real.sin 1
  let q := s ^ 2
  let θ := stateSketchArcsinRealOrder ε
  let u := ⌈θ⌉₊
  have hC : 0 < C := stateSketchArcsinFactor_pos
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hs1 : s < 1 := stateSketchSinOne_lt_one
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; nlinarith [mul_pos hs (sub_pos.mpr hs1)]
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  have hθ : 0 ≤ θ := by
    change 0 ≤ Real.log (C / ε) / (-Real.log q)
    have hratio : 1 ≤ C / ε := by exact (le_div_iff₀ hε).2 (by simpa using hεC)
    exact div_nonneg (Real.log_nonneg hratio) hlog.le
  have hqpow : q ^ u ≤ ε / C := by
    apply (Real.log_le_log_iff (pow_pos hq u) (div_pos hε hC)).1
    rw [Real.log_pow, Real.log_div hε.ne' hC.ne']
    have hceil : θ ≤ (u : ℝ) := Nat.le_ceil θ
    have hθdef : Real.log (C / ε) / (-Real.log q) ≤ (u : ℝ) := hceil
    have hstep := (div_le_iff₀ hlog).1 hθdef
    rw [Real.log_div hC.ne' hε.ne'] at hstep
    linarith
  have htail : riskArcsinTail u ≤ 1 := by
    have h := riskArcsinTail_le_zero_order u
    linarith [Real.pi_lt_four]
  have he : C * (riskArcsinTail u * s ^ (2 * u + 3)) ≤ ε := by
    calc
      C * (riskArcsinTail u * s ^ (2 * u + 3)) ≤ C * s ^ (2 * u + 3) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) htail) hC.le
      _ = C * (q ^ u * s ^ 3) := by
        rw [pow_add, pow_mul]
      _ ≤ C * q ^ u :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hs.le hs1.le)) hC.le
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hqpow hC.le
      _ = ε := mul_div_cancel₀ _ hC.ne'
  obtain ⟨Φ, hlen, hcounts, hphase⟩ := stateSketchArcsin_realQSVT_uniform u
  refine ⟨Φ, hlen, ?_, hcounts, ?_⟩
  · rw [hlen]
    push_cast
    linarith [Nat.ceil_lt_add_one hθ]
  intro I _ _ a ha
  obtain ⟨henc, herr⟩ := hphase a ha
  exact ⟨henc, herr.trans he⟩

/-- The chosen natural order makes the matrix approximation error at most the target accuracy,
with an explicit logarithmic bound on the length of the data-query word. -/
theorem stateSketchArcsin_counted_accuracy {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (ha : ∀ i, |a i| ≤ 1) {ε : ℝ}
    (hε : 0 < ε) (hεC : ε ≤ stateSketchArcsinApproxFactor) :
    let u := ⌈stateSketchArcsinRealOrder ε⌉₊
    ∃ Φ : List ℝ,
      Φ.length = 2 * u + 1 ∧
      (Φ.length : ℝ) < 2 * stateSketchArcsinRealOrder ε + 3 ∧
      ProjectedUnitaryEncoding
        (diagonal fun i => (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ))
        (sourceRealWord (select (stateSketchSineSelection a))
          (rangeProjector stateSketchSineRightFrame) (rangeProjector stateSketchSineLeftFrame) Φ)
        (sourceAverageClean stateSketchSineLeftFrame) (sourceAverageClean stateSketchSineRightFrame) ∧
      ‖(diagonal fun i => (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ)) -
        (1 / 2 : ℂ) • diagonal (fun i => (a i : ℂ))‖ ≤ ε ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) = (2 * u + 1, 2 * u, 2 * (u + 1), 2 * u + 1) := by
  obtain ⟨Φ, hlen, hbound, hcounts, hphase⟩ := stateSketchArcsin_counted_accuracy_uniform hε hεC
  obtain ⟨henc, herr⟩ := hphase a ha
  exact ⟨Φ, hlen, hbound, henc, herr, hcounts⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
