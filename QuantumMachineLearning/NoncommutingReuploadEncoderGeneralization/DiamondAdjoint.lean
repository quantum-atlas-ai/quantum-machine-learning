module

public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.RankOneTraceNormBound
public import Qatlib.Concepts.SketchSpectral.MatrixFunctions.HermitianRankLogStability
public import Qatlib.Concepts.RawChannelWord.CptpWordBound.RawChannelWord
public import QuantumInfo.Channels.Dual

set_option autoImplicit false
set_option warningAsError true

/-!
# Amplified Heisenberg perturbations from the physical diamond norm

A trace-norm estimate on the Schrödinger map controls every complex matrix
coefficient of its actual dual. Rank-one inputs suffice to recover the full
operator norm, including non-Hermitian Fourier coefficients on spectator wires.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Matrix
open scoped Classical Matrix.Norms.L2Operator ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.SketchSpectral.MatrixFunctions.RankLogStability.Analysis
open Qatlib.Concepts.MixedFidelity.FidelityMetric

/-- Duality against unit rank-one matrices transfers a full induced
trace-norm estimate to the physical Heisenberg adjoint. -/
public theorem dual_norm_of_trace_bound {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (T : MatrixMap I J ℂ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, (T x).traceNorm ≤ δ*x.traceNorm) (o : Matrix J J ℂ) :
    ‖T.dual o‖ ≤ δ * ‖o‖ := by
  apply l2_opNorm_le_of_inner_le _ (mul_nonneg hd (norm_nonneg _))
  intro u v hu hv
  let x : Matrix I I ℂ := vecMulVec v (star (u : I → ℂ))
  have unitSq (z : EuclideanSpace ℂ I) (hz : ‖z‖ = 1) : ∑ i, Complex.normSq (z i) = 1 := by
    simpa only [Complex.sq_norm, hz, one_pow] using (EuclideanSpace.norm_sq_eq z).symm
  have hx : x.traceNorm ≤ 1 := by
    simpa only [unitSq u hu, unitSq v hv, mul_one, Real.sqrt_one] using
      traceNorm_rankOne_le (v : I → ℂ) (u : I → ℂ)
  have heq : inner ℂ u ((T.dual o).toEuclideanLin v) = ((T.dual o)*x).trace := by
    rw [show (T.dual o)*x = vecMulVec ((T.dual o).mulVec v) (star (u : I → ℂ)) from
      Matrix.mul_vecMulVec .., Matrix.trace_vecMulVec, PiLp.inner_apply]
    rfl
  rw [heq, Matrix.trace_mul_comm, ← MatrixMap.Dual.trace_eq]
  calc
    _ ≤ (T x * o).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ (T x).traceNorm * ‖o‖ := Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ δ * ‖o‖ := mul_le_mul_of_nonneg_right
      ((h x).trans ((mul_le_mul_of_nonneg_left hx hd).trans_eq (mul_one _))) (norm_nonneg _)

/-- A bound on the full diamond norm of a gate difference controls the
actual adjoint of its extension by any finite spectator register. -/
public theorem amplified_dual_norm {D E : ℕ} (T : Operator D →ₗ[ℂ] Operator E)
    {δ : ℝ} (hd : 0 ≤ δ) (h : finiteDiamondNorm T ≤ ENNReal.ofReal δ) (r : ℕ)
    (o : Matrix (Fin E × Fin r) (Fin E × Fin r) ℂ) :
    ‖(MatrixMap.kron T (LinearMap.id : MatrixMap (Fin r) (Fin r) ℂ)).dual o‖ ≤ δ * ‖o‖ := by
  apply dual_norm_of_trace_bound _ hd
  intro x
  rw [← tensorLeft_eq_physlib]
  exact ((finiteDiamondNorm_le_iff_uniform D E T δ hd).mp h) r x

/-- The exact amplified Heisenberg action of a normalized CP/TP reference
channel is contractive even on complex, non-self-adjoint Fourier terms. -/
public theorem channel_dual_contract {D E : ℕ}
    (P : Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel D E) (r : ℕ)
    (o : Matrix (Fin E × Fin r) (Fin E × Fin r) ℂ) :
    ‖(MatrixMap.kron P.map (LinearMap.id : MatrixMap (Fin r) (Fin r) ℂ)).dual o‖ ≤ ‖o‖ := by
  have h := (Qatlib.Concepts.RawChannelWord.CptpWordBound.g1 D E P).2.1
  simpa using amplified_dual_norm P.map (δ := 1) (by norm_num) (by simpa using h) r o

/-- Subtraction is on the two physical adjoints themselves. The diamond
budget of the Schrödinger difference controls the whole amplified readout. -/
public theorem channel_dual_difference {D E : ℕ} (T P : Operator D →ₗ[ℂ] Operator E)
    {δ : ℝ} (hd : 0 ≤ δ) (h : finiteDiamondNorm (T-P) ≤ ENNReal.ofReal δ) (r : ℕ)
    (o : Matrix (Fin E × Fin r) (Fin E × Fin r) ℂ) :
    let ref := (LinearMap.id : MatrixMap (Fin r) (Fin r) ℂ)
    ‖(MatrixMap.kron T ref).dual o - (MatrixMap.kron P ref).dual o‖ ≤ δ * ‖o‖ := by
  intro ref
  have heq : (MatrixMap.kron T ref).dual o - (MatrixMap.kron P ref).dual o =
      (MatrixMap.kron (T-P) ref).dual o := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro x
    rw [mul_sub,Matrix.trace_sub, ← MatrixMap.Dual.trace_eq, ← MatrixMap.Dual.trace_eq,
      ← MatrixMap.Dual.trace_eq]
    simp only [ref,← tensorLeft_eq_physlib,diamond_tensorLeft_map_sub,sub_mul,Matrix.trace_sub]
  rw [heq]
  exact amplified_dual_norm _ hd h r o

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
