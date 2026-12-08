module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.KrausSupport
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.DiamondAdjoint

set_option autoImplicit false
set_option warningAsError true

/-!
# Physical channel norms on the full finite register

The Schrödinger map, its trace-dual, and the Heisenberg Kraus sum use the
same matrices. Consequently the complete-positivity contraction and the
perturbation estimate apply directly to the terms propagated by the circuit.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Matrix
open scoped Matrix.Norms.L2Operator Classical

variable {W : Type} [Fintype W] [DecidableEq W] {G : Finset W}

/-- The Schrödinger channel with precisely the declared local Kraus operators. -/
@[expose] public noncomputable def LocalKraus.channel (K : LocalKraus W G) :
    CPTPMap (W → Bool) (W → Bool) ℂ :=
  CPTPMap.of_kraus_CPTPMap K.kraus K.complete

/-- The very same operator used for support propagation is the trace-dual
of the complete positive physical evolution on the whole register. -/
public theorem LocalKraus.dual_eq (K : LocalKraus W G) (o : Matrix (W → Bool) (W → Bool) ℂ) :
    K.channel.map.dual o = K.pull o := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro x
  rw [← MatrixMap.Dual.trace_eq]
  change ((MatrixMap.of_kraus K.kraus K.kraus x)*o).trace = (x*K.pull o).trace
  simp only [MatrixMap.of_kraus,LinearMap.coe_sum,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_apply,Finset.sum_mul,LocalKraus.pull,Finset.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc (K.kraus i*x), Matrix.trace_mul_comm (K.kraus i*x),
    ← Matrix.mul_assoc,Matrix.trace_mul_comm _ x,Matrix.mul_assoc]

/-- Every unital Kraus adjoint is contractive on the full complex register. -/
public theorem LocalKraus.pull_norm (K : LocalKraus W G) (o : Matrix (W → Bool) (W → Bool) ℂ) :
    ‖K.pull o‖ ≤ ‖o‖ := by
  rw [← K.dual_eq]
  have h (x) : (K.channel.map x).traceNorm ≤ 1*x.traceNorm := by
    simpa using Qatlib.Concepts.RawChannelWord.CptpWordBound.cp_tp_raw_contraction
      K.channel.map K.channel.cp K.channel.TP x
  simpa using dual_norm_of_trace_bound K.channel.map (δ := 1) (by norm_num) h o

/-- A trace-norm certificate on the physical Schrödinger difference bounds
the two Heisenberg Kraus sums used for the support expansion. The uniform
certificate follows, for an amplified local map, from finiteDiamondNorm. -/
public theorem LocalKraus.difference_norm (K P : LocalKraus W G) {δ : ℝ} (hd : 0≤δ)
    (h : ∀ x, ((K.channel.map-P.channel.map) x).traceNorm ≤ δ*x.traceNorm)
    (o : Matrix (W → Bool) (W → Bool) ℂ) :
    ‖K.pull o-P.pull o‖ ≤ δ*‖o‖ := by
  have heq : K.pull o-P.pull o = (K.channel.map-P.channel.map).dual o := by
    rw [← K.dual_eq,← P.dual_eq]
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro x
    rw [mul_sub,Matrix.trace_sub,← MatrixMap.Dual.trace_eq,← MatrixMap.Dual.trace_eq,
      ← MatrixMap.Dual.trace_eq]
    simp [sub_mul]
  rw [heq]
  exact dual_norm_of_trace_bound _ hd h o

/-- Supplying the local gate matrix and an ordering that groups the gate
wires separately from the spectators charges the *local* diamond distance.
The only identification required is equality of the physical forward maps
in those bases; the adjoint and every operator-norm estimate are derived. -/
public theorem LocalKraus.local_diamond_difference (K P : LocalKraus W G) {D r : ℕ}
    (e : (W → Bool) ≃ (Fin D × Fin r))
    (T : Qatlib.Foundations.PureStateMath.Operator D →ₗ[ℂ] Qatlib.Foundations.PureStateMath.Operator D)
    {δ : ℝ} (hd : 0≤δ)
    (hδ : Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm T ≤ ENNReal.ofReal δ)
    (he : ∀ x, Matrix.reindex e e ((K.channel.map-P.channel.map) x) =
      Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft T (Matrix.reindex e e x))
    (o : Matrix (W → Bool) (W → Bool) ℂ) : ‖K.pull o-P.pull o‖ ≤ δ*‖o‖ := by
  apply K.difference_norm P hd
  intro x
  have h := ((Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm_le_iff_uniform
    D D T δ hd).mp hδ) r (Matrix.reindex e e x)
  rwa [← he,Qatlib.Concepts.SchattenDiamond.DiamondNorm.diamond_traceNorm_reindex,
    Qatlib.Concepts.SchattenDiamond.DiamondNorm.diamond_traceNorm_reindex] at h

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
