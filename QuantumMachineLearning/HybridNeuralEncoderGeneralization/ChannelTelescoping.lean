module

public import Qatlib.Concepts.ReferenceError.DensityToRaw.ChannelTraceContraction
public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
public import Qatlib.Papers.SymmetryAdv10.MainResults.NormInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# CPTP slot replacement on encoded density operators

Local errors are certified by the diamond norm, including reference systems.
A computation uses the ordered channel list, preserves trace-one positivity,
and converts its output trace-norm estimate into a scalar readout estimate.

-/

open scoped BigOperators Matrix.Norms.L2Operator ENNReal ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- Run the channels of a fixed circuit in their stated order. -/
@[expose] public noncomputable def runChannelCircuit {D : ℕ}
    (circuit : List (QuantumChannel D D)) (ρ : Operator D) : Operator D :=
  circuit.foldl (fun state channel => channel.map state) ρ

/-- Two density operators remain no further apart in trace norm after one common slot. -/
public theorem common_slot_contracts {D : ℕ} (T : QuantumChannel D D) {ρ σ : Operator D}
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (T.map ρ - T.map σ).traceNorm ≤ (ρ - σ).traceNorm := by
  rw [← map_sub]
  exact channel_hermitian_trace_contraction T (hρ.1.isHermitian.sub hσ.1.isHermitian)

/-- A joint PSD input of trace one, even if entangled, spends at most its declared
local diamond-norm error under changed amplified channels. -/
public theorem amplified_slot_error {d r : ℕ} (T S : QuantumChannel d d) (ε : ℝ)
    (he : 0 ≤ ε) (h : finiteDiamondNorm (T.map - S.map) ≤ ENNReal.ofReal ε)
    (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (tensorLeft T.map ρ - tensorLeft S.map ρ).traceNorm ≤ ε := by
  have hnorm : ρ.traceNorm = 1 := by
    have htrace := hρ.traceNorm_eq_trace.trans ht
    simpa using congrArg Complex.re htrace
  have hbound := (finiteDiamondNorm_le_iff_uniform d d (T.map - S.map) ε he).mp h r ρ
  rw [diamond_tensorLeft_map_sub, hnorm, mul_one] at hbound
  exact hbound

/-- A pair of concrete CPTP slots with a certified one-step loss in trace norm. -/
public structure PairedSlot (D : ℕ) where
  original : QuantumChannel D D
  replacement : QuantumChannel D D
  error : ℝ
  bound : ∀ ρ : Operator D, IsDensityOperator ρ →
    (original.map ρ - replacement.map ρ).traceNorm ≤ error

/-- A local diamond-norm certificate supplies the global slot error when the concrete
slots act by amplification and wire relabeling. -/
@[expose] public noncomputable def PairedSlot.ofAmplification {D d r : ℕ}
    (e : Fin D ≃ Fin d × Fin r) (T S : QuantumChannel d d)
    (original replacement : QuantumChannel D D) (ε : ℝ)
    (he : 0 ≤ ε) (h : finiteDiamondNorm (T.map - S.map) ≤ ENNReal.ofReal ε)
    (hT : ∀ ρ : Operator D, Matrix.reindex e e (original.map ρ) =
      tensorLeft T.map (Matrix.reindex e e ρ))
    (hS : ∀ ρ : Operator D, Matrix.reindex e e (replacement.map ρ) =
      tensorLeft S.map (Matrix.reindex e e ρ)) : PairedSlot D where
  original := original
  replacement := replacement
  error := ε
  bound ρ hρ := by
    have hpos : (Matrix.reindex e e ρ).PosSemidef := hρ.1.submatrix e.symm
    have htrace : (Matrix.reindex e e ρ).trace = 1 := by
      rw [← hρ.2]
      exact e.symm.sum_comp (fun i => ρ i i)
    rw [← diamond_traceNorm_reindex e]
    change (Matrix.reindex e e (original.map ρ) -
      Matrix.reindex e e (replacement.map ρ)).traceNorm ≤ ε
    rw [hT, hS]
    exact amplified_slot_error T S ε he h _ hpos htrace

/-- The two circuits on actual density inputs differ by at most the initial distance
plus the sum of certified slot errors. -/
public theorem runChannelCircuit_traceNorm_le {D : ℕ} (slots : List (PairedSlot D))
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (runChannelCircuit (slots.map PairedSlot.original) ρ -
      runChannelCircuit (slots.map PairedSlot.replacement) σ).traceNorm ≤
      (ρ - σ).traceNorm + (slots.map PairedSlot.error).sum := by
  induction slots generalizing ρ σ with
  | nil => simp [runChannelCircuit]
  | cons T slots ih =>
    have hstep :
        (T.original.map ρ - T.replacement.map σ).traceNorm ≤ (ρ - σ).traceNorm + T.error := by
      calc
        _ = ((T.original.map ρ - T.original.map σ) +
            (T.original.map σ - T.replacement.map σ)).traceNorm :=
          congrArg Matrix.traceNorm (by abel)
        _ ≤ _ := (Matrix.traceNorm_add_le _ _).trans
          (add_le_add (common_slot_contracts T.original hρ hσ) (T.bound σ hσ))
    change (runChannelCircuit (slots.map PairedSlot.original) (T.original.map ρ) -
      runChannelCircuit (slots.map PairedSlot.replacement) (T.replacement.map σ)).traceNorm ≤
      (ρ - σ).traceNorm + (T.error + (slots.map PairedSlot.error).sum)
    have ht := ih (T.original.map ρ) (T.replacement.map σ)
      (T.original.preservesDensity hρ) (T.replacement.preservesDensity hσ)
    linarith

/-- The actual expectation of a fixed norm-one observable is stable under
CPTP slot replacement and the stated initial trace-norm input error. -/
public theorem runChannelCircuit_readout_le {D : ℕ} (slots : List (PairedSlot D))
    (ρ σ M : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) (hM : ‖M‖ ≤ 1) :
    |(M * runChannelCircuit (slots.map PairedSlot.original) ρ).trace.re -
      (M * runChannelCircuit (slots.map PairedSlot.replacement) σ).trace.re| ≤
      (ρ - σ).traceNorm + (slots.map PairedSlot.error).sum := by
  let A := runChannelCircuit (slots.map PairedSlot.original) ρ
  let B := runChannelCircuit (slots.map PairedSlot.replacement) σ
  have h : (M * A).trace.re - (M * B).trace.re = (M * (A - B)).trace.re := by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
  change |(M * A).trace.re - (M * B).trace.re| ≤ _
  rw [h]
  calc
    _ ≤ ‖(M * (A - B)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖M‖ * (A - B).traceNorm :=
      Qatlib.Papers.SymmetryAdv10.MainResults.NormInequality.abs_trace_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * (A - B).traceNorm :=
      mul_le_mul_of_nonneg_right hM (Matrix.traceNorm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact runChannelCircuit_traceNorm_le slots ρ σ hρ hσ

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
