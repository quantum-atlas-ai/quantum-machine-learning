module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Hard states for the two PCA prediction tasks

Appendix E.1.a of arXiv:2112.00778v1 places the hidden pure state in one
block of the first qubit and the maximally mixed state in the other.
Interchanging the blocks changes the sign of the near-term PCA statistic.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

variable {d : ℕ}

/-- The first-qubit Z observable in block order. -/
def pcaFirstZ (d : ℕ) : Matrix (Fin d × Bool) (Fin d × Bool) ℂ :=
  blockDiagonal fun b => if b then -(1 : Matrix (Fin d) (Fin d) ℂ) else 1

/-- One scaled block of the hard PCA state. -/
def hardPcaBlock (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ) (i : Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (if i = b then P else (d : ℂ)⁻¹ • 1)

/-- The two trace-one block states in (E1) and (E2). The principal block
contains the supplied rank-one projection, and the other block is flat. -/
def hardPcaState (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Bool) (Fin d × Bool) ℂ :=
  blockDiagonal (hardPcaBlock b P)

/-- The source states have unit trace in either ordering of the two blocks. -/
theorem hardPcaState_trace (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d)
    (htr : P.trace = 1) : (hardPcaState b P).trace = 1 := by
  have hc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  cases b <;> norm_num [hardPcaState, hardPcaBlock, trace_blockDiagonal, trace_smul, trace_one,
    htr, smul_eq_mul, hc]

/-- The states in (E1) and (E2) are positive even when the source matrix is
given as a positive projector instead of by a state vector. -/
theorem hardPcaState_pos (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : P.PosSemidef) : (hardPcaState b P).PosSemidef := by
  have hd : 0 ≤ (d : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hb (i : Bool) : (hardPcaBlock b P i).PosSemidef := by
    unfold hardPcaBlock
    apply Matrix.PosSemidef.smul _ (by norm_num [Complex.nonneg_iff])
    split
    · exact hP
    · exact Matrix.PosSemidef.one.smul hd
  let R (i : Bool) := CFC.sqrt (hardPcaBlock b P i)
  have hR (i : Bool) : (R i)ᴴ * R i = hardPcaBlock b P i := by
    have hherm : (R i)ᴴ = R i :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (hardPcaBlock b P i))).isHermitian.eq
    rw [hherm]
    exact CFC.sqrt_mul_sqrt_self _ (hb i).nonneg
  have h := posSemidef_conjTranspose_mul_self (blockDiagonal R)
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul] at h
  change (blockDiagonal (fun i => (R i)ᴴ * R i)).PosSemidef at h
  rw [show (fun i => (R i)ᴴ * R i) = hardPcaBlock b P from funext hR] at h
  exact h

private theorem trace_pca_blocks (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ)
    (hd : 0 < d) (hid : P * P = P) (htr : P.trace = 1) :
    (trace (hardPcaState b P * hardPcaState b P)).re = (1 + (d : ℝ)⁻¹) / 4 ∧
    (trace (pcaFirstZ d * (hardPcaState b P * hardPcaState b P))).re =
      (if b then -1 else 1) * (1 - (d : ℝ)⁻¹) / 4 := by
  have hreal : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  cases b <;> constructor <;>
    norm_num [hardPcaState, pcaFirstZ, ← blockDiagonal_mul, trace_blockDiagonal,
      hardPcaBlock, trace_smul, trace_neg, Matrix.smul_mul, Matrix.mul_smul, hid, htr,
      smul_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re] <;>
    field_simp [hreal] <;> ring

/-- The hard hypotheses have opposite normalized two-copy Z predictions,
equal in magnitude to (d - 1) / (d + 1) on a tail register of dimension d.
For Appendix E.1.a, d = 2^(n - 1). -/
theorem hardPcaState_squared_prediction (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ)
    (hd : 0 < d) (hid : P * P = P) (htr : P.trace = 1) :
    let ρ := hardPcaState b P
    (trace (pcaFirstZ d * (ρ * ρ))).re / (trace (ρ * ρ)).re =
      (if b then -1 else 1) * ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  have h' : (0 : ℝ) < 1 + (d : ℝ)⁻¹ := by positivity
  have h'' : 0 < (d : ℝ) + 1 := by positivity
  obtain ⟨hdenom, hnum⟩ := trace_pca_blocks b P hd hid htr
  dsimp only
  rw [hnum, hdenom]
  field_simp [h.ne', h'.ne', h''.ne']

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
