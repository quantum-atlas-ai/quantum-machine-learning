import QuantumMachineLearning.ThermalSamplingAdvantage.ConditionalState
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

/-! # Full finite CQ matrices for the original endpoint record

Construct the actual block-diagonal density, prove its positivity/trace and
identify its matrix trace norm with (78)'s explicit block sum. The final
conditional-state consumer takes a full matrix error input. This does not
prove the physical controller's error bound or the path/Gaussian theorems.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmOpenQuestion.ThermalSamplingAdvantage

open Matrix
open scoped BigOperators ComplexOrder

open MatrixOrder in
private theorem block_pos {R I : Type*} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] (M : R → Matrix I I ℂ)
    (hM : ∀ r, (M r).PosSemidef) : (Matrix.blockDiagonal M).PosSemidef := by
  let A := fun r => CFC.sqrt (M r)
  have hh (r : R) : (A r).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M r))).1
  have he : (Matrix.blockDiagonal A)ᴴ * Matrix.blockDiagonal A = Matrix.blockDiagonal M := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    congr 1
    funext r
    rw [hh r]
    exact CFC.sqrt_mul_sqrt_self (M r) (hM r).nonneg
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

open MatrixOrder in
private theorem block_traceNorm {R I : Type*} [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] (B : R → Matrix I I ℂ) :
    (Matrix.blockDiagonal B).traceNorm = ∑ r, (B r).traceNorm := by
  let S := fun r => CFC.sqrt ((B r)ᴴ * B r)
  have hs (r : R) : (S r).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : Matrix.blockDiagonal S * Matrix.blockDiagonal S =
      (Matrix.blockDiagonal B)ᴴ * Matrix.blockDiagonal B := by
    rw [← Matrix.blockDiagonal_mul, Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul]
    congr 1
    funext r
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self (B r)).nonneg
  have hroot := CFC.sqrt_unique he (block_pos S hs).nonneg
  unfold Matrix.traceNorm
  rw [hroot, Matrix.trace_blockDiagonal]
  simp [S]

/-- The full same-run endpoint/live-state density matrix. The quantum index
is the first factor and the classical endpoint is the second. -/
def cqMatrix {L N d : ℕ} (source : SourceCQ L N d) :
    Matrix (Fin d × EndpointLabel L N) (Fin d × EndpointLabel L N) ℂ :=
  Matrix.blockDiagonal fun r => (source.law.prob r : ℂ) • (source.state r).val

/-- Positivity comes from the actual source blocks, not a CQ legality field. -/
theorem cqMatrix_posSemidef {L N d : ℕ} (source : SourceCQ L N d) :
    (cqMatrix source).PosSemidef := by
  apply block_pos
  intro r
  exact (source.state r).property.1.smul (RCLike.ofReal_nonneg.mpr (source.law.nonneg r))

/-- The full matrix is normalized, from the explicit input law and densities. -/
theorem cqMatrix_trace {L N d : ℕ} (source : SourceCQ L N d) :
    Matrix.trace (cqMatrix source) = 1 := by
  unfold cqMatrix
  rw [Matrix.trace_blockDiagonal]
  have htr (r : EndpointLabel L N) :
      Matrix.trace ((source.law.prob r : ℂ) • (source.state r).val) =
        (source.law.prob r : ℂ) := by
    rw [Matrix.trace_smul, (source.state r).property.2]
    simp only [smul_eq_mul, mul_one]
  simp_rw [htr]
  exact_mod_cast source.law.sum_one

/-- The finite block error is EXACTLY the half trace norm of the actual full
CQ density difference. No block-norm identification is assumed. -/
theorem cqError_eq_matrix {L N d : ℕ} (ideal native : SourceCQ L N d) :
    cqError ideal native = (1 / 2 : ℝ) * (cqMatrix native - cqMatrix ideal).traceNorm := by
  unfold cqError cqMatrix
  rw [← Matrix.blockDiagonal_sub, block_traceNorm]
  rfl

/-- Same endpoint conditional-state accuracy from actual FULL matrix error.
The physical source must still establish this matrix error and ideal accuracy. -/
theorem full_matrix_budget_transfer {L N d : ℕ} (ideal native : SourceCQ L N d)
    (target : EndpointLabel L N → DensityOperator d) (epsilon delta : ℝ)
    (heps : 0 < epsilon) (heps_one : epsilon ≤ 1) (hdelta : 0 < delta)
    (hideal : badMass ideal target (epsilon / 2) ≤ delta / 4)
    (hmatrix : (1 / 2 : ℝ) * (cqMatrix native - cqMatrix ideal).traceNorm ≤
      delta * epsilon / 64) :
    badMass native target epsilon < delta := by
  apply exact_label_budget_transfer ideal native target epsilon delta heps heps_one hdelta hideal
  rw [cqError_eq_matrix]
  exact hmatrix

end QuantumAlgorithmOpenQuestion.ThermalSamplingAdvantage
