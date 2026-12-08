module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetChannel
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CoherentRegister

set_option autoImplicit false
set_option warningAsError true

/-!
# Entanglement and noncommutation of the actual active reset channel

On a control superposition and a target in its initial zero state the
successful channel has only one nonzero Kraus output. It maps the input
to a pure entangled state. Swapping the control rotation and this channel
changes the target Z readout on the same preparation.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Matrix
open scoped Classical

/-- First upload on a control in zero, with the target still in zero. -/
@[expose] public noncomputable def pairInput (b : ℝ) : Bool × Bool → ℂ :=
  fun i => if i.2 then 0 else yMatrix b i.1 false

/-- The copied computational amplitudes lie on the diagonal of the two-bit
table of coefficients. -/
@[expose] public noncomputable def copiedKet (b : ℝ) : Bool × Bool → ℂ :=
  fun i => if i.1=i.2 then yMatrix b i.1 false else 0

/-- The actual two Kraus operations send the same input to the stated pure
output and zero. No postselection is needed. -/
public theorem reset_outputs (b : ℝ) :
    (resetKraus false).mulVec (pairInput b) = copiedKet b ∧
      (resetKraus true).mulVec (pairInput b) = 0 := by
  constructor <;> funext ⟨a,c⟩ <;> cases a <;> cases c <;>
    simp [resetKraus,pairInput,copiedKet,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

/-- At angle π/2 the nonzero output cannot be a tensor product of any pair
of single-qubit vectors: its two diagonal amplitudes are nonzero and both
off-diagonal amplitudes vanish. -/
public theorem copiedKet_entangled :
    ¬ ∃ a b : Bool → ℂ, ∀ i j, copiedKet (Real.pi/2) (i,j) = a i*b j := by
  rintro ⟨a,b,h⟩
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  simp [copiedKet,yMatrix,show Real.pi/2/2=Real.pi/4 by ring] at h00 h11
  change 0 = a false*b true at h01
  change 0 = a true*b false at h10
  have det : a false*b false*(a true*b true) = a false*b true*(a true*b false) := by ring
  rw [← h00,← h11,← h01,← h10] at det
  norm_num at det

/-- A control rotation after a certain write leaves the target at zero on
the zero input. A control rotation before the write changes the target
readout from one to cos b. -/
public theorem zero_target_gateorder :
    ((∑ i : Bool × Bool, star (pairInput (Real.pi/2) i) *
        ((wireZ true).mulVec (pairInput (Real.pi/2)) i))).re = 1 ∧
      ((∑ i : Bool × Bool, star (copiedKet (Real.pi/2) i) *
        ((wireZ true).mulVec (copiedKet (Real.pi/2)) i))).re = 0 := by
  have starTwo : (starRingEnd ℂ) 2 = 2 := map_ofNat _ _
  constructor
  · norm_num [pairInput,yMatrix,wireZ,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      show Real.pi/2/2=Real.pi/4 by ring,Complex.mul_re,Complex.mul_im,starTwo]
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
  · norm_num [copiedKet,yMatrix,wireZ,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      show Real.pi/2/2=Real.pi/4 by ring]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
