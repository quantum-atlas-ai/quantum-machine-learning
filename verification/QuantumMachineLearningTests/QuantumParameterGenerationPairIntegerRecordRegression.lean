import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Qatlib.QuantumParameterGeneration

-- Both inverse directions are universal and use the explicit arithmetic layout.
example (b : ℕ) (z : BitVec (6*b+2)) :
    (pairIntegerRecordEquiv b).symm (pairIntegerRecordEquiv b z) = z :=
  pairIntegerRecordEquiv_left_inv b z

example (b : ℕ) (x : (Fin b → ((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) ×
    (Bool × Bool)) :
    pairIntegerRecordEquiv b ((pairIntegerRecordEquiv b).symm x) = x :=
  pairIntegerRecordEquiv_right_inv b x

example (b : ℕ) (i : Fin b) (k : Fin 2) (t : Fin 3) :
    (pairIntegerPosition b (.inl ((i,k),t))).val =
      3*(2*b-1-(2*i.val+k.val))+t.val :=
  pairIntegerPosition_local b i k t

-- Bounded natural slots retain the actual value, rather than choosing a numbering.
example (b : ℕ) (z : PairIntegerRecord b) :
    (pairIntegerSlotEquiv b).symm (pairIntegerRecordEquiv b z) = z.toFin := by
  simp [pairIntegerSlotEquiv]

-- Integer 40 has first high-free and first pivot set; they cancel in parity.
example :
    ((pairIntegerRecordEquiv 1 (40#8)).1 0).1 = ((true,false),true) := rfl

example :
    (pairIntegerDecodeEquiv 1 (40#8)).1 0 = (false,false) := rfl

-- The top global bit flips both informative parities.
example :
    (pairIntegerRecordEquiv 1 (128#8)).2 = (false,true) ∧
      (pairIntegerDecodeEquiv 1 (128#8)).1 0 = (true,true) := by
  constructor <;> rfl

-- The least significant pivot belongs to the second cell of the last block.
example :
    (pairIntegerDecodeEquiv 1 (1#8)).1 0 = (false,true) := rfl

example :
    (pairIntegerDecodeEquiv 2 (1#14)).1 0 = (false,false) ∧
      (pairIntegerDecodeEquiv 2 (1#14)).1 1 = (false,true) := by
  constructor <;> rfl

-- In two blocks, bit 11 is the high free bit of the first cell.
example :
    (pairIntegerDecodeEquiv 2 (2048#14)).1 0 = (true,false) ∧
      (pairIntegerDecodeEquiv 2 (2048#14)).1 1 = (false,false) := by
  constructor <;> rfl

example :
    (pairIntegerDecodeEquiv 2 (4096#14)).1 0 = (true,true) ∧
      (pairIntegerDecodeEquiv 2 (4096#14)).1 1 = (true,true) := by
  constructor <;> rfl

example :
    pairIntegerCellBase 2 0 0 = 9 ∧ pairIntegerCellBase 2 1 1 = 0 := by
  constructor <;> rfl

-- The encoder reproduces a literal integer, including its retained free bits.
example :
    ((pairIntegerRecordEquiv 1).symm
      ((fun _ => (((true,false),true),((false,false),false))), (false,false))).toNat = 40 := by
  decide

-- Production widths fit strictly inside 64 bits; this is not a slot enumeration.
example (b : ℕ) (hb : b ≤ 10) (z : BitVec (6*b+2)) :
    z.toNat < 2^64 ∧ (z.setWidth 64).toNat = z.toNat :=
  ⟨pairIntegerRecord_toNat_lt64 b hb z, pairIntegerRecord_zeroExtend64 b hb z⟩

example (z : BitVec 62) : z.toNat < 2^64 :=
  pairIntegerRecord_toNat_lt64 10 (by decide) z

example : Fintype.card (PairIntegerRecord 1) = 256 := by
  norm_num [pairIntegerRecord_card]

-- Probability mass is on the integer alphabet, not only four informative cells.
example :
    pairIntegerProbability (fun _ : Fin 1 => (1/4:ℝ))
      (fun _ => (1/4:ℝ)) (fun _ => (1/4:ℝ)) (0#8) = (7/1024:ℝ) := by
  norm_num [pairIntegerProbability_formula, pairProductWeight, pairSpinWeight,
    kernelSpin, pairIntegerParity, pairIntegerCellBase]

example :
    pairIntegerProbability (fun _ : Fin 2 => (1/4:ℝ))
      (fun _ => (1/4:ℝ)) (fun _ => (1/4:ℝ)) (0#14) = (49/262144:ℝ) := by
  norm_num [pairIntegerProbability_formula, pairProductWeight, pairSpinWeight,
    kernelSpin, pairIntegerParity, pairIntegerCellBase, Fin.prod_univ_succ]

-- A legal zero-mass integer slot is retained.
example :
    pairIntegerProbability (fun _ : Fin 1 => (1/2:ℝ))
      (fun _ => (1/2:ℝ)) (fun _ => (0:ℝ)) (128#8) = 0 := by
  rw [pairIntegerProbability_formula]
  simp only [pairProductWeight, Fin.prod_univ_one]
  rw [show pairIntegerParity (128#8) (0 : Fin 1) 0 = true by rfl,
    show pairIntegerParity (128#8) (0 : Fin 1) 1 = true by rfl]
  norm_num [pairSpinWeight, kernelSpin]

example :
    (∀ z : BitVec 8, 0 ≤ pairIntegerProbability
      (fun _ : Fin 1 => (1/2:ℝ)) (fun _ => (1/2:ℝ)) (fun _ => 0) z) ∧
      (∑ z : BitVec 8, pairIntegerProbability
        (fun _ : Fin 1 => (1/2:ℝ)) (fun _ => (1/2:ℝ)) (fun _ => 0) z) = 1 := by
  exact pairIntegerProbability_is_law (blocks := 1)
    (fun _ => 1/2) (fun _ => 1/2) (fun _ => 0)
    (by intro i; norm_num [pairSpinAdmissible])

example (b : ℕ) (a c d : Fin b → ℝ) (z : BitVec (6*b+2)) :
    pairIntegerProbability a c d z =
      pairParityProbability a c d (pairIntegerRecordEquiv b z) :=
  pairIntegerProbability_eq_parity a c d z

-- The literal error sum includes every one of the 16,384 original two-block slots.
example (a b c u v w : Fin 2 → ℝ) :
    (∑ z : BitVec 14,
      (pairIntegerProbability a b c z-pairIntegerProbability u v w z)^2) =
      pairKernelContrast a b c u v w / 16384 := by
  simpa only [show (2:ℝ)^(6*2+2) = 16384 by norm_num] using
    pairIntegerProbability_sq_dist a b c u v w

example (a b c u v w : Fin 1 → ℝ) :
    Real.sqrt ((∑ z : BitVec 8,
      (pairIntegerProbability a b c z-pairIntegerProbability u v w z)^2) / 256) =
      Real.sqrt (pairKernelContrast a b c u v w / 65536) := by
  simpa only [show (2:ℝ)^(6*1+2) = 256 by norm_num,
    show (256:ℝ)^2 = 65536 by norm_num] using
      pairIntegerProbability_rms_kernel a b c u v w

#print axioms pairIntegerPosition
#print axioms pairIntegerRecordEquiv
#print axioms pairIntegerParity_eq_decode
#print axioms pairIntegerRecord_zeroExtend64
#print axioms pairIntegerProbability_is_law
#print axioms pairIntegerProbability_sq_dist
#print axioms pairIntegerProbability_rms_kernel

end Qatlib.QuantumParameterGeneration
