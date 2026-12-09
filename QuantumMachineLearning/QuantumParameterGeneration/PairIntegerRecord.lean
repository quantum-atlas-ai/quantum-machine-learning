module

public import Mathlib.Data.BitVec
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.FinEnum
public import QuantumMachineLearning.QuantumParameterGeneration.PairParityDecoder

/-!
# Integer words for the concrete full-record parity layout

The coordinate map is the actual little-endian layout: cells are appended in
increasing informative-bit order, each cell contains a pivot and two free bits,
and the two shared bits occupy the top positions. All equivalences below are
explicit arithmetic/bit constructions; cardinality does not choose a decoder.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

abbrev PairIntegerRecord (b : ℕ) := BitVec (6*b+2)
abbrev PairIntegerCoordinate (b : ℕ) := ((Fin b × Fin 2) × Fin 3) ⊕ Fin 2

/-- Local coordinates are (block, cell, offset); global coordinates are the last two bits. -/
def pairIntegerPosition (b : ℕ) : PairIntegerCoordinate b ≃ Fin (6*b+2) where
  toFun
    | .inl ((i,k),t) =>
      ⟨3*(2*b-1-(2*i.val+k.val))+t.val, by omega⟩
    | .inr g => ⟨6*b+g.val, by omega⟩
  invFun j :=
    if h : j.val < 6*b then
      .inl ((⟨(2*b-1-j.val/3)/2, by omega⟩,
        ⟨(2*b-1-j.val/3)%2, by omega⟩), ⟨j.val%3, by omega⟩)
    else .inr ⟨j.val-6*b, by omega⟩
  left_inv c := by
    rcases c with ⟨⟨i,k⟩,t⟩ | g
    · dsimp only
      rw [dif_pos (by omega)]
      congr 1
      apply Prod.ext
      · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      · apply Fin.ext
        dsimp
        omega
    · dsimp only
      rw [dif_neg (by omega)]
      congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv j := by
    dsimp only
    split_ifs with h
    · apply Fin.ext
      dsimp
      omega
    · apply Fin.ext
      dsimp
      omega

theorem pairIntegerPosition_local (b : ℕ) (i : Fin b) (k : Fin 2) (t : Fin 3) :
    (pairIntegerPosition b (.inl ((i,k),t))).val =
      3*(2*b-1-(2*i.val+k.val))+t.val := rfl

theorem pairIntegerPosition_global (b : ℕ) (g : Fin 2) :
    (pairIntegerPosition b (.inr g)).val = 6*b+g.val := rfl

/-- First free bit is offset 2, second free bit offset 1, pivot offset 0. -/
def pairIntegerRecordCoordinates (b : ℕ) :
    PairParityRecord (Fin b) ≃ (PairIntegerCoordinate b → Bool) where
  toFun x
    | .inl ((i,k),t) =>
      let c := if k.val = 0 then (x.1 i).1 else (x.1 i).2
      if t.val = 0 then c.2 else if t.val = 1 then c.1.2 else c.1.1
    | .inr g => if g.val = 0 then x.2.1 else x.2.2
  invFun f :=
    ((fun i => (((f (.inl ((i,0),2)), f (.inl ((i,0),1))), f (.inl ((i,0),0))),
      ((f (.inl ((i,1),2)), f (.inl ((i,1),1))), f (.inl ((i,1),0))))),
      (f (.inr 0), f (.inr 1)))
  left_inv x := by
    apply Prod.ext
    · funext i
      rfl
    · rfl
  right_inv f := by
    funext c
    rcases c with ⟨⟨i,k⟩,t⟩ | g
    · fin_cases k <;> fin_cases t <;> rfl
    · fin_cases g <;> rfl

/-- A little-endian list constructor supplies the inverse to reading every bit. -/
def pairIntegerWordBits (n : ℕ) : BitVec n ≃ (Fin n → Bool) where
  toFun z i := z.getLsbD i.val
  invFun f := (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)
  left_inv z := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi]
  right_inv f := by
    funext i
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp

/-- Explicit original integer word to all structured original record bits. -/
def pairIntegerRecordEquiv (b : ℕ) :
    PairIntegerRecord b ≃ PairParityRecord (Fin b) :=
  (pairIntegerWordBits (6*b+2)).trans
    (((Equiv.arrowCongr (pairIntegerPosition b) (Equiv.refl Bool)).symm).trans
      (pairIntegerRecordCoordinates b).symm)

/-- The same map on bounded natural integer slots. -/
def pairIntegerSlotEquiv (b : ℕ) :
    Fin (2^(6*b+2)) ≃ PairParityRecord (Fin b) :=
  (BitVec.equivFin.toEquiv.symm).trans (pairIntegerRecordEquiv b)

theorem pairIntegerRecordEquiv_left_inv (b : ℕ) (z : PairIntegerRecord b) :
    (pairIntegerRecordEquiv b).symm (pairIntegerRecordEquiv b z) = z :=
  (pairIntegerRecordEquiv b).symm_apply_apply z

theorem pairIntegerRecordEquiv_right_inv (b : ℕ) (x : PairParityRecord (Fin b)) :
    pairIntegerRecordEquiv b ((pairIntegerRecordEquiv b).symm x) = x :=
  (pairIntegerRecordEquiv b).apply_symm_apply x

theorem pairIntegerRecordEquiv_globals (b : ℕ) (z : PairIntegerRecord b) :
    (pairIntegerRecordEquiv b z).2 =
      (z.getLsbD (6*b), z.getLsbD (6*b+1)) := rfl

def pairIntegerCell {b : ℕ} (x : PairParityRecord (Fin b))
    (i : Fin b) (k : Fin 2) : PairParityTriple :=
  if k.val = 0 then (x.1 i).1 else (x.1 i).2

def pairIntegerCellBase (b : ℕ) (i : Fin b) (k : Fin 2) : ℕ :=
  3*(2*b-1-(2*i.val+k.val))

theorem pairIntegerRecordEquiv_cell (b : ℕ) (z : PairIntegerRecord b)
    (i : Fin b) (k : Fin 2) :
    pairIntegerCell (pairIntegerRecordEquiv b z) i k =
      ((z.getLsbD (pairIntegerCellBase b i k+2),
        z.getLsbD (pairIntegerCellBase b i k+1)),
        z.getLsbD (pairIntegerCellBase b i k)) := by
  fin_cases k <;> rfl

/-- This XOR order matches top ^ pivot ^ low-free ^ high-free in the integer auditor. -/
def pairIntegerParity {b : ℕ} (z : PairIntegerRecord b) (i : Fin b) (k : Fin 2) : Bool :=
  ((((z.getLsbD (6*b)) ^^ (z.getLsbD (6*b+1))) ^^
    (z.getLsbD (pairIntegerCellBase b i k))) ^^
    (z.getLsbD (pairIntegerCellBase b i k+1))) ^^
    (z.getLsbD (pairIntegerCellBase b i k+2))

theorem pairIntegerParity_eq_decode (b : ℕ) (z : PairIntegerRecord b)
    (i : Fin b) (k : Fin 2) :
    pairParityDecodeTriple (pairIntegerRecordEquiv b z).2
      (pairIntegerCell (pairIntegerRecordEquiv b z) i k) =
      pairIntegerParity z i k := by
  rw [pairIntegerRecordEquiv_globals, pairIntegerRecordEquiv_cell]
  simp [pairParityDecodeTriple, pairIntegerParity,
    Bool.xor_comm, Bool.xor_left_comm]

/-- Actual informative/nuisance recoding on the integer alphabet. -/
def pairIntegerDecodeEquiv (b : ℕ) :
    PairIntegerRecord b ≃ (Fin b → Bool × Bool) × PairParityNuisance (Fin b) :=
  (pairIntegerRecordEquiv b).trans (pairParityRecordEquiv (Fin b))

theorem pairIntegerDecodeEquiv_informative (b : ℕ) (z : PairIntegerRecord b)
    (i : Fin b) :
    (pairIntegerDecodeEquiv b z).1 i =
      (pairIntegerParity z i 0, pairIntegerParity z i 1) := by
  apply Prod.ext
  · exact pairIntegerParity_eq_decode b z i 0
  · exact pairIntegerParity_eq_decode b z i 1

theorem pairIntegerRecord_card (b : ℕ) :
    Fintype.card (PairIntegerRecord b) = 2^(6*b+2) := by
  rw [Fintype.card_congr (pairIntegerRecordEquiv b), pairParityRecord_card]
  simp

theorem pairIntegerRecord_width_le (b : ℕ) (hb : b ≤ 10) : 6*b+2 ≤ 62 := by omega

theorem pairIntegerRecord_toNat_lt64 (b : ℕ) (hb : b ≤ 10) (z : PairIntegerRecord b) :
    z.toNat < 2^64 :=
  lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right (by decide) (by omega))

theorem pairIntegerRecord_zeroExtend64 (b : ℕ) (hb : b ≤ 10) (z : PairIntegerRecord b) :
    (z.setWidth 64).toNat = z.toNat :=
  BitVec.toNat_setWidth_of_le (by omega)


/-- Original probability mass on the bounded integer word alphabet. -/
noncomputable def pairIntegerProbability {blocks : ℕ}
    (a b c : Fin blocks → ℝ) (z : PairIntegerRecord blocks) : ℝ :=
  pairRecordProb (pairIntegerDecodeEquiv blocks) a b c z

theorem pairIntegerProbability_eq_parity {blocks : ℕ}
    (a b c : Fin blocks → ℝ) (z : PairIntegerRecord blocks) :
    pairIntegerProbability a b c z =
      pairParityProbability a b c (pairIntegerRecordEquiv blocks z) := rfl

theorem pairIntegerProbability_formula {blocks : ℕ}
    (a b c : Fin blocks → ℝ) (z : PairIntegerRecord blocks) :
    pairIntegerProbability a b c z =
      pairProductWeight a b c (fun i => (pairIntegerParity z i 0,
        pairIntegerParity z i 1)) / (2:ℝ)^(6*blocks+2) := by
  unfold pairIntegerProbability pairRecordProb
  rw [pairParityRecordScale]
  simp only [Fintype.card_fin]
  rw [show (pairIntegerDecodeEquiv blocks z).1 =
    (fun i => (pairIntegerParity z i 0, pairIntegerParity z i 1)) from
      funext (pairIntegerDecodeEquiv_informative blocks z)]

theorem pairIntegerProbability_is_law {blocks : ℕ}
    (a b c : Fin blocks → ℝ)
    (hp : ∀ i, pairSpinAdmissible (a i) (b i) (c i)) :
    (∀ z, 0 ≤ pairIntegerProbability a b c z) ∧
      (∑ z, pairIntegerProbability a b c z) = 1 :=
  pairRecordProb_is_law (pairIntegerDecodeEquiv blocks) a b c hp

theorem pairIntegerProbability_sq_dist {blocks : ℕ}
    (a b c u v w : Fin blocks → ℝ) :
    (∑ z : PairIntegerRecord blocks,
      (pairIntegerProbability a b c z-pairIntegerProbability u v w z)^2) =
      pairKernelContrast a b c u v w / (2:ℝ)^(6*blocks+2) := by
  simpa only [pairIntegerProbability, pairParityRecordScale, Fintype.card_fin] using
    pairRecordProb_sq_dist (pairIntegerDecodeEquiv blocks) a b c u v w

/-- The RMS sum ranges over all original integer words, including nuisance and zero atoms. -/
theorem pairIntegerProbability_rms_kernel {blocks : ℕ}
    (a b c u v w : Fin blocks → ℝ) :
    Real.sqrt ((∑ z : PairIntegerRecord blocks,
      (pairIntegerProbability a b c z-pairIntegerProbability u v w z)^2) /
      (2:ℝ)^(6*blocks+2)) =
      Real.sqrt (pairKernelContrast a b c u v w / ((2:ℝ)^(6*blocks+2))^2) := by
  rw [pairIntegerProbability_sq_dist, div_div, pow_two]

end Qatlib.QuantumParameterGeneration
