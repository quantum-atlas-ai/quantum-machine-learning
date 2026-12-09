module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import QuantumMachineLearning.QuantumParameterGeneration.ProductSpinKernel

/-!
# A concrete parity-record basis permutation and H/Ry product amplitudes

A record consists of a shared pair and m triples in their original slots.
XORing each pivot with four controls is a basis permutation. Starting with
the real product amplitudes of 2m+2 Hadamard wires and m independent Ry wires
on zero, the Born masses after that permutation equal the spin product law.
This proves finite-amplitude semantics, not a hardware, synthesis or gate-list
compiler correctness theorem.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

abbrev ParityWireRecord (m : ℕ) := (Bool × Bool) × (Fin m → Bool × Bool × Bool)
abbrev ParityNuisance (m : ℕ) := (Bool × Bool) × (Fin m → Bool × Bool)

/-- Four CNOTs sharing this pivot as target in the computational basis. -/
def parityPivot (a₀ a₁ b₀ b₁ c : Bool) : Bool :=
  (((c.xor a₀).xor a₁).xor b₀).xor b₁

theorem parityPivot_involutive (a₀ a₁ b₀ b₁ c : Bool) :
    parityPivot a₀ a₁ b₀ b₁ (parityPivot a₀ a₁ b₀ b₁ c) = c := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases c <;> rfl

def flipParityWires {m : ℕ} (x : ParityWireRecord m) : ParityWireRecord m :=
  (x.1, fun j => ((x.2 j).1, (x.2 j).2.1,
    parityPivot x.1.1 x.1.2 (x.2 j).1 (x.2 j).2.1 (x.2 j).2.2))

/-- True circuit permutation of the original labels, with an explicit inverse. -/
def parityWirePerm (m : ℕ) : ParityWireRecord m ≃ ParityWireRecord m := by
  have inv (x : ParityWireRecord m) : flipParityWires (flipParityWires x) = x := by
    apply Prod.ext
    · rfl
    · funext j
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact parityPivot_involutive _ _ _ _ _
  exact ⟨flipParityWires, flipParityWires, inv, inv⟩

-- The exposed decoder reduces through this private wire split.
set_option backward.privateInPublic true in
private def splitParityWires (m : ℕ) : ParityWireRecord m ≃ (Fin m → Bool) × ParityNuisance m where
  toFun x := (fun j => (x.2 j).2.2, x.1, fun j => ((x.2 j).1, (x.2 j).2.1))
  invFun z := (z.2.1, fun j => ((z.2.2 j).1, (z.2.2 j).2, z.1 j))
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Decoding a measured original record: undo its pivot flips, then split
the informative spins from the shared and private nuisance wires. -/
def parityRecordDecode (m : ℕ) : ParityWireRecord m ≃ (Fin m → Bool) × ParityNuisance m :=
  (parityWirePerm m).symm.trans (splitParityWires m)

/-- Real first-column amplitude of Ry(phi) acting on zero. -/
noncomputable def ryZeroAmplitude (φ : ℝ) (c : Bool) : ℝ :=
  if c then Real.sin (φ/2) else Real.cos (φ/2)

/-- The tensor product of H|0> on the nonpivots and Ry(phi_j)|0> on pivots. -/
noncomputable def parityInputAmplitude {m : ℕ} (φ : Fin m → ℝ) (x : ParityWireRecord m) : ℝ :=
  (1 / Real.sqrt 2)^(2*m+2) * ∏ j, ryZeroAmplitude (φ j) (x.2 j).2.2

theorem ryZeroAmplitude_sq (φ : ℝ) (c : Bool) :
    ryZeroAmplitude φ c ^ 2 = (1 + Real.cos φ * kernelSpin c)/2 := by
  have hh : 2 * (φ/2) = φ := by ring
  cases c
  · simp only [ryZeroAmplitude, kernelSpin, Bool.false_eq_true, ↓reduceIte, mul_one, Real.cos_sq, hh]
    ring
  · simp only [ryZeroAmplitude, kernelSpin, ↓reduceIte, mul_neg, mul_one, Real.sin_sq_eq_half_sub, hh]
    ring

private theorem card_nuis (m : ℕ) : Fintype.card (ParityNuisance m) = 2^(2*m+2) := by
  simp [ParityNuisance, pow_add, pow_mul, Fintype.card_pi]
  ring

/-- The Born mass at each original slot after the four-control permutation. -/
theorem parityPrepared_prob {m : ℕ} (φ : Fin m → ℝ) (r : ParityWireRecord m) :
    parityInputAmplitude φ ((parityWirePerm m).symm r) ^ 2 =
      spinRecordProb (parityRecordDecode m) (fun j => Real.cos (φ j)) r := by
  let z := (parityWirePerm m).symm r
  have hH : ((1 / Real.sqrt 2 : ℝ)^(2*m+2))^2 = 1 / (2:ℝ)^(2*m+2) := by
    rw [pow_right_comm, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp
  have hR : (∏ j, ryZeroAmplitude (φ j) (z.2 j).2.2)^2 =
      (∏ j, (1 + Real.cos (φ j)*kernelSpin (z.2 j).2.2)) / (2:ℝ)^m := by
    rw [← Finset.prod_pow]
    simp only [ryZeroAmplitude_sq, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  change (((1 / Real.sqrt 2 : ℝ)^(2*m+2)) * (∏ j, ryZeroAmplitude (φ j) (z.2 j).2.2))^2 =
    (∏ j, (1 + Real.cos (φ j)*kernelSpin (z.2 j).2.2)) / spinRecordScale (Fin m) (ParityNuisance m)
  rw [mul_pow, hH, hR]
  simp only [spinRecordScale, Fintype.card_fin, card_nuis, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The angle choice arccos(a_j) realizes every admissible signed mean. -/
theorem parityPrepared_arccos {m : ℕ} (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (r : ParityWireRecord m) :
    parityInputAmplitude (fun j => Real.arccos (a j)) ((parityWirePerm m).symm r)^2 =
      spinRecordProb (parityRecordDecode m) a r := by
  rw [parityPrepared_prob]
  have h (j) : Real.cos (Real.arccos (a j)) = a j :=
    Real.cos_arccos (abs_le.mp (ha j)).1 (abs_le.mp (ha j)).2
  simp only [h]

/-- Reindexing all input basis states gives the pushforward expectation for
any readout on original records (choose an indicator for an event). -/
theorem parityPrepared_pushforward {m : ℕ} (φ : Fin m → ℝ) (f : ParityWireRecord m → ℝ) :
    (∑ x, f ((parityWirePerm m) x) * (parityInputAmplitude φ x)^2) =
      ∑ r, f r * spinRecordProb (parityRecordDecode m) (fun j => Real.cos (φ j)) r := by
  simp_rw [← parityPrepared_prob φ]
  have h := Equiv.sum_comp (parityWirePerm m)
    (fun r => f r * parityInputAmplitude φ ((parityWirePerm m).symm r)^2)
  simpa only [Equiv.symm_apply_apply] using h

end Qatlib.QuantumParameterGeneration
