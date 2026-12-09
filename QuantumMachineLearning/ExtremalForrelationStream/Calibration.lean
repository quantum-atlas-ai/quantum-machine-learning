module

public import QuantumMachineLearning.ExtremalForrelationStream.Correlation
import all QuantumMachineLearning.ExtremalForrelationStream.Recovery
import all QuantumMachineLearning.ExtremalForrelationStream.Correlation
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# Two-bit classification with a labeled calibration trial

-/

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section
open scoped BigOperators

/-- Calibration consumes the label at the end of the scan and overwrites the register. -/
def calibratedMachine {m : ℕ} (cal : Trial m) (label : Bool) : Machine m 2 where
  initial := encode (if Bool.xor (predictSign (modThreeMachine m) cal) label then 1 else 0)
  step := (modThreeMachine m).step
  answer state := decide ((state.val : ZMod 3) ≠ (2 : ZMod 3)^m)

def calibratedOutput {m : ℕ} (θ : Bool) (s : Seed m) : Bool :=
  decide ((if θ then (1 : ZMod 3) else 0) + residue s ≠ (2 : ZMod 3)^m)

/-- After calibration, the test runs the residue fold from the offset encoded in the register. -/
theorem calibrated_prediction {m : ℕ} (θ : Bool) (cal test : Trial m) :
    predictSign (calibratedMachine cal (Bool.xor cal.1.sign θ)) test =
      calibratedOutput θ test.1 := by
  change (modThreeMachine m).answer ((List.finRange (Fintype.card (Key m))).foldl
    (fun state i =>
      let k := test.2 ((Fintype.equivFin (Key m)).symm i)
      (modThreeMachine m).step i.val state k (value test.1 k))
    (encode (if Bool.xor (predictSign (modThreeMachine m) cal) (Bool.xor cal.1.sign θ)
      then 1 else 0))) = _
  rw [exactTwoBitRecovery m cal]
  have h (b : Bool) : Bool.xor b (Bool.xor b θ) = θ := by cases b <;> cases θ <;> rfl
  simp only [h]
  rw [fold_residue]
  change decide (((encode _).val : ZMod 3) ≠ (2 : ZMod 3)^m) = _
  rw [decode_encode]
  rfl

def correctBit (p b : Bool) : ℚ := if p = b then 1 else 0

/-- Across the two signs and two complementary phases, at least three outputs are correct. -/
private theorem calibration_four {m : ℕ} (θ : Bool) (d : DualPair m) (a : Address m)
    (h : Word m → Bool) :
    let f (g : Word m → Bool) (b : Bool) :=
      correctBit (calibratedOutput θ ⟨d, a, g, b⟩) (Bool.xor b θ)
    3 ≤ f h false + f h true + f (fun u => !h u) false + f (fun u => !h u) true := by
  dsimp [calibratedOutput, residue, correctBit]
  rcases pow_two_cases m with e | e <;> simp only [e] <;>
    cases θ <;> cases h (wz m) <;> decide +kernel

/-- Pairing each phase function with its complement gives the `3/4` bound for a fixed dual pair and shift. -/
private theorem calibration_phase {m : ℕ} (θ : Bool) (d : DualPair m) (a : Address m) :
    3 * (Fintype.card (Word m → Bool) : ℚ) ≤
      2 * ∑ h : Word m → Bool, ∑ b : Bool,
        correctBit (calibratedOutput θ ⟨d, a, h, b⟩) (Bool.xor b θ) := by
  let f (h : Word m → Bool) := ∑ b : Bool,
    correctBit (calibratedOutput θ ⟨d, a, h, b⟩) (Bool.xor b θ)
  have hlocal (h : Word m → Bool) : 3 ≤ f h + f (fun u => !h u) := by
    simp only [f, Fintype.sum_bool]
    linarith [calibration_four θ d a h]
  have he := (phaseFlip (fun _ : Word m => true)).sum_comp f
  change (∑ h : Word m → Bool, f (fun u => Bool.xor (h u) true)) = ∑ h, f h at he
  simp only [Bool.xor_true] at he
  calc
    _ = ∑ _ : Word m → Bool, (3 : ℚ) := by simp; ring
    _ ≤ ∑ h : Word m → Bool, (f h + f (fun u => !h u)) := Finset.sum_le_sum fun h _ => hlocal h
    _ = _ := by rw [Finset.sum_add_distrib, he]; ring

/-- Over a fresh independent trial, the calibrated one-scan predictor wins at least 3/4
for each fixed calibration trial and each fixed label offset. -/
theorem calibrated_one_pass {m : ℕ} (θ : Bool) (cal : Trial m) :
    3 * (Fintype.card (Trial m) : ℚ) ≤
      4 * ∑ test : Trial m,
        correctBit (predictSign (calibratedMachine cal (Bool.xor cal.1.sign θ)) test)
          (Bool.xor test.1.sign θ) := by
  rw [Fintype.sum_prod_type]
  simp only [calibrated_prediction, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  let f (s : Seed m) := correctBit (calibratedOutput θ s) (Bool.xor s.sign θ)
  change 3 * ((Fintype.card (Seed m) : ℚ) *
    (Fintype.card (Equiv.Perm (Key m)) : ℚ)) ≤
    4 * ((Fintype.card (Equiv.Perm (Key m)) : ℚ) * total f)
  have h : 3 * (Fintype.card (Seed m) : ℚ) ≤
      4 * total f := by
    rw [total_seed]
    simp only [Finset.mul_sum]
    have he : 3 * (Fintype.card (Seed m) : ℚ) =
        ∑ _ : DualPair m, ∑ _ : Address m, 6 * (Fintype.card (Word m → Bool) : ℚ) := by
      simp [cardSeedQ, Fintype.card_prod, Nat.cast_pow]
      ring
    rw [he]
    apply Finset.sum_le_sum
    intro d _
    apply Finset.sum_le_sum
    intro a _
    have ha := calibration_phase θ d a
    change 3 * (Fintype.card (Word m → Bool) : ℚ) ≤ 2 * ∑ h, ∑ b, f ⟨d,a,h,b⟩ at ha
    simp only [← Finset.mul_sum] at *
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℚ) (Fintype.card (Equiv.Perm (Key m))))]

end

end ExtremalForrelationStream
