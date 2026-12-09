import QuantumMachineLearning.QuantumParameterGeneration.ParityPreparation

/-! Independent original-slot types and small physical-weight checks. -/
set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

example (a₀ a₁ b₀ b₁ c : Bool) :
    parityPivot a₀ a₁ b₀ b₁ (parityPivot a₀ a₁ b₀ b₁ c) = c :=
  parityPivot_involutive a₀ a₁ b₀ b₁ c

example (φ : ℝ) (b : Bool) :
    (if b then Real.sin (φ/2) else Real.cos (φ/2))^2 =
      (1 + Real.cos φ * (if b then -1 else 1))/2 := ryZeroAmplitude_sq φ b

private def recovered {m : ℕ} (r : ParityWireRecord m) (j : Fin m) : Bool :=
  (((((r.2 j).2.2).xor r.1.1).xor r.1.2).xor (r.2 j).1).xor (r.2 j).2.1

private theorem recovered_eq_decode {m : ℕ} (r : ParityWireRecord m) (j : Fin m) :
    (parityRecordDecode m r).1 j = recovered r j := by
  rfl

private theorem recovered_eq_pivot {m : ℕ} (r : ParityWireRecord m) (j : Fin m) :
    recovered r j = parityPivot r.1.1 r.1.2 (r.2 j).1 (r.2 j).2.1 (r.2 j).2.2 := by
  rfl

private theorem parityWirePerm_apply_test {m : ℕ} (x : ParityWireRecord m) :
    parityWirePerm m x = flipParityWires x := by
  rfl

private theorem parityWirePerm_symm_apply_test {m : ℕ} (x : ParityWireRecord m) :
    (parityWirePerm m).symm x = flipParityWires x := by
  rfl

private noncomputable def originalMass {m : ℕ} (a : Fin m → ℝ) (r : ParityWireRecord m) : ℝ :=
  (∏ j, (1+a j*(if recovered r j then -1 else 1))) / (2:ℝ)^(3*m+2)

private theorem scale {m : ℕ} : spinRecordScale (Fin m) (ParityNuisance m) = (2:ℝ)^(3*m+2) := by
  have hp : (2:ℝ)^m * 4^m = 8^m := by rw [← mul_pow]; norm_num
  simp [spinRecordScale, ParityNuisance, Fintype.card_pi, pow_add, pow_mul]
  linear_combination 4 * hp

example {m : ℕ} (φ : Fin m → ℝ) (r : ParityWireRecord m) :
    ((1 / Real.sqrt 2)^(2*m+2) *
      ∏ j, (if recovered r j then Real.sin (φ j/2) else Real.cos (φ j/2)))^2 =
      originalMass (fun j => Real.cos (φ j)) r := by
  have h := parityPrepared_prob φ r
  simpa only [recovered_eq_decode, recovered_eq_pivot, parityWirePerm_apply_test,
    parityWirePerm_symm_apply_test, flipParityWires,
    parityInputAmplitude, ryZeroAmplitude, originalMass, spinRecordProb,
    spinProductWeight, kernelSpin, scale] using h

example {m : ℕ} (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1) (r : ParityWireRecord m) :
    ((1 / Real.sqrt 2)^(2*m+2) * ∏ j, (if recovered r j then
        Real.sin ((Real.arccos (a j))/2) else Real.cos ((Real.arccos (a j))/2)))^2 =
      originalMass a r := by
  simpa only [recovered_eq_decode, recovered_eq_pivot, parityWirePerm_apply_test,
    parityWirePerm_symm_apply_test, flipParityWires,
    parityInputAmplitude, ryZeroAmplitude, originalMass, spinRecordProb,
    spinProductWeight, kernelSpin, scale] using parityPrepared_arccos a ha r

example {m : ℕ} (φ : Fin m → ℝ) (f : ParityWireRecord m → ℝ) :
    (∑ x, f (flipParityWires x) * ((1 / Real.sqrt 2)^(2*m+2) *
        ∏ j, (if (x.2 j).2.2 then Real.sin (φ j/2) else Real.cos (φ j/2)))^2) =
      ∑ r, f r * originalMass (fun j => Real.cos (φ j)) r := by
  simpa only [recovered_eq_decode, recovered_eq_pivot, parityWirePerm_apply_test,
    parityWirePerm_symm_apply_test, flipParityWires,
    parityInputAmplitude, ryZeroAmplitude, originalMass, spinRecordProb,
    spinProductWeight, kernelSpin, scale] using parityPrepared_pushforward φ f

-- Original big-endian bitstring 10011 (slot 19): recovered spin is negative.
private def slot19 : ParityWireRecord 1 := ((true,false), fun _ => (false,true,true))
example : recovered slot19 0 = true := by decide
example : originalMass (fun _ => -(1/4)) slot19 = 5/128 := by
  norm_num [originalMass, recovered, slot19, Fin.prod_univ_one]

-- No sign triples still leaves the two shared Hadamard bits: each has mass 1/4.
example (r : ParityWireRecord 0) (a : Fin 0 → ℝ) : originalMass a r = 1/4 := by
  simp [originalMass]
  norm_num

#print axioms parityPivot_involutive
#print axioms ryZeroAmplitude_sq
#print axioms parityPrepared_prob
#print axioms parityPrepared_arccos
#print axioms parityPrepared_pushforward

end Qatlib.QuantumParameterGeneration
