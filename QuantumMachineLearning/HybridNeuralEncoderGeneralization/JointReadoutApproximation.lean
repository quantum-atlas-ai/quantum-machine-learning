module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ChannelTelescoping
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.DirectionalCover
import Mathlib.Tactic.Linarith

/-!
# Joint encoder, channel and classical readout approximation

The original circuit supplies the encoder's directional certificate. After
the encoder moves, paired channels implement the replacement on the resulting
density operator. The classical Lipschitz factors apply to this same scalar
readout and loss.

-/

open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The scalar readout of a concrete circuit on an encoded operator. -/
@[expose] public noncomputable def circuitScore {D : ℕ} (M : Operator D)
    (circuit : List (QuantumChannel D D)) (ρ : Operator D) : ℝ :=
  (M * runChannelCircuit circuit ρ).trace.re

/-- The deterministic joint loss approximation spends the directional encoder
displacements, the physical slot errors, and the sup-norm head error. -/
public theorem joint_loss_approximation {D : ℕ} {I A : Type*} [Fintype I]
    (M : Operator D) (hM : ‖M‖ ≤ 1) (slots : List (PairedSlot D))
    (encode : (I → A) → Operator D) (hdensity : ∀ z, IsDensityOperator (encode z))
    (price : I → A → A → ℝ)
    (hsecant : ∀ j z z', (∀ i, i ≠ j → z i = z' i) →
      |circuitScore M (slots.map PairedSlot.original) (encode z) -
        circuitScore M (slots.map PairedSlot.original) (encode z')| ≤ price j (z j) (z' j))
    (head centerHead loss : ℝ → ℝ) (K L εg : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hhead : ∀ u v, |head u - head v| ≤ K * |u - v|)
    (hcover : ∀ u, |head u - centerHead u| ≤ εg)
    (hloss : ∀ u v, |loss u - loss v| ≤ L * |u - v|) (z z' : I → A) :
    |loss (head (circuitScore M (slots.map PairedSlot.original) (encode z))) -
      loss (centerHead (circuitScore M (slots.map PairedSlot.replacement) (encode z')))| ≤
      L * (εg + K * ((∑ i, price i (z i) (z' i)) + (slots.map PairedSlot.error).sum)) := by
  let u := circuitScore M (slots.map PairedSlot.original) (encode z)
  let v := circuitScore M (slots.map PairedSlot.original) (encode z')
  let w := circuitScore M (slots.map PairedSlot.replacement) (encode z')
  have henc : |u - v| ≤ ∑ i, price i (z i) (z' i) :=
    directional_secant_sum (fun z => circuitScore M (slots.map PairedSlot.original) (encode z))
      price hsecant z z'
  have hchan : |v - w| ≤ (slots.map PairedSlot.error).sum := by
    have h := runChannelCircuit_readout_le slots (encode z') (encode z') M
      (hdensity z') (hdensity z') hM
    simpa [u, v, w, circuitScore, Matrix.traceNorm_zero] using h
  have hs : |u - w| ≤ (∑ i, price i (z i) (z' i)) + (slots.map PairedSlot.error).sum :=
    (abs_sub_le u v w).trans (add_le_add henc hchan)
  have hh := (abs_sub_le (head u) (head w) (centerHead w)).trans
    (add_le_add ((hhead u w).trans (mul_le_mul_of_nonneg_left hs hK)) (hcover w))
  change |loss (head u) - loss (centerHead w)| ≤ _
  simpa only [add_comm εg] using
    (hloss (head u) (centerHead w)).trans (mul_le_mul_of_nonneg_left hh hL)

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
