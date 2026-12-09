module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchInteractionScale

/-!
# Inverse phase records

D.25 uses negative interaction time for inverse queries. Negating time takes
the adjoint of the physical ordered rotations and of the ideal diagonal
unitary, both on the data register and with an added control.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (finiteDiamondNorm)
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube uniformMean)
open Qatlib.Foundations.BooleanFourier.KwiseMoments (KWiseIndependent)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)
open scoped BigOperators Classical ENNReal

noncomputable section
@[expose] public section

/-- Negating every payoff negates the average payoff of an ordered record. -/
private theorem phase_record_avg_neg {X : Type} {L : ℕ} (f : X → ℝ) (record : Fin L → X) :
    FinDist.avg (fun x => -f x) record = -FinDist.avg f record := by
  simp only [FinDist.avg, Finset.sum_neg_distrib, neg_div]

/-- The phase of a negated real angle is the complex conjugate of the phase. -/
private theorem phase_neg_eq_star (t : ℝ) : phase (-t) = star (phase t) := by
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    mul_neg, neg_mul]

/-- A diagonal phase record with all payoffs negated is the adjoint of the
original record. -/
theorem diagonalPhaseRecord_neg_eq_conjTranspose {X I : Type} [Fintype I] [DecidableEq I]
    {L : ℕ} (payoff : X → I → ℝ) (record : Fin L → X) :
    diagonalPhaseRecord (fun x i => -payoff x i) record =
      (diagonalPhaseRecord payoff record)ᴴ := by
  rw [diagonalPhaseRecord_eq, diagonalPhaseRecord_eq, Matrix.diagonal_conjTranspose]
  rw [Matrix.diagonal_eq_diagonal_iff]
  intro i
  rw [Pi.star_apply, phase_record_avg_neg, phase_neg_eq_star]

/-- Running the actual data sketch at the negative interaction time gives
the adjoint of the record at the positive interaction time. -/
theorem state_sketch_phase_record_neg_eq_conjTranspose {L : ℕ} (n : ℕ)
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ)
    (w : Fin L → Fin (2 ^ n)) :
    diagonalPhaseRecord (stateSketchPhasePayoff n b x (-t)) w =
      (diagonalPhaseRecord (stateSketchPhasePayoff n b x t) w)ᴴ := by
  have h : stateSketchPhasePayoff n b x (-t) =
      fun j u => -(stateSketchPhasePayoff n b x t j u) := by
    funext j u
    simp [stateSketchPhasePayoff]
  rw [h]
  exact diagonalPhaseRecord_neg_eq_conjTranspose _ w

/-- Running the actual controlled sketch at the negative interaction time
gives the adjoint of the positive-time controlled record. -/
theorem state_sketch_controlled_phase_record_neg_eq_conjTranspose {L : ℕ} (n : ℕ)
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ)
    (w : Fin L → Fin (2 ^ n)) :
    diagonalPhaseRecord (stateSketchControlledPayoff n b x (-t)) w =
      (diagonalPhaseRecord (stateSketchControlledPayoff n b x t) w)ᴴ := by
  have h : stateSketchControlledPayoff n b x (-t) =
      fun j i => -(stateSketchControlledPayoff n b x t j i) := by
    funext j i
    simp only [stateSketchControlledPayoff, controlledPhaseAngle]
    split <;> simp [stateSketchPhasePayoff]
  rw [h]
  exact diagonalPhaseRecord_neg_eq_conjTranspose _ w

/-- The ideal data phase oracle at the negative interaction time is the
adjoint of the positive-time oracle, with its absolute phase preserved. -/
theorem state_sketch_signed_hadamard_neg_eq_conjTranspose (n : ℕ)
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ) :
    diagonal (fun u => phase ((-t) / Real.sqrt ((2 : ℝ) ^ n) *
        stateSketchSignedHadamard n b x u)) =
      (diagonal (fun u => phase (t / Real.sqrt ((2 : ℝ) ^ n) *
          stateSketchSignedHadamard n b x u)))ᴴ := by
  rw [Matrix.diagonal_conjTranspose]
  rw [Matrix.diagonal_eq_diagonal_iff]
  intro u
  rw [Pi.star_apply, neg_div, neg_mul, phase_neg_eq_star]

/-- The ideal controlled phase oracle at the negative interaction time is the
adjoint of the positive-time controlled oracle, with its absolute phase
preserved on the active control branch. -/
theorem state_sketch_controlled_target_neg_eq_conjTranspose (n : ℕ)
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ) :
    diagonal (fun i => phase (stateSketchControlledTargetAngle n b x (-t) i)) =
      (diagonal (fun i => phase (stateSketchControlledTargetAngle n b x t i)))ᴴ := by
  have h : stateSketchControlledTargetAngle n b x (-t) =
      fun i => -(stateSketchControlledTargetAngle n b x t i) := by
    funext i
    simp only [stateSketchControlledTargetAngle, controlledPhaseAngle, neg_div, neg_mul]
    split <;> simp
  rw [h, Matrix.diagonal_conjTranspose, Matrix.diagonal_eq_diagonal_iff]
  intro i
  rw [Pi.star_apply, phase_neg_eq_star]

/-- The diamond error between the inverse controlled record mixture and the
inverse ideal controlled phase. -/
def stateSketchControlledInversePhaseError {L : ℕ} (n : ℕ)
    (law : FinDist (Fin L → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) : ℝ≥0∞ :=
    finiteDiamondNorm
      ((∑ w, (law.prob w : ℂ) • conjBranch
        (diagonalPhaseRecord (stateSketchControlledPayoff n b x t) w)ᴴ) -
        conjBranch (diagonal (fun i => phase (stateSketchControlledTargetAngle n b x t i)))ᴴ)

/-- The controlled inverse error is the existing channel-error functional
evaluated at negative time. -/
theorem state_sketch_controlled_inverse_channel_error_eq {L : ℕ} (n : ℕ)
    (law : FinDist (Fin L → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) :
    stateSketchControlledInversePhaseError n law b x t =
      stateSketchControlledPhaseError n law b x (-t) := by
  simp only [stateSketchControlledInversePhaseError, stateSketchControlledPhaseError,
    state_sketch_controlled_phase_record_neg_eq_conjTranspose,
    state_sketch_controlled_target_neg_eq_conjTranspose]

/-- The actual inverse controlled query uses the same chronological sample
budget and preprocessing estimate as the forward query in (369). -/
theorem HierarchicalSamples.chronological_controlled_inverse_phase_sample_budget
    {A Ω : Type} {n k : ℕ} [Fintype A] [Fintype Ω] [Nonempty Ω]
    [Nonempty (Fin (2 ^ n))] {scales : List ℕ} {cycles preStart preM start M : ℕ}
    (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (hH : LabelsReadable H)
    (i₀ : Fin scales.prod) (hM : 0 < M)
    (hpre : preStart + preM ≤ start) (hfit : start + M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : Ω → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ)) :
    let p := H.chronologicalStreamLaw cycles
    let hist := chronologicalPrefix (Nat.le_trans (Nat.le_add_right start M) hfit)
    let future := chronologicalWindow start M hfit
    let law (y : Fin start → Fin (2 ^ n)) := observe (observationFiberLaw p hist y) future
    let B (y : Fin start → Fin (2 ^ n)) :=
      stateSketchSquaredNormEstimate b (chronologicalWindow preStart preM hpre y)
    let s : ℝ := ∑ j, b j ^ 2
    let good (y : Fin start → Fin (2 ^ n)) := s / 2 ≤ B y ∧ B y ≤ 3 * s / 2
    let time (y : Fin start → Fin (2 ^ n)) := stateSketchInteractionTime n (B y) ell
    (observe p hist).expect (fun y => if good y then
      uniformMean (fun ω => (stateSketchControlledInversePhaseError n (law y) b (X ω) (time y)).toReal)
      else 0) ≤ ε := by
  simpa only [neg_one_mul, state_sketch_controlled_inverse_channel_error_eq] using
    H.chronological_phase_sample_budget_with_sign hH i₀ hM hpre hfit b hb hmarginal ell ε hell
      hOrder hε hcount (-1) (by norm_num)
      (fun law time => uniformMean (fun ω => (stateSketchControlledPhaseError n law b (X ω) time).toReal))
      (fun law time => state_sketch_seed_mean_controlled_phase_channel n law b time X hk hnk hX)

end
end
end QuantumMachineLearning.Papers.MassiveData26
