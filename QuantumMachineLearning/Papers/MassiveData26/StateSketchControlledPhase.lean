module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPrefixPhase

/-!
# Controlled streaming phase sketches

Each sample rotation acts on the data register when the control bit is one.
At control zero the angle vanishes. Controlling the angles gives the phase
variance and drift bounds on the joint register, including input coherences
between the two control values.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)
open scoped BigOperators Classical ENNReal

noncomputable section
@[expose] public section

/-- A control bit either selects the data angle or contributes zero. -/
def controlledPhaseAngle {N : ℕ} (a : Fin N → ℝ) (i : Fin (2 * N)) : ℝ :=
  let c := (finProdFinEquiv (m := 2) (n := N)).symm i
  if c.1 = 0 then 0 else a c.2

/-- The per-sample angle of the actual controlled Pauli rotation. -/
def stateSketchControlledPayoff (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) (j : Fin (2 ^ n)) : Fin (2 * 2 ^ n) → ℝ :=
  controlledPhaseAngle (stateSketchPhasePayoff n b x t j)

/-- The controlled target retains the phase of the ideal data unitary. -/
def stateSketchControlledTargetAngle (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) : Fin (2 * 2 ^ n) → ℝ :=
  controlledPhaseAngle (fun u => t / Real.sqrt ((2 : ℝ) ^ n) *
    stateSketchSignedHadamard n b x u)

/-- The average of controlled payoffs is the controlled average payoff. -/
theorem state_sketch_controlled_mean_angle {L : ℕ} (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) (w : Fin L → Fin (2 ^ n)) (i : Fin (2 * 2 ^ n)) :
    FinDist.avg (fun j => stateSketchControlledPayoff n b x t j i) w =
      controlledPhaseAngle (fun u => FinDist.avg (fun j => stateSketchPhasePayoff n b x t j u) w) i := by
  let c := (finProdFinEquiv (m := 2) (n := 2 ^ n)).symm i
  change FinDist.avg (fun j => if c.1 = 0 then 0 else stateSketchPhasePayoff n b x t j c.2) w =
    if c.1 = 0 then 0 else FinDist.avg (fun j => stateSketchPhasePayoff n b x t j c.2) w
  by_cases h : c.1 = 0
  · simp [h, FinDist.avg]
  · simp only [ite_eq_right h]

/-- The ordered controlled record has identity on control zero and the
original record entries on control one. The record is diagonal. -/
theorem state_sketch_controlled_pauli_record {L : ℕ} (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) (w : Fin L → Fin (2 ^ n))
    (c : Fin 2) (u : Fin (2 ^ n)) :
    let i := finProdFinEquiv (c, u)
    diagonalPhaseRecord (stateSketchControlledPayoff n b x t) w i i =
      if c = 0 then 1 else diagonalPhaseRecord (stateSketchPhasePayoff n b x t) w u u := by
  simp only [diagonalPhaseRecord_eq, Matrix.diagonal_apply_eq, state_sketch_controlled_mean_angle,
    controlledPhaseAngle, Equiv.symm_apply_apply]
  split <;> simp

/-- Diamond error of the physical controlled record mixture against the ideal
controlled phase oracle, for a fixed conditional sample law. -/
def stateSketchControlledPhaseError {L : ℕ} (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n)))
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ) : ℝ≥0∞ :=
  finiteDiamondNorm
    ((∑ w, (law.prob w : ℂ) • conjBranch
      (diagonalPhaseRecord (stateSketchControlledPayoff n b x t) w)) -
        conjBranch (diagonal (fun i => phase (stateSketchControlledTargetAngle n b x t i))))

/-- Angle variance and mean drift bound the controlled channel on the joint
register. The inactive branch adds zero variance and zero drift. -/
theorem state_sketch_controlled_phase_channel_error {L : ℕ} (n : ℕ)
    (law : FinDist (Fin L → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) {v d : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hvar : ∀ u, law.variance
      (FinDist.avg (fun j => stateSketchPhasePayoff n b x t j u)) ≤ v)
    (hdrift : ∀ u, |∑ j, (law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹) *
        stateSketchPhasePayoff n b x t j u| ≤ d) :
    stateSketchControlledPhaseError n law b x t ≤ ENNReal.ofReal (2 * v + 2 * d) := by
  let a (w : Fin L → Fin (2 ^ n)) (i : Fin (2 * 2 ^ n)) :=
    FinDist.avg (fun j => stateSketchControlledPayoff n b x t j i) w
  let q := stateSketchControlledTargetAngle n b x t
  let V := diagonalPhaseMixture law a
  let C := conjBranch (diagonal (fun i => phase (law.expect (fun w => a w i))))
  let U := conjBranch (diagonal (fun i => phase (q i)))
  have hcoord (i : Fin (2 * 2 ^ n)) :
      let c := (finProdFinEquiv (m := 2) (n := 2 ^ n)).symm i
      (fun w => a w i) =
        if c.1 = 0 then fun _ => 0
        else FinDist.avg (fun j => stateSketchPhasePayoff n b x t j c.2) := by
    dsimp only
    split
    · rename_i h
      funext w
      simp only [a, state_sketch_controlled_mean_angle, controlledPhaseAngle, ite_eq_left h]
    · rename_i h
      funext w
      simp only [a, state_sketch_controlled_mean_angle, controlledPhaseAngle, ite_eq_right h]
  have hv' : finiteDiamondNorm (V - C) ≤ ENNReal.ofReal (2 * v) := by
    apply diagonalPhaseMixture_diamond_le law a hv
    intro i
    rw [hcoord i]
    split
    · simpa [FinDist.variance, FinDist.expect_const] using hv
    · exact hvar _
  have hd' : finiteDiamondNorm (C - U) ≤ ENNReal.ofReal (2 * d) := by
    apply diagonal_phase_channel_drift_le _ _ hd
    intro i
    rw [hcoord i]
    dsimp only [q, stateSketchControlledTargetAngle, controlledPhaseAngle]
    split <;> rename_i h
    · simpa [h, FinDist.expect_const] using hd
    · simp only [state_sketch_mean_angle_drift]
      exact hdrift _
  unfold stateSketchControlledPhaseError
  simp only [diagonalPhaseRecord_eq]
  change finiteDiamondNorm (V - U) ≤ _
  calc
    _ = finiteDiamondNorm ((V - C) + (C - U)) := by rw [sub_add_sub_cancel]
    _ ≤ finiteDiamondNorm (V - C) + finiteDiamondNorm (C - U) :=
      (finiteDiamondNorm_algebra _ _ _ _ _ U).1
    _ ≤ ENNReal.ofReal (2 * v) + ENNReal.ofReal (2 * d) := add_le_add hv' hd'
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Averaging the controlled phase error over the seed uses the same variance
trace and squared drift as the data-register phase sketch. -/
theorem state_sketch_seed_mean_controlled_phase_channel {L k : ℕ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n)))
    (b : Fin (2 ^ n) → ℝ) (t : ℝ) (X : Ω → SignCube (Fin (2 ^ n)))
    (hk : 0 < k) (hnk : n ≤ k) (hX : KWiseIndependent X (2 * k)) :
    let Δ (j : Fin (2 ^ n)) := law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
    uniformMean (fun ω => (stateSketchControlledPhaseError n law b (X ω) t).toReal) ≤
      4 * (((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j))) +
        Real.sqrt ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2))) := by
  apply state_sketch_seed_mean_of_pointwise_phase_error n law b t X hk hnk hX
  intro ω v d hv hd hvar hdrift
  have h := state_sketch_controlled_phase_channel_error n law b (X ω) t hv hd hvar hdrift
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The actual chronological window has the linear error bound for the
controlled phase oracle, on the same good histories and with the same seed. -/
theorem HierarchicalSamples.chronological_seed_mean_controlled_phase_channel_le
    {A Ω : Type} {n k : ℕ} [Fintype A] [Fintype Ω] [Nonempty Ω]
    [Nonempty (Fin (2 ^ n))] {scales : List ℕ} {cycles start M : ℕ}
    (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (hH : LabelsReadable H)
    (i₀ : Fin scales.prod) (hM : 0 < M) (hfit : start + M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (X : Ω → SignCube (Fin (2 ^ n)))
    (hk : 0 < k) (hnk : n ≤ k) (hX : KWiseIndependent X (2 * k))
    (good : (Fin start → Fin (2 ^ n)) → Prop)
    (time : (Fin start → Fin (2 ^ n)) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (hgood : ∀ y, good y → (time y) ^ 2 ≤ T) :
    let p := H.chronologicalStreamLaw cycles
    let hist := chronologicalPrefix (Nat.le_trans (Nat.le_add_right start M) hfit)
    let future := chronologicalWindow start M hfit
    let law (y : Fin start → Fin (2 ^ n)) := observe (observationFiberLaw p hist y) future
    (observe p hist).expect (fun y => if good y then uniformMean
      (fun ω => (stateSketchControlledPhaseError n (law y) b (X ω) (time y)).toReal)
      else 0) ≤
      4 * ((k : ℝ) * T * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n *
          H.repetitionNumber i₀ / (M : ℝ)) +
        Real.sqrt ((k : ℝ) * T * ∑ j, b j ^ 2) * H.repetitionNumber i₀ / (M : ℝ)) := by
  exact H.chronological_phase_error_budget_le (k := k) hH i₀ hM hfit b good time T hT hmarginal hgood
    (fun law t => uniformMean (fun ω => (stateSketchControlledPhaseError n law b (X ω) t).toReal))
    (fun law t => state_sketch_seed_mean_controlled_phase_channel n law b t X hk hnk hX)

end
end
end QuantumMachineLearning.Papers.MassiveData26
