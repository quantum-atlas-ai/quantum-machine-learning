module

public import QuantumMachineLearning.Papers.MassiveData26.DiagonalPhaseChannel
public import QuantumMachineLearning.Papers.MassiveData26.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Uniform Boolean phase oracle from iid data

Under the uniform address law, the choice t = πN in Theorem D.12
of arXiv:2604.07639v2 gives the exact sign oracle as the ideal channel.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (finiteDiamondNorm)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)

noncomputable section
@[expose] public section

/-- The uniformly sampled Boolean-address sketch executes the target sign
oracle up to diamond error 2 N π²/L, with the listed single-address
rotations applied to the observed record. -/
theorem uniform_boolean_phase_oracle_sketch {n L : ℕ} (hL : 0 < L) (f : Fin (n + 1) → Bool) :
    let p := uniformLaw (Fin (n + 1))
    let signal (i : Fin (n + 1)) : ℝ := if f i then 1 else 0
    let t := (n + 1 : ℕ) * Real.pi
    let payoff (x i : Fin (n + 1)) := if x = i then t * signal i else 0
    finiteDiamondNorm ((∑ w : Fin L → Fin (n + 1), (p.probOf w : ℂ) •
      conjBranch (diagonalPhaseRecord payoff w)) -
      conjBranch (diagonal (fun i => if f i then (-1 : ℂ) else 1))) ≤
      ENNReal.ofReal (2 * (n + 1 : ℕ) * Real.pi ^ 2 / (L : ℝ)) := by
  let p := uniformLaw (Fin (n + 1))
  let d : ℝ := (n + 1 : ℕ)
  let signal (i : Fin (n + 1)) : ℝ := if f i then 1 else 0
  let t := d * Real.pi
  let payoff (x i : Fin (n + 1)) := if x = i then t * signal i else 0
  have hd : 0 < d := by unfold d; positivity
  have hp (i : Fin (n + 1)) : p.prob i = d⁻¹ := by simp [p, uniformLaw, d]
  have hs (i : Fin (n + 1)) : |signal i| ≤ 1 := by cases h : f i <;> simp [signal, h]
  have hphase (i : Fin (n + 1)) :
      phase (t * p.prob i * signal i) = if f i then (-1 : ℂ) else 1 := by
    have ht : t * p.prob i = Real.pi := by
      rw [hp, show t = d * Real.pi from rfl, mul_right_comm, mul_inv_cancel₀ hd.ne', one_mul]
    rw [ht]
    cases h : f i
    · simp [signal, h]
    · simp [signal, h, phase, mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hbudget : 2 * d⁻¹ * t ^ 2 / (L : ℝ) = 2 * d * Real.pi ^ 2 / (L : ℝ) := by
    unfold t
    field_simp [hd.ne']
  change finiteDiamondNorm ((∑ w : Fin L → Fin (n + 1), (p.probOf w : ℂ) •
    conjBranch (diagonalPhaseRecord payoff w)) -
    conjBranch (diagonal (fun i => if f i then (-1 : ℂ) else 1))) ≤
      ENNReal.ofReal (2 * d * Real.pi ^ 2 / (L : ℝ))
  simpa only [hphase, hbudget] using
    point_oracle_stream_diamond_error hL p signal t d⁻¹ (inv_nonneg.mpr hd.le)
      (fun i => (hp i).le) hs

end
end
end QuantumMachineLearning.Papers.MassiveData26
