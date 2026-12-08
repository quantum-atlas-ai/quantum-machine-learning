module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# Scalar cores of Theorems 45 and 46(a) (round 16)

Research draft `closed-loop-calibration`,
Section 6.11 (free-state versus clamped positive phases) and Section 2.6.6 (black-box lower bound).
With `p = p(v = -1)` and the hidden conditional moved by `t = tanh(βΔ) = 2η/p`:

* `td_eq` — the trace distance `p t / 2` equals `η`;
* `free_state_gap` — the gradient gap `β (1/2 - p) t` equals `2βη (c - 1)` with `c = 1/(2p)`;
* `exp_half_le_sqrt` — if `e^B = N - 1` then `e^{B/2} ≤ √N` (Theorem 46(a)).

Not formalised: the Gibbs-state computations, the BBBV query bound and the reductions.
-/

@[expose] public section

open Real

namespace QuantumMachineLearning.QuantumBoltzmannTraining.FreeStateScalar

theorem td_eq {p η : ℝ} (hp : 0 < p) : p * (2 * η / p) / 2 = η := by
  field_simp

theorem free_state_gap {p η β : ℝ} (hp : 0 < p) :
    β * (1 / 2 - p) * (2 * η / p) = 2 * β * η * (1 / (2 * p) - 1) := by
  field_simp

theorem exp_half_le_sqrt {B N : ℝ} (h : exp B = N - 1) : exp (B / 2) ≤ sqrt N := by
  have h1 : exp (B / 2) = sqrt (exp B) := by
    have h2 : exp B = exp (B / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    rw [h2, sqrt_sq (exp_pos _).le]
  rw [h1]
  exact sqrt_le_sqrt (by linarith)

end QuantumMachineLearning.QuantumBoltzmannTraining.FreeStateScalar
