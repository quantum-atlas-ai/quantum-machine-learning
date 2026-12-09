module

public import QuantumMachineLearning.QuantumParameterGeneration.Moments
public import QuantumMachineLearning.QuantumParameterGeneration.Estimation
/-! Round 3, Theorem B (G5 same-run cost): pipeline cost contract.

The frontier review of the round-2 absorb asked for the *same-run*
cost picture: sampling, mapper evaluation and coordinate writes in one
declared unit model. This module assembles the contract:

* `risk_budget_sufficient`: the risk layer of Theorem A converts to a
  **sufficient sampling budget** — `T ≥ (M-1)/(ε²δ²)` shots cap the
  failure probability of ℓ₁ accuracy `ε` at `δ` (via Markov).
* `pipeline_cost_contract`: a run spending that sampling budget,
  materializing all `M` coordinates with `k` writes and evaluating the
  mapper once per coordinate (`M` evaluations, a model constant) has
  total cost at least `(M-1)/(ε²δ²) + 2M` units.

Bookkeeping assembly only: the sampling component is a *sufficient*
budget (the matching necessity direction — anti-concentration — remains
open, see the research draft), the write component is the round-2
`write_cost_lower_bound` (necessary), and no claim is made about
circuit depth or precision arithmetic, which stay outside the model. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section PipelineCost

/-- The risk layer of Theorem A as a sufficient sampling budget:
`T ≥ (M-1)/(ε²δ²)` shots cap the failure probability of ℓ₁ accuracy
`ε` at `δ`. -/
theorem risk_budget_sufficient {M T : ℕ} [NeZero M] [NeZero T] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hT : ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) ≤ (T : ℝ)) :
    recordProb M T {f | ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} ≤ δ := by
  have hTpos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
  have hMpos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  refine (prob_l1_gt_le M T hε).trans ?_
  rw [div_le_iff₀ hε]
  have h3 : ((M - 1 : ℕ) : ℝ) / (T : ℝ) ≤ (δ * ε) ^ 2 := by
    rw [div_le_iff₀ hTpos]
    have hT' := hT
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * δ ^ 2)] at hT'
    nlinarith [hT', sq_nonneg δ, sq_nonneg ε]
  calc Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ Real.sqrt ((δ * ε) ^ 2) :=
        Real.sqrt_le_sqrt h3
    _ = δ * ε := Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ * ε)

/-- **One-run pipeline cost contract (Theorem B, G5 same-run cost).**

A run that spends `T ≥ (M-1)/(ε²δ²)` shots (sufficient for ℓ₁
accuracy `ε` at failure `δ`, by `risk_budget_sufficient`), evaluates
the mapper once per emitted coordinate (`M` evaluations, a model
constant), and materializes all `M` coordinates with `k` writes, has
total cost at least `(M-1)/(ε²δ²) + 2M` units. -/
theorem pipeline_cost_contract {M T : ℕ} [_neZeroM : NeZero M] [_neZeroT : NeZero T] {ε δ : ℝ}
    (hT : ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) ≤ (T : ℝ))
    {k : ℕ} (w : Fin k → Fin M) (hcover : ∀ i : Fin M, ∃ t : Fin k, w t = i) :
    ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) + 2 * (M : ℝ)
      ≤ (T : ℝ) + (k : ℝ) + (M : ℝ) := by
  have hw : ((M : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
    exact_mod_cast write_cost_lower_bound w hcover
  linarith [hT]

end PipelineCost

end Qatlib.QuantumParameterGeneration
