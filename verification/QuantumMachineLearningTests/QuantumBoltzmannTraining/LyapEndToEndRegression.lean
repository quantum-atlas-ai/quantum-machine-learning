import QuantumMachineLearning.QuantumBoltzmannTraining.LyapEndToEnd

/-! Strict consumer for the end-to-end assembly of Theorem 69.1
(the research draft, round 72): every declaration of `LyapEndToEnd`.

* The data `SweepTrace`: the `LyapBoundsSetup` fields (`F`, `f`, `xstar`, `lam`, `Λe`, `R`, `hm`,
  `hlam`, `hΛe`, `hR`, `descent_lemma`, `strong_convex_lb`, `hmin`), the `LyapStepsSetup` fields
  (`Λ`, `Λ_off`, `binf`, `noise`, `hΛ`, `hΛoff`, `hb`, `hnoise`, `hgap`, `coord_descent`, `Φhat`,
  `bias_le`), the side condition `hκ`, and the sweep trace (`x`, `query`, `xi_seq`, `hstart`,
  `hnext`, `step` (T1), `xi_rule` (T2), `lip` (T3)).
* `toSteps` — the `LyapStepsSetup` view; `xi_seq_eq_xi` — the trace's move is the learner's rule.
* `sweep_decrease` (D), `sum_abs_sq_le` (Cauchy–Schwarz), `sweep_decrease_abs` (D with `S k`).
* `control_per`, `sweep_start_excess_bound`, `sweep_control` (Ctl).
* `lyapSetup` — the `LyapSetup69` instance; `theorem_69_1` — Theorem 69.1.
* `residual_le_of_excess_lt` — `E x < τ` gives every `|f x j| < R′ + τ`; `theorem_69_1_residual` —
  Theorem 69.1 with that half, in `ε` form (`∀ j, |f (x k) j| < ε`).

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapEndToEndRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

noncomputable section

variable {m : ℕ}

example (F : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ)) (xstar : Fin m → ℝ)
    (lam Λe R : ℝ) (hm : 1 ≤ m) (hlam : 0 < lam) (hΛe : 0 < Λe) (hR : 0 < R)
    (descent_lemma : ∀ x y,
      F y ≤ F x + ∑ i, f x i * (y i - x i) + (Λe / 2) * (∑ i, (y i - x i) ^ 2))
    (strong_convex_lb : ∀ x y,
      F x + ∑ i, f x i * (y i - x i) + (lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ F y)
    (hmin : ∀ y, F xstar ≤ F y)
    (Λ Λ_off binf noise : ℝ) (hΛ : 0 < Λ) (hΛoff : 0 ≤ Λ_off) (hb : 0 ≤ binf)
    (hnoise : 0 ≤ noise) (hgap : 0 ≤ R - binf - noise)
    (coord_descent : ∀ (x : Fin m → ℝ) (j : Fin m) (Δ : ℝ),
      F (Function.update x j (x j + Δ)) ≤ F x + Δ * f x j + (Λ / 2) * Δ ^ 2)
    (Φhat : (Fin m → ℝ) → Fin m → ℝ)
    (bias_le : ∀ z j, |Φhat z j - f z j| ≤ binf + noise)
    (hκ : lam ≤ 8 * (2 * (m : ℝ) * Λ) * (1 + Λ_off / Λ) ^ 2)
    (x : ℕ → Fin m → ℝ) (query : ℕ → ℕ → Fin m → ℝ) (xi_seq : ℕ → Fin m → ℝ)
    (hstart : ∀ k, query k 0 = x k) (hnext : ∀ k, x (k + 1) = query k m)
    (step : ∀ (k : ℕ) (j : Fin m), query k ((j : ℕ) + 1) =
      Function.update (query k (j : ℕ)) j (query k (j : ℕ) j - xi_seq k j / Λ))
    (xi_rule : ∀ (k : ℕ) (j : Fin m), xi_seq k j =
      Real.sign (Φhat (query k (j : ℕ)) j) * max (|Φhat (query k (j : ℕ)) j| - R) 0)
    (lip : ∀ (k : ℕ) (j : Fin m), |f (query k (j : ℕ)) j - f (x k) j| ≤
      Λ_off * (Finset.sum (Finset.univ.filter (fun l : Fin m => l < j))
        fun l => |xi_seq k l|) / Λ) :
    SweepTrace m :=
  { F, f, xstar, lam, Λe, R, hm, hlam, hΛe, hR, descent_lemma, strong_convex_lb, hmin,
    Λ, Λ_off, binf, noise, hΛ, hΛoff, hb, hnoise, hgap, coord_descent, Φhat, bias_le, hκ,
    x, query, xi_seq, hstart, hnext, step, xi_rule, lip }

example (h : SweepTrace m) : LyapStepsSetup m := h.toSteps

example (h : SweepTrace m) (k : ℕ) (j : Fin m) :
    h.xi_seq k j = h.toSteps.xi (h.query k (j : ℕ)) j := h.xi_seq_eq_xi k j

example (h : SweepTrace m) (k : ℕ) :
    h.F (h.x (k + 1)) ≤ h.F (h.x k) - (∑ j, h.xi_seq k j ^ 2) / (2 * h.Λ) :=
  h.sweep_decrease k

example (h : SweepTrace m) (k : ℕ) :
    (∑ j, |h.xi_seq k j|) ^ 2 ≤ (m : ℝ) * ∑ j, h.xi_seq k j ^ 2 := h.sum_abs_sq_le k

example (h : SweepTrace m) (k : ℕ) :
    h.F (h.x (k + 1)) ≤ h.F (h.x k) - (∑ j, |h.xi_seq k j|) ^ 2 / (2 * (m : ℝ) * h.Λ) :=
  h.sweep_decrease_abs k

example (h : SweepTrace m) (k : ℕ) : ∀ j : Fin m,
    |h.f (h.x k) j| ≤ (h.R + h.binf + h.noise) + |h.xi_seq k j| +
      (h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| := h.control_per k

example (h : SweepTrace m) (k : ℕ) :
    (Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm⟩, Finset.mem_univ _⟩
        fun j => max (|h.f (h.x k) j| - (h.R + h.binf + h.noise)) 0) ≤
      (1 + h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| := h.sweep_start_excess_bound k

example (h : SweepTrace m) (k : ℕ) :
    h.excess (h.x k) ≤ (h.binf + h.noise) + (1 + h.Λ_off / h.Λ) * ∑ j, |h.xi_seq k j| :=
  h.sweep_control k

example (h : SweepTrace m) : LyapSetup69 := h.lyapSetup

example (h : SweepTrace m) {τ : ℝ} (hτ : 0 < τ) (hβ : 2 * (h.binf + h.noise) ≤ τ)
    (hR : h.R ≤ τ) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / τ ^ 2)) + 1,
      h.excess (h.x k) < τ := h.theorem_69_1 hτ hβ hR

example (h : SweepTrace m) (x : Fin m → ℝ) {τ : ℝ} (hτ : h.excess x < τ) :
    ∀ j, |h.f x j| < h.R + τ := h.residual_le_of_excess_lt x hτ

example (h : SweepTrace m) {τ ε : ℝ} (hτ : 0 < τ) (hβ : 2 * (h.binf + h.noise) ≤ τ)
    (hRt : h.R ≤ τ) (hε : h.R + τ ≤ ε) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / τ ^ 2)) + 1,
      ∀ j, |h.f (h.x k) j| < ε := h.theorem_69_1_residual hτ hβ hRt hε

end

end QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapEndToEndRegression
