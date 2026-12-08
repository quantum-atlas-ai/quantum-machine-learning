import QuantumMachineLearning.QuantumBoltzmannTraining.CertificateTrigger

/-! Strict consumer for the certificate stopping rule of Theorem 70.1
(the research draft, round 74): every declaration of `CertificateTrigger`.

* The data `TriggerSetup`: all `SweepTrace` fields (`F`, `f`, `xstar`, `lam`, `Λe`, `R`, `hm`,
  `hlam`, `hΛe`, `hR`, `descent_lemma`, `strong_convex_lb`, `hmin`, `Λ`, `Λ_off`, `binf`, `noise`,
  `hΛ`, `hΛoff`, `hb`, `hnoise`, `hgap`, `coord_descent`, `Φhat`, `bias_le`, `hκ`, `x`, `query`,
  `xi_seq`, `hstart`, `hnext`, `step` (T1), `xi_rule` (T2), `lip` (T3)) plus the reported residual
  `est` with its accuracy `est_le` **at the sweep heads** (`∀ k j`), the target `ε` with `hε`, the ledger `hρ`
  (`2 (b∞ + g) ≤ ε` and `b∞ + g ≤ ε/6`) and the band condition `hband` (`R ≤ ε₀/2`).
* The ledger definitions `rho` (`ρ := b∞ + g`), `eps0` (`ε₀ := ε - 2ρ`), `tau0` (`τ₀ := ε₀/2`),
  `theta` (`θ := ε - ρ`), the views `excess` and `V`, and the identities `rho_eq`, `eps0_le_eps`.
* `Cert` — the rule `Cert y θ ↔ ∀ j, |est y j| ≤ θ`.
* `cert_sound` — Proposition 50(B), pointwise: `Cert y θ` and `|est - f| ≤ ρ` at `y` give
  `|f_j y| ≤ θ + ρ`; `cert_sound_at_head` — the same at a head, from `est_le`.
* `trigger_of_small_excess` — excess below `τ₀` at a head gives `Cert` there with `θ = ε - ρ`.
* `trigger_within` — the certificate passes at a head among the first `K(ε₀)` of Theorem 69.1.
* `theorem_70_1` — that head both passes the certificate and has `∀ j, |f_j| ≤ ε`.
* `cert_at_sweep_end` — a head of sweep `k ≥ 1` is the end of sweep `k - 1`
  (`x k = query (k-1) m`), so `Cert` at the head is `Cert` at a sweep end.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.CertificateTriggerRegression

open QuantumMachineLearning.QuantumBoltzmannTraining
open QuantumMachineLearning.QuantumBoltzmannTraining.TriggerSetup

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
        fun l => |xi_seq k l|) / Λ)
    (est : (Fin m → ℝ) → Fin m → ℝ)
    (est_le : ∀ k j, |est (x k) j - f (x k) j| ≤ binf + noise)
    (ε : ℝ) (hε : 0 < ε)
    (hρ : 2 * (binf + noise) ≤ ε ∧ binf + noise ≤ ε / 6)
    (hband : R ≤ (ε - 2 * (binf + noise)) / 2) :
    TriggerSetup m :=
  { F, f, xstar, lam, Λe, R, hm, hlam, hΛe, hR, descent_lemma, strong_convex_lb, hmin,
    Λ, Λ_off, binf, noise, hΛ, hΛoff, hb, hnoise, hgap, coord_descent, Φhat, bias_le, hκ,
    x, query, xi_seq, hstart, hnext, step, xi_rule, lip, est, est_le, ε, hε, hρ, hband }

example (h : TriggerSetup m) : h.rho = h.binf + h.noise := h.rho_eq

example (h : TriggerSetup m) : h.eps0 = h.ε - 2 * h.rho := rfl

example (h : TriggerSetup m) : h.tau0 = h.eps0 / 2 := rfl

example (h : TriggerSetup m) : h.theta = h.ε - h.rho := rfl

example (h : TriggerSetup m) : h.eps0 ≤ h.ε := h.eps0_le_eps

example (h : TriggerSetup m) (y : Fin m → ℝ) (θ : ℝ) :
    Cert h y θ ↔ ∀ j, |h.est y j| ≤ θ := Iff.rfl

example (h : TriggerSetup m) {y : Fin m → ℝ} {θ : ℝ}
    (hacc : ∀ j, |h.est y j - h.f y j| ≤ h.rho) (hc : Cert h y θ) :
    ∀ j, |h.f y j| ≤ θ + h.rho := h.cert_sound hacc hc

example (h : TriggerSetup m) (k : ℕ) {θ : ℝ} (hc : Cert h (h.x k) θ) :
    ∀ j, |h.f (h.x k) j| ≤ θ + h.rho := h.cert_sound_at_head k hc

example (h : TriggerSetup m) (k : ℕ) (hsmall : h.excess (h.x k) < h.tau0) :
    Cert h (h.x k) h.theta := h.trigger_of_small_excess k hsmall

example (h : TriggerSetup m) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / h.tau0 ^ 2)) + 1,
      Cert h (h.x k) h.theta := h.trigger_within

example (h : TriggerSetup m) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / h.tau0 ^ 2)) + 1,
      Cert h (h.x k) h.theta ∧ ∀ j, |h.f (h.x k) j| ≤ h.ε := h.theorem_70_1

example (h : TriggerSetup m) {k : ℕ} (hk : 0 < k) (hc : Cert h (h.x k) h.theta) :
    Cert h (h.query (k - 1) m) h.theta := h.cert_at_sweep_end hk hc

end

end QuantumMachineLearningTests.QuantumBoltzmannTraining.CertificateTriggerRegression
