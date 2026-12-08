import QuantumMachineLearning.QuantumBoltzmannTraining.PotentialLyapunov

/-! Strict consumer for the potential Lyapunov argument (the research draft):
both cores of `PotentialLyapunov`.

* The round-69 simplified core `LyapSetup` (potential `V`, per-sweep movement `S`, sweep-start
  excess `E`, the sweep inequalities `decrease`, `control`, the unconditional `lower`, the
  small-potential inequality `upper` with `Λe = Λ_eig`, and the arithmetic side condition `hc`),
  with the arithmetic helpers `den_pos`, `vstar_nonneg`, `rate_nonneg`, `one_sub_rate_nonneg`,
  the monotonicity `mono` and the movement bound `movement_bounded`, step 1 of the threshold
  argument `excess_large_above_threshold`, the closing step `excess_lt_of_potential`, the one-sweep
  contraction `contraction_above_threshold`, and the geometric decay `geometric_decay`.
* The round-70 faithful core `LyapSetup69` (Theorem 69.1 with the paper's constants: `m`,
  `A = 2 m Λ`, `γ`, `lam`, `Λe`, `β₀`, `R = R′`; `decrease` (3.4), `control` (3.6), the
  **conditional** `lower_cond` (3.8), `upper` (3.7), `hc`), with `den_pos`, `rate_pos`,
  `rate_nonneg`, `one_sub_rate_nonneg`, `mono`, `movement_bounded`, the one-sweep contraction
  `contraction_when_excess_large` (3.9), the closing step `small_potential_small_excess`, the
  analytic step `pow_contraction_bound` and the counting form `exists_lt_of_pow_bound`, and
  Theorem 69.1 itself as `existence`.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.PotentialLyapunovRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

/-! ### The round-69 simplified core -/

example (A γ lam β₀ Λe : ℝ) (hA : 0 < A) (hγ : 1 ≤ γ) (hlam : 0 < lam) (hβ₀ : 0 ≤ β₀)
    (hΛe : 0 < Λe) (V S E : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k) (hS : ∀ k, 0 ≤ S k)
    (hE : ∀ k, 0 ≤ E k)
    (decrease : ∀ k, V (k + 1) ≤ V k - S k ^ 2 / A)
    (control : ∀ k, E k ≤ β₀ + γ * S k)
    (lower : ∀ k, lam * V k / 2 ≤ E k ^ 2)
    (upper : ∀ k, E k ^ 2 ≤ 2 * Λe * V k)
    (hc : lam ≤ 8 * A * γ ^ 2) : LyapSetup :=
  { A, γ, lam, β₀, Λe, hA, hγ, hlam, hβ₀, hΛe, V, S, E, hV, hS, hE, decrease, control, lower,
    upper, hc }

example (h : LyapSetup) : 0 < 8 * h.A * h.γ ^ 2 := h.den_pos

example (h : LyapSetup) : 0 ≤ 8 * h.β₀ ^ 2 / h.lam := h.vstar_nonneg

example (h : LyapSetup) : 0 ≤ h.lam / (8 * h.A * h.γ ^ 2) := h.rate_nonneg

example (h : LyapSetup) : 0 ≤ 1 - h.lam / (8 * h.A * h.γ ^ 2) := h.one_sub_rate_nonneg

example (h : LyapSetup) (k : ℕ) : h.V (k + 1) ≤ h.V k := h.mono k

example (h : LyapSetup) (k : ℕ) : (h.S k) ^ 2 ≤ h.A * h.V k := h.movement_bounded k

example (h : LyapSetup) {k : ℕ} (hv : 8 * h.β₀ ^ 2 / h.lam ≤ h.V k) :
    2 * h.β₀ ≤ h.E k := h.excess_large_above_threshold hv

example (h : LyapSetup) {k : ℕ} {τ : ℝ} (hτ : 0 < τ) (hv : h.V k < τ ^ 2 / (2 * h.Λe)) :
    h.E k < τ := h.excess_lt_of_potential hτ hv

example (h : LyapSetup) {k : ℕ} (hv : 8 * h.β₀ ^ 2 / h.lam ≤ h.V k) :
    h.V (k + 1) ≤ (1 - h.lam / (8 * h.A * h.γ ^ 2)) * h.V k :=
  h.contraction_above_threshold hv

example (h : LyapSetup) {k : ℕ} : ∀ n : ℕ, h.V (k + n) ≤ max (8 * h.β₀ ^ 2 / h.lam)
    ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ n * h.V k) := h.geometric_decay

/-! ### The round-70 faithful core: Theorem 69.1 -/

example (m A γ lam Λe β₀ R : ℝ) (hm : 1 ≤ m) (hA : 0 < A) (hγ : 1 ≤ γ) (hlam : 0 < lam)
    (hΛe : 0 < Λe) (hβ : 0 ≤ β₀) (hR : 0 < R) (V S E : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (hS : ∀ k, 0 ≤ S k) (hE : ∀ k, 0 ≤ E k)
    (decrease : ∀ k, V (k + 1) ≤ V k - S k ^ 2 / A)
    (control : ∀ k, E k ≤ β₀ + γ * S k)
    (lower_cond : ∀ k, R ≤ E k → lam * V k / (2 * m) ≤ E k ^ 2)
    (upper : ∀ k, E k ^ 2 ≤ 2 * Λe * V k)
    (hc : lam ≤ 8 * A * γ ^ 2) : LyapSetup69 :=
  { m, A, γ, lam, Λe, β₀, R, hm, hA, hγ, hlam, hΛe, hβ, hR, V, S, E, hV, hS, hE, decrease,
    control, lower_cond, upper, hc }

example (h : LyapSetup69) : 0 < 8 * h.m * h.A * h.γ ^ 2 := h.den_pos

example (h : LyapSetup69) : 0 < h.lam / (8 * h.m * h.A * h.γ ^ 2) := h.rate_pos

example (h : LyapSetup69) : 0 ≤ h.lam / (8 * h.m * h.A * h.γ ^ 2) := h.rate_nonneg

example (h : LyapSetup69) : 0 ≤ 1 - h.lam / (8 * h.m * h.A * h.γ ^ 2) := h.one_sub_rate_nonneg

example (h : LyapSetup69) (k : ℕ) : h.V (k + 1) ≤ h.V k := h.mono k

example (h : LyapSetup69) (k : ℕ) : (h.S k) ^ 2 ≤ h.A * h.V k := h.movement_bounded k

example (h : LyapSetup69) {k : ℕ} (hβ : 2 * h.β₀ ≤ h.E k) (hR : h.R ≤ h.E k) :
    h.V (k + 1) ≤ (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) * h.V k :=
  h.contraction_when_excess_large hβ hR

example (h : LyapSetup69) {k : ℕ} {τ : ℝ} (hτ : 0 < τ) (hv : h.V k < τ ^ 2 / (2 * h.Λe)) :
    h.E k < τ := h.small_potential_small_excess hτ hv

example (h : LyapSetup69) {τ : ℝ} (hτ : 0 < τ) :
    2 * h.Λe * h.V 0 * (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^
        (Nat.ceil ((8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log (2 * h.Λe * h.V 0 / τ ^ 2)) + 1)
      < τ ^ 2 := h.pow_contraction_bound hτ

example (h : LyapSetup69) {τ : ℝ} {n : ℕ} (hτ : 0 < τ) (hβ : 2 * h.β₀ ≤ τ) (hR : h.R ≤ τ)
    (hn : 2 * h.Λe * h.V 0 * (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ n < τ ^ 2) :
    ∃ k ≤ n, h.E k < τ := h.exists_lt_of_pow_bound hτ hβ hR hn

example (h : LyapSetup69) {τ : ℝ} (hτ : 0 < τ) (hβ : 2 * h.β₀ ≤ τ) (hR : h.R ≤ τ) :
    ∃ k ≤ Nat.ceil ((8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log (2 * h.Λe * h.V 0 / τ ^ 2)) + 1,
      h.E k < τ := h.existence hτ hβ hR

end QuantumMachineLearningTests.QuantumBoltzmannTraining.PotentialLyapunovRegression
