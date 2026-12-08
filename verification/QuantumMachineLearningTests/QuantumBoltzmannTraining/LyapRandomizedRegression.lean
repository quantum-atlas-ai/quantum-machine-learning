import QuantumMachineLearning.QuantumBoltzmannTraining.LyapRandomized

/-! Strict consumer for the round-88 randomized-sweep contraction core (`LyapRandomized`,
the research draft).

It restates, literally and independently of the source:

* the structure `RandLyapSetup` (the ledger `m`, `Λ`, `lam = λ_min`, `Λe = Λ_eig`, `Γ`, `β₀`, `R` with
  `2 β₀ ≤ R` and the side condition `lam ≤ 2 m Λ`; the sequences `V`, `S`, `E`, `G = ‖f‖²`, `Eξ`; the
  nonnegativities; and the four inequalities (i) `expect_decrease`, (ii) `drift`, (iii)
  `lower_cond`/`upper`, (iv) `bulk` + `grad`, plus the linear part `linear_decrease` of (2.1) and the
  Cauchy–Schwarz step `jensen`);
* the constants `Bg`, `cF`, `floorConst`, `Vflat`, `rho`, `tau`, `delta`, `Venter`, `KbArg`, `Kb`,
  `Kend`, `KF`, `cBudget`, by their defining equations;
* the arithmetic helpers `Bg_pos`, `cF_pos`, `cF_le_one`, `one_sub_cF_nonneg`, `floorConst_pos`,
  `Vflat_pos`, `Vflat_eq`, `tau_pos`, `delta_pos`, `Venter_pos`, `rho_nonneg`, `beta_le_half_tau`,
  `Bg_le_three_halves`;
* the expectation contraction (Lemma 88.4, (2.9)) `contraction_in_expectation`, the `(i) + (ii) +
  (iii)` budget chain `contraction_above_threshold` together with the rate comparison
  `cBudget_le_cF`, the small-potential step `small_potential_small_excess`;
* the geometric decay `geo_decay` and its consequence `Kb_entry` (the Markov event of (2.10));
* the endgame budget `bad_sweep_decrease` (Lemma 88.5, (2.13)), its counting form
  `exists_below_of_start`, and Theorem 88.1 (3.1) as `existence`;
* the paper's closed forms `Kend_eq` and `Kend_le_thirtysix` for the endgame clock.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapRandomizedRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

/-! ### The structure: ledger, sequences and the four inequalities -/

example (m Λ lam Λe Γ β₀ R : ℝ) (hm : 1 ≤ m) (hΛ : 0 < Λ) (hlam : 0 < lam) (hΛe : 0 < Λe)
    (hΓ : 1 ≤ Γ) (hβ : 0 ≤ β₀) (hR : 0 < R) (hβR : 2 * β₀ ≤ R) (hc : lam ≤ 2 * m * Λ)
    (V S E G Eξ : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k) (hS : ∀ k, 0 ≤ S k) (hE : ∀ k, 0 ≤ E k)
    (hG : ∀ k, 0 ≤ G k) (hEξ : ∀ k, 0 ≤ Eξ k)
    (expect_decrease : ∀ k, V (k + 1) ≤ V k - Eξ k / (2 * Λ))
    (jensen : ∀ k, (S k) ^ 2 / m ≤ Eξ k)
    (drift : ∀ k, E k ≤ β₀ + Γ * S k)
    (lower_cond : ∀ k, R ≤ E k → lam * V k / (2 * m) ≤ (E k) ^ 2)
    (upper : ∀ k, (E k) ^ 2 ≤ 2 * Λe * V k)
    (linear_decrease : ∀ k, (R - β₀) * S k / Λ ≤ V k - V (k + 1))
    (bulk : ∀ k, (1 / (2 * Λ)) * (G k / (2 * m) - (R + β₀) ^ 2) ≤ V k - V (k + 1))
    (grad : ∀ k, 2 * lam * V k ≤ G k) : RandLyapSetup :=
  { m, Λ, lam, Λe, Γ, β₀, R, hm, hΛ, hlam, hΛe, hΓ, hβ, hR, hβR, hc, V, S, E, G, Eξ, hV, hS,
    hE, hG, hEξ, expect_decrease, jensen, drift, lower_cond, upper, linear_decrease, bulk, grad }

/-! ### The constants, by their defining equations -/

example (h : RandLyapSetup) : h.Bg = h.R + h.β₀ := rfl

example (h : RandLyapSetup) : h.cF = h.lam / (2 * h.m * h.Λ) := rfl

example (h : RandLyapSetup) : h.floorConst = h.Bg ^ 2 / (2 * h.Λ) := rfl

example (h : RandLyapSetup) : h.Vflat = h.floorConst / h.cF := rfl

example (h : RandLyapSetup) : h.rho = h.R - h.β₀ := rfl

example (h : RandLyapSetup) : h.tau = h.R := rfl

example (h : RandLyapSetup) : h.delta = h.tau ^ 2 / (4 * h.Γ * h.Λ) := rfl

example (h : RandLyapSetup) : h.Venter = 4 * h.Vflat := rfl

example (h : RandLyapSetup) : h.KbArg = (1 / h.cF) * Real.log (2 * h.V 0 / h.Vflat) := rfl

example (h : RandLyapSetup) : h.Kb = Nat.ceil h.KbArg + 1 := rfl

example (h : RandLyapSetup) : h.Kend = Nat.ceil (h.Venter / h.delta) + 1 := rfl

example (h : RandLyapSetup) : h.KF = h.Kb + h.Kend := rfl

example (h : RandLyapSetup) : h.cBudget = h.lam / (16 * h.Λ * h.Γ ^ 2 * h.m ^ 2) := rfl

/-! ### The arithmetic helpers -/

example (h : RandLyapSetup) : 0 < h.Bg := h.Bg_pos

example (h : RandLyapSetup) : 0 < h.cF := h.cF_pos

example (h : RandLyapSetup) : h.cF ≤ 1 := h.cF_le_one

example (h : RandLyapSetup) : 0 ≤ 1 - h.cF := h.one_sub_cF_nonneg

example (h : RandLyapSetup) : 0 < h.floorConst := h.floorConst_pos

example (h : RandLyapSetup) : 0 < h.Vflat := h.Vflat_pos

example (h : RandLyapSetup) : h.Vflat = h.m * h.Bg ^ 2 / h.lam := h.Vflat_eq

example (h : RandLyapSetup) : 0 < h.tau := h.tau_pos

example (h : RandLyapSetup) : 0 < h.delta := h.delta_pos

example (h : RandLyapSetup) : 0 < h.Venter := h.Venter_pos

example (h : RandLyapSetup) : 0 ≤ h.rho := h.rho_nonneg

example (h : RandLyapSetup) : h.β₀ ≤ h.tau / 2 := h.beta_le_half_tau

example (h : RandLyapSetup) : h.Bg ≤ 3 * h.tau / 2 := h.Bg_le_three_halves

/-! ### The two contractions and the closing step -/

example (h : RandLyapSetup) (k : ℕ) :
    h.V (k + 1) ≤ (1 - h.cF) * h.V k + h.floorConst := h.contraction_in_expectation k

example (h : RandLyapSetup) {k : ℕ} (hβ : 2 * h.β₀ ≤ h.E k) (hR : h.R ≤ h.E k) :
    h.V (k + 1) ≤ (1 - h.cBudget) * h.V k := h.contraction_above_threshold hβ hR

example (h : RandLyapSetup) : h.cBudget ≤ h.cF := h.cBudget_le_cF

example (h : RandLyapSetup) {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (hv : h.V k < σ ^ 2 / (2 * h.Λe)) :
    h.E k < σ := h.small_potential_small_excess hσ hv

/-! ### Geometric decay and the Markov event of (2.10) -/

example (h : RandLyapSetup) (n : ℕ) :
    h.V n ≤ (1 - h.cF) ^ n * h.V 0 + h.Vflat := h.geo_decay n

example (h : RandLyapSetup) : h.V h.Kb ≤ h.Venter := h.Kb_entry

/-! ### The endgame budget and Theorem 88.1 -/

example (h : RandLyapSetup) {k : ℕ} (hbad : h.tau ≤ h.E k) :
    h.V (k + 1) ≤ h.V k - h.delta := h.bad_sweep_decrease hbad

example (h : RandLyapSetup) {k₀ : ℕ} (hk : h.V k₀ ≤ h.Venter) :
    ∃ k, k₀ ≤ k ∧ k ≤ k₀ + h.Kend ∧ h.E k < h.tau := h.exists_below_of_start hk

example (h : RandLyapSetup) : ∃ k ≤ h.KF, h.E k < h.tau := h.existence

example (h : RandLyapSetup) :
    h.Kend = Nat.ceil (16 * h.Γ * h.m * (h.Λ / h.lam) * (h.Bg / h.tau) ^ 2) + 1 := h.Kend_eq

example (h : RandLyapSetup) :
    h.Kend ≤ Nat.ceil (36 * h.Γ * h.m * (h.Λ / h.lam)) + 1 := h.Kend_le_thirtysix

end QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapRandomizedRegression
