import QuantumMachineLearning.QuantumBoltzmannTraining.QbmLossModel

/-! Strict consumer for `QbmLossModel` (the research draft, round 74): the
fully visible Pauli–Gibbs model, its relative-entropy loss, and the operator-level facts (Q1)–(Q5)
behind Theorems 69.1 / 70.1.

* `QbmModel` — the model: `d`, `m`, `β > 0`, the target `τ`, the Pauli strings `P_j` (Hermitian,
  `P_j ^ 2 = 1`, `Tr (P_j P_l) = 0` for `j ≠ l`), the Gibbs family `ρ_θ` with its Hamiltonian,
  partition function and definition `ρ_θ = Z(θ)⁻¹ exp(−β H(θ))`, the target's `p_τ = λ_min(τ) > 0`,
  the eigenvalue data `lmin θ = λ_min(ρ_θ)`, the moments `μ_j(ρ_θ)`, `μ_j(τ)`, and the operator
  facts (Q1)–(Q5) as fields with their paper references;
* `quadForm`, `nrm1`, `nrm2sq` — the quadratic form `uᵀ C u`, `‖u‖₁`, `‖u‖₂²`;
* `lamBall`, `lamOff`, `lamEig` — the constants `β ^ 2 e^{−2βr}`, `β ^ 2`, `m β ^ 2`;
* `nrm1_nonneg`, `nrm2sq_nonneg` — nonnegativity of the two norms;
* `P_trace_sq` — `Tr(P_j ^ 2) = d`, derived from the Pauli axioms;
* `rho_trace` — `Tr ρ_θ = 1`, derived from the Gibbs definition and `Z(θ) ≠ 0`;
* `quadForm_smul` — linearity of the quadratic form in the matrix;
* `quadForm_cov_le_nrm1_sq` — from `|Cov_jl| ≤ 1`: `uᵀ Cov_θ u ≤ ‖u‖₁ ^ 2`;
* `nrm1_sq_le_card_mul_nrm2sq` — `‖u‖₁ ^ 2 ≤ m ‖u‖₂ ^ 2` (Cauchy–Schwarz), so `‖Cov‖ ≤ m`;
* `lam_factor_ge` — (Q4) on the ball: `exp(−2βr) ≤ d λ_min(ρ_θ)` when `‖θ‖₁ ≤ r`;
* `quadForm_hess` — `uᵀ ∇²S′(θ) u = β ^ 2 uᵀ Cov_θ u` from (Q2);
* `qbm_strong_convex_on_ball` — `β ^ 2 e^{−2βr} ‖u‖₂² ≤ uᵀ ∇²S′(θ) u ≤ m β ^ 2 ‖u‖₂²` on the
  ball `{‖θ‖₁ ≤ r}` (Corollary 73.3e);
* `qbm_bounds` — the constants `0 < lam ≤ Λ_off ≤ Λ_eig` and the two ball bounds, i.e. the values
  `LyapBoundsSetup` (`lam`, `Λe`) and `LyapStepsSetup` (`Λ`, `Λ_off`) need;
* `S_tau` — `S(τ) = −Tr(τ log τ)` from the abstract `logm`;
* `lossS` — the loss in closed form, `β Σ_j θ_j μ_j(τ) + log Z(θ) − S(τ)`;
* `lamOff_eq` — `Λ_off = β ^ 2` and `|∂_jl S′(θ)| ≤ β ^ 2` for every `θ, j, l`;
* the Q1 example restates `grad θ j = β (μ_j(τ) − μ_j(ρ_θ))`, the round-76 sign (i.e. `∂_j lossS`);
* `logMean_ge_min` — the scalar input of (Q3): `min a b ≤ (a − b)/(log a − log b)`.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators
open Real

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.QbmLossModelRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

/-- The model itself: every field with its literal type. -/
example (d m : ℕ) (β : ℝ)
    (logm : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (expm : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (tau : Matrix (Fin d) (Fin d) ℂ)
    (rho : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (H : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (Z : (Fin m → ℝ) → ℂ)
    (hd : 0 < d) (hm : 0 < m) (hβ : 0 < β)
    (P_herm : ∀ j : Fin m, conjTranspose (P j) = P j)
    (P_sq : ∀ j : Fin m, P j * P j = (1 : Matrix (Fin d) (Fin d) ℂ))
    (P_orth : ∀ j l : Fin m, j ≠ l → (P j * P l).trace = 0)
    (H_def : ∀ θ : Fin m → ℝ, H θ = ∑ j, (θ j : ℂ) • P j)
    (Z_def : ∀ θ : Fin m → ℝ, Z θ = (expm (-(β : ℂ) • H θ)).trace)
    (Z_ne_zero : ∀ θ : Fin m → ℝ, Z θ ≠ 0)
    (rho_gibbs : ∀ θ : Fin m → ℝ, rho θ = (Z θ)⁻¹ • expm (-(β : ℂ) • H θ))
    (rho_herm : ∀ θ : Fin m → ℝ, conjTranspose (rho θ) = rho θ)
    (tau_herm : conjTranspose tau = tau)
    (tau_trace : tau.trace = 1)
    (ptau : ℝ) (ptau_pos : 0 < ptau)
    (lmin : (Fin m → ℝ) → ℝ) (lmin_pos : ∀ θ : Fin m → ℝ, 0 < lmin θ)
    (mu : (Fin m → ℝ) → Fin m → ℝ) (muTarget : Fin m → ℝ)
    (mu_def : ∀ (θ : Fin m → ℝ) (j : Fin m), mu θ j = ((rho θ * P j).trace).re)
    (muTarget_def : ∀ j : Fin m, muTarget j = ((tau * P j).trace).re)
    (grad : (Fin m → ℝ) → Fin m → ℝ)
    (grad_formula : ∀ (θ : Fin m → ℝ) (j : Fin m), grad θ j = β * (muTarget j - mu θ j))
    (cov : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hess : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hess_formula : ∀ θ : Fin m → ℝ, hess θ = β ^ 2 • cov θ)
    (cov_lower : ∀ (θ : Fin m → ℝ) (u : Fin m → ℝ),
      (d : ℝ) * lmin θ * nrm2sq u ≤ quadForm (cov θ) u)
    (cov_entry : ∀ (θ : Fin m → ℝ) (j l : Fin m), |cov θ j l| ≤ 1)
    (rho_lmin_lower : ∀ θ : Fin m → ℝ, (d : ℝ)⁻¹ * exp (-(2 * β) * nrm1 θ) ≤ lmin θ)
    (mu_bound : ∀ (θ : Fin m → ℝ) (j : Fin m), |mu θ j| ≤ 1)
    (muTarget_bound : ∀ j : Fin m, |muTarget j| ≤ 1) : QbmModel d m β :=
  { logm, expm, tau, rho, P, H, Z, hd, hm, hβ, P_herm, P_sq, P_orth, H_def, Z_def, Z_ne_zero,
    rho_gibbs, rho_herm, tau_herm, tau_trace, ptau, ptau_pos, lmin, lmin_pos, mu, muTarget,
    mu_def, muTarget_def, grad, grad_formula, cov, hess, hess_formula, cov_lower, cov_entry,
    rho_lmin_lower, mu_bound, muTarget_bound }

/-- The quadratic form `uᵀ C u = ∑_j ∑_l u_j u_l C_jl`. -/
example {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadForm C u = ∑ j, ∑ l, u j * u l * C j l := rfl

/-- `‖u‖₁ = ∑_j |u_j|`. -/
example {m : ℕ} (u : Fin m → ℝ) : nrm1 u = ∑ j, |u j| := rfl

/-- `‖u‖₂² = ∑_j u_j ^ 2`. -/
example {m : ℕ} (u : Fin m → ℝ) : nrm2sq u = ∑ j, u j ^ 2 := rfl

/-- `λ_min` on the ball: `β ^ 2 e^{−2βr}`. -/
example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) (r : ℝ) :
    lamBall M r = β ^ 2 * exp (-(2 * β) * r) := rfl

/-- `Λ = Λ_off = β ^ 2`. -/
example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) : lamOff M = β ^ 2 := rfl

/-- `Λ_eig = m β ^ 2`. -/
example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) : lamEig M = (m : ℝ) * β ^ 2 := rfl

example {m : ℕ} (u : Fin m → ℝ) : 0 ≤ nrm1 u := nrm1_nonneg u

example {m : ℕ} (u : Fin m → ℝ) : 0 ≤ nrm2sq u := nrm2sq_nonneg u

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) (j : Fin m) :
    (M.P j * M.P j).trace = (d : ℂ) := P_trace_sq M j

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) (θ : Fin m → ℝ) : (M.rho θ).trace = 1 :=
  rho_trace M θ

example {m : ℕ} (c : ℝ) (C : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadForm (c • C) u = c * quadForm C u := quadForm_smul c C u

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) (θ : Fin m → ℝ) (u : Fin m → ℝ) :
    quadForm (M.cov θ) u ≤ nrm1 u ^ 2 := quadForm_cov_le_nrm1_sq M θ u

example {m : ℕ} (u : Fin m → ℝ) : nrm1 u ^ 2 ≤ (m : ℝ) * nrm2sq u :=
  nrm1_sq_le_card_mul_nrm2sq u

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) {r : ℝ} {θ : Fin m → ℝ} (hθ : nrm1 θ ≤ r) :
    exp (-(2 * β) * r) ≤ (d : ℝ) * M.lmin θ := lam_factor_ge M hθ

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) (θ : Fin m → ℝ) (u : Fin m → ℝ) :
    quadForm (M.hess θ) u = β ^ 2 * quadForm (M.cov θ) u := quadForm_hess M θ u

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) {r : ℝ} {θ : Fin m → ℝ} (hθ : nrm1 θ ≤ r)
    (u : Fin m → ℝ) :
    β ^ 2 * exp (-(2 * β) * r) * nrm2sq u ≤ quadForm (M.hess θ) u ∧
      quadForm (M.hess θ) u ≤ (m : ℝ) * β ^ 2 * nrm2sq u :=
  qbm_strong_convex_on_ball M hθ u

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) {r : ℝ} (hr : 0 ≤ r) :
    0 < lamBall M r ∧ lamBall M r ≤ lamOff M ∧ lamOff M ≤ lamEig M ∧
      (∀ (θ : Fin m → ℝ), nrm1 θ ≤ r →
        ∀ u : Fin m → ℝ, lamBall M r * nrm2sq u ≤ quadForm (M.hess θ) u) ∧
      (∀ (θ : Fin m → ℝ) (u : Fin m → ℝ),
        quadForm (M.hess θ) u ≤ lamEig M * nrm2sq u) :=
  qbm_bounds M hr

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) :
    S_tau M = -((M.tau * M.logm M.tau).trace).re := rfl

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) (θ : Fin m → ℝ) :
    lossS M θ = β * (∑ j, θ j * M.muTarget j) + Real.log ((M.Z θ).re) - S_tau M := rfl

/-- (Q1) with the round-76 sign: `grad θ j = β (μ_j(τ) − μ_j(ρ_θ))`, i.e. `∂_j lossS`. -/
example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) (θ : Fin m → ℝ) (j : Fin m) :
    M.grad θ j = β * (M.muTarget j - M.mu θ j) := M.grad_formula θ j

example {d m : ℕ} {β : ℝ} (M : QbmModel d m β) :
    lamOff M = β ^ 2 ∧ ∀ (θ : Fin m → ℝ) (j l : Fin m), |M.hess θ j l| ≤ lamOff M :=
  lamOff_eq M

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    min a b ≤ (a - b) / (log a - log b) := logMean_ge_min ha hb hab

end QuantumMachineLearningTests.QuantumBoltzmannTraining.QbmLossModelRegression
