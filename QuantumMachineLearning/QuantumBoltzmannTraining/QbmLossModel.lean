module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# The fully visible Pauli–Gibbs model and the operator facts behind Theorems 69.1 / 70.1
(round 74; round 75 adds the loss `lossS` and `lamOff_eq`; round 76 fixes the sign of `grad`)

Research drafts: round 40 §4 (gradient and Hessian of the relative-entropy loss of an exponential
family), round 69 Corollary 69.4, round 70 Lemmas 70.2–70.3, round 73 (the constants used by
Theorem 69.1).

## The model

`d × d` density matrices, a target `τ` with `Tr τ = 1` and `λ_min(τ) = p_τ > 0`, Pauli strings
`P_1, …, P_m` (Hermitian, `P_j ^ 2 = 1`, pairwise orthogonal `Tr (P_j P_l) = d δ_jl`), and the Gibbs
family `ρ_θ = exp(−β Σ_j θ_j P_j) / Z(θ)`, `Z(θ) = Tr exp(−β Σ_j θ_j P_j)`. The loss is

`S′(θ) = D(τ‖ρ_θ) = −Tr(τ log ρ_θ) + Tr(τ log τ)`.

Round 75 adds it as a definition (`lossS`), in the closed form of round 40 §4,
`S′(θ) = β Σ_j θ_j μ_j(τ) + log Z(θ) − S(τ)` with `S(τ) = −Tr(τ log τ)` (`S_tau`, built from the
abstract `logm`). The definitions add no field and leave every statement below untouched.

The matrix logarithm and exponential are abstract (`logm`, `expm`): only their Gibbs identity is
used. `lmin θ` is `λ_min(ρ_θ)` and `ptau` is `λ_min(τ)`, i.e. the eigenvalue data is carried
abstractly as well; the covariance `cov θ` is the Kubo–Mori (BKM) covariance matrix, a field.

## The operator facts, as fields with their paper references

* (Q1) `grad_formula`: `∇_j S′(θ) = β (μ_j(τ) − μ_j(ρ_θ))`, `μ_j(ρ) = Tr(ρ P_j)` — round 40 §4
  (Duhamel / the derivative formula `d/dθ_j Tr τ log ρ_θ = β (μ_j(ρ_θ) − μ_j(τ))`). **Field.**
  Correction (round 76): the gradient field previously had the opposite sign to lossS (internal assessment,
  problem 1). `β (μ_j(τ) − μ_j(ρ_θ))` is `∂_j lossS`, whose derivation still needs
  `d/dθ_j log Z = −β μ_j(ρ_θ)`; the Hessian `hess` is unchanged, the second derivative being
  sign-insensitive.
* (Q2) `hess_formula`: `∇²S′(θ) = β ^ 2 • Cov_θ` with
  `Cov_jl = ∫_0^1 Tr(ρ_θ^t P_j ρ_θ^{1−t} P_l) dt − μ_j μ_l` — round 40 §4, BKM. **Field.**
* (Q3) `cov_lower`: `Cov_θ ⪰ d λ_min(ρ_θ) 1`, i.e. `d λ_min(ρ_θ) ‖v‖₂² ≤ vᵀ Cov_θ v` — Lemma 70.2
  (= round 10 Lemma 32). **Field** for the matrix statement. Its scalar input, the statement that
  the logarithmic mean dominates the minimum, `min a b ≤ (a − b)/(log a − log b)`, is **proved**
  here as `logMean_ge_min`; `KuboMoriScalar.abs_log_sub_le_abs_sub_div_min` is the dual scalar
  bound `ℓ(a, b) ≤ 1/min a b`. What the field still contains: diagonalising `ρ_θ`, expanding
  `Cov_θ` in that eigenbasis into the BKM weights `(p_k − p_l)/(log p_k − log p_l)`, applying the
  scalar lemma termwise, and exchanging the sum with the integral.
* (Q3′) `cov_entry`: `|Cov_jl| ≤ 1` — round 70 Lemma 70.2 (entries are expectations of
  `±1`-spectrum Pauli strings). **Field.**
* (Q4) `rho_lmin_lower`: `λ_min(ρ_θ) ≥ d⁻¹ exp(−2β‖θ‖₁)` — Lemma 70.3. **Field.** The step from
  it to the constant `λ_min = β ^ 2 e^{−2βr}` on the ball `{‖θ‖₁ ≤ r}` is **proved**
  (`lam_factor_ge`, then `qbm_strong_convex_on_ball`).
* (Q5) `mu_bound`, `muTarget_bound`: `|μ_j| ≤ 1` — the spectrum of a Pauli string is `±1`.
  **Fields.**

## Proved here

* `quadForm_smul` — the quadratic form is linear in the matrix;
* `quadForm_cov_le_nrm1_sq` — from `|Cov_jl| ≤ 1`: `vᵀ Cov_θ v ≤ ‖v‖₁²` (the step
  `uᵀ Cov u ≤ Σ_j Σ_l |u_j| |u_l| ≤ ‖u‖₁²` of the upper bound);
* `nrm1_sq_le_card_mul_nrm2sq` — `‖u‖₁² ≤ m ‖u‖₂²` (Cauchy–Schwarz), so `‖Cov‖ ≤ m`;
* `lam_factor_ge` — (Q4) at a point of the ball: `exp(−2βr) ≤ d λ_min(ρ_θ)`;
* `quadForm_hess` — `uᵀ ∇²S′(θ) u = β ^ 2 uᵀ Cov_θ u`, from (Q2);
* `qbm_strong_convex_on_ball` — on `{‖θ‖₁ ≤ r}`,
  `β ^ 2 e^{−2βr} ‖u‖₂² ≤ uᵀ ∇²S′(θ) u ≤ m β ^ 2 ‖u‖₂²` (Corollary 73.3e), from (Q2), (Q3), (Q4)
  and (Q3′);
* `qbm_bounds` — the constants `lam = β ^ 2 e^{−2βr}`, `Λ = Λ_off = β ^ 2`,
  `Λ_eig = m β ^ 2` with `0 < lam ≤ Λ_off ≤ Λ_eig` and the two ball bounds. These are the
  `lam`, `Λe` of `LyapBoundsSetup` (with `R = r`) and the `Λ`, `Λ_off` of `LyapStepsSetup`;
* `P_trace_sq` — `Tr(P_j ^ 2) = d`, derived from `P_j ^ 2 = 1` and `Tr 1 = d`;
* `rho_trace` — `Tr ρ_θ = 1`, derived from the Gibbs definition, `Z(θ) = Tr exp(…)` and `Z ≠ 0`;
* `S_tau` — `S(τ) = −Tr(τ log τ)`, a definition from the abstract matrix logarithm;
* `lossS` — the relative-entropy loss in closed form,
  `S′(θ) = β Σ_j θ_j μ_j(τ) + log Z(θ) − S(τ)` (the `F` of `LyapBoundsSetup`/`LyapStepsSetup`
  that the chain was missing; round 40 §4);
* `lamOff_eq` — `Λ_off = β ^ 2` **and** `|∂_jl S′(θ)| = β ^ 2 |Cov_jl| ≤ β ^ 2`, the latter from
  (Q2) and the entry bound (Q3′); the diagonal entries obey the same bound, so this also discharges
  the `Λ` of `LyapStepsSetup`;
* `logMean_ge_min` — the scalar input of (Q3).

## Not covered

Eigenvalues, the matrix logarithm and exponential (both abstract), and hence (Q1), (Q2), (Q3),
(Q3′), (Q4), (Q5) themselves: those six are exactly the fields. Nothing here is stochastic.

The three gaps of an internal assessment (question 6, "not instantiable yet"), as of round 75:

1. **`F` and its derivative.** `lossS` now *defines* `F` in the paper's closed form, so a
   `LyapBoundsSetup`-style consumer can be written against a real `F`. What is still missing is
   the link `grad = ∂ lossS`: the two sides now carry the same sign (round 76 corrected the field),
   but (Q1) is still a field, so the link is not proved here. The step would need
   `d/dθ_j log Z(θ) = −β μ_j(ρ_θ)`, i.e. differentiability of the abstract `expm` plus Duhamel,
   and the trace identity `Tr(τ ∂_j log ρ_θ)`; neither the derivative of `expm` nor any law for
   `logm` is available here, so this is **not** proved.
2. **Ball versus global.** `qbm_strong_convex_on_ball` holds on `{‖θ‖₁ ≤ r}`, while the
   `LyapBoundsSetup`/`LyapStepsSetup` fields are global (`∀ x y`). Closing it means either
   parameterising both structures by a convex set `C` (and showing the segment from `x` to `y`
   stays in `C`), or proving that the iterates and every segment stay in the ball. The second is
   the trajectory-radius question (round 75 A, `round75-trajectory-radius.md`); **not done here**.
3. **Matrix Hessian to segment second derivative.** `hess_formula` is a matrix identity, while
   the Lean engines (`HessianBounds`) consume a bound on `φ''` along the segment. The bridge is
   `φ'' t = ⟨y − x, hess (x + t(y − x)) (y − x)⟩`, i.e. the second-order chain rule
   (`fderiv` of `fderiv`) in the coordinate form this development uses; **not done**. Heuristic:
   it is one chain rule, not a new inequality.
-/

set_option autoImplicit false

@[expose] public section

open Real Matrix
open scoped BigOperators

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- The quadratic form `uᵀ C u = ∑_j ∑_l u_j u_l C_jl` of a real matrix `C`. -/
def quadForm {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ j, ∑ l, u j * u l * C j l

/-- `‖u‖₁ = ∑_j |u_j|`. -/
def nrm1 {m : ℕ} (u : Fin m → ℝ) : ℝ := ∑ j, |u j|

/-- `‖u‖₂² = ∑_j u_j ^ 2`. -/
def nrm2sq {m : ℕ} (u : Fin m → ℝ) : ℝ := ∑ j, u j ^ 2

theorem nrm1_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ nrm1 u := by
  rw [nrm1]
  exact Finset.sum_nonneg fun j _ => abs_nonneg _

theorem nrm2sq_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ nrm2sq u := by
  rw [nrm2sq]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

/-- The fully visible Pauli–Gibbs model: a `d`-dimensional Hilbert space with `m` Pauli strings
`P_1, …, P_m`, the Gibbs family `ρ_θ = exp(−β Σ_j θ_j P_j)/Z(θ)`, a full-rank target `τ`, and the
operator-level facts (Q1)–(Q5) needed by Theorems 69.1 / 70.1, each with its paper reference.

The matrix logarithm `logm` and exponential `expm` are abstract: only the Gibbs identity
`rho_gibbs` and the partition function `Z_def` are used. `lmin` is `λ_min(ρ_θ)`, `ptau` is
`λ_min(τ)`, and `cov` is the Kubo–Mori covariance matrix; all three are eigenvalue/operator data
that this module never computes. -/
structure QbmModel (d m : ℕ) (β : ℝ) where
  /-- The abstract matrix logarithm. -/
  logm : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ
  /-- The abstract matrix exponential. -/
  expm : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ
  /-- The target state `τ`. -/
  tau : Matrix (Fin d) (Fin d) ℂ
  /-- The Gibbs family `ρ_θ`. -/
  rho : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ
  /-- The Pauli strings `P_1, …, P_m`. -/
  P : Fin m → Matrix (Fin d) (Fin d) ℂ
  /-- The Hamiltonian `H(θ) = Σ_j θ_j P_j`. -/
  H : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ
  /-- The partition function `Z(θ) = Tr exp(−β H(θ))`. -/
  Z : (Fin m → ℝ) → ℂ
  /-- The Hilbert-space dimension is positive. -/
  hd : 0 < d
  /-- There is at least one Pauli string (so that all the finite sums are over a nonempty index). -/
  hm : 0 < m
  /-- The inverse temperature is positive. -/
  hβ : 0 < β
  /-- Pauli axiom: `P_j` is Hermitian. -/
  P_herm : ∀ j : Fin m, conjTranspose (P j) = P j
  /-- Pauli axiom: `P_j ^ 2 = 1`. -/
  P_sq : ∀ j : Fin m, P j * P j = 1
  /-- Pauli axiom: distinct Pauli strings have traceless product, `Tr (P_j P_l) = d δ_jl`. -/
  P_orth : ∀ j l : Fin m, j ≠ l → (P j * P l).trace = 0
  /-- `H(θ) = Σ_j θ_j P_j`. -/
  H_def : ∀ θ : Fin m → ℝ, H θ = ∑ j, (θ j : ℂ) • P j
  /-- `Z(θ) = Tr exp(−β H(θ))`. -/
  Z_def : ∀ θ : Fin m → ℝ, Z θ = (expm (-(β : ℂ) • H θ)).trace
  /-- The partition function does not vanish. -/
  Z_ne_zero : ∀ θ : Fin m → ℝ, Z θ ≠ 0
  /-- The Gibbs definition `ρ_θ = exp(−β H(θ)) / Z(θ)`. -/
  rho_gibbs : ∀ θ : Fin m → ℝ, rho θ = (Z θ)⁻¹ • expm (-(β : ℂ) • H θ)
  /-- `ρ_θ` is Hermitian. -/
  rho_herm : ∀ θ : Fin m → ℝ, conjTranspose (rho θ) = rho θ
  /-- `τ` is Hermitian. -/
  tau_herm : conjTranspose tau = tau
  /-- `Tr τ = 1`. -/
  tau_trace : tau.trace = 1
  /-- `λ_min(τ)`. -/
  ptau : ℝ
  /-- The target is full rank: `λ_min(τ) = p_τ > 0` (the hypothesis of Theorem 69.1). -/
  ptau_pos : 0 < ptau
  /-- `λ_min(ρ_θ)`. -/
  lmin : (Fin m → ℝ) → ℝ
  /-- A Gibbs state of a finite-dimensional Hamiltonian is positive definite. -/
  lmin_pos : ∀ θ : Fin m → ℝ, 0 < lmin θ
  /-- `μ_j(ρ_θ) = Tr(ρ_θ P_j)`. -/
  mu : (Fin m → ℝ) → Fin m → ℝ
  /-- `μ_j(τ) = Tr(τ P_j)`. -/
  muTarget : Fin m → ℝ
  /-- `μ_j(ρ_θ)` is the trace `Tr(ρ_θ P_j)` (real because `ρ_θ` and `P_j` are Hermitian). -/
  mu_def : ∀ (θ : Fin m → ℝ) (j : Fin m), mu θ j = ((rho θ * P j).trace).re
  /-- `μ_j(τ)` is the trace `Tr(τ P_j)`. -/
  muTarget_def : ∀ j : Fin m, muTarget j = ((tau * P j).trace).re
  /-- The gradient `∇S′(θ)`. -/
  grad : (Fin m → ℝ) → Fin m → ℝ
  /-- (Q1) `∇_j S′(θ) = β (μ_j(τ) − μ_j(ρ_θ)) = ∂_j lossS` (round 40 §4; sign corrected in round 76,
  internal assessment problem 1). -/
  grad_formula : ∀ (θ : Fin m → ℝ) (j : Fin m), grad θ j = β * (muTarget j - mu θ j)
  /-- The Kubo–Mori covariance matrix `Cov_θ`. -/
  cov : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- The Hessian `∇²S′(θ)`. -/
  hess : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- (Q2) `∇²S′(θ) = β ^ 2 • Cov_θ` (round 40 §4, BKM). -/
  hess_formula : ∀ θ : Fin m → ℝ, hess θ = β ^ 2 • cov θ
  /-- (Q3) `Cov_θ ⪰ d λ_min(ρ_θ) 1` (Lemma 70.2, round 10 Lemma 32). -/
  cov_lower : ∀ (θ : Fin m → ℝ) (u : Fin m → ℝ), (d : ℝ) * lmin θ * nrm2sq u ≤ quadForm (cov θ) u
  /-- (Q3′) `|Cov_jl| ≤ 1` (round 70 Lemma 70.2). -/
  cov_entry : ∀ (θ : Fin m → ℝ) (j l : Fin m), |cov θ j l| ≤ 1
  /-- (Q4) `λ_min(ρ_θ) ≥ d⁻¹ exp(−2β‖θ‖₁)` (Lemma 70.3). -/
  rho_lmin_lower : ∀ θ : Fin m → ℝ, (d : ℝ)⁻¹ * exp (-(2 * β) * nrm1 θ) ≤ lmin θ
  /-- (Q5) `|μ_j(ρ_θ)| ≤ 1` (the spectrum of a Pauli string is `±1`). -/
  mu_bound : ∀ (θ : Fin m → ℝ) (j : Fin m), |mu θ j| ≤ 1
  /-- (Q5) `|μ_j(τ)| ≤ 1`. -/
  muTarget_bound : ∀ j : Fin m, |muTarget j| ≤ 1

variable {d m : ℕ} {β : ℝ}

/-- `Tr(P_j ^ 2) = d`, derived from the Pauli axiom `P_j ^ 2 = 1` and `Tr 1 = d`. -/
theorem P_trace_sq (M : QbmModel d m β) (j : Fin m) : (M.P j * M.P j).trace = (d : ℂ) := by
  rw [M.P_sq j, trace_one, Fintype.card_fin]

/-- `Tr ρ_θ = 1`, derived from the Gibbs definition, `Z(θ) = Tr exp(−β H(θ))` and `Z(θ) ≠ 0`. -/
theorem rho_trace (M : QbmModel d m β) (θ : Fin m → ℝ) : (M.rho θ).trace = 1 := by
  have hZ : (M.expm (-(β : ℂ) • M.H θ)).trace ≠ 0 := by
    rw [← M.Z_def θ]
    exact M.Z_ne_zero θ
  rw [M.rho_gibbs θ, trace_smul, smul_eq_mul, M.Z_def θ]
  exact inv_mul_cancel₀ hZ

/-- `S(τ) := −Tr(τ log τ)`: the von Neumann entropy of the target, from the abstract matrix
logarithm. Round 40 §4 writes the relative-entropy loss with this constant,
`S′(θ) = β Σ_j θ_j μ_j(τ) + log Z(θ) − S(τ)`. -/
noncomputable def S_tau (M : QbmModel d m β) : ℝ := -((M.tau * M.logm M.tau).trace).re

/-- The relative-entropy loss `S′(θ) = D(τ‖ρ_θ)` in the closed form of round 40 §4:

`S′(θ) = β Σ_j θ_j μ_j(τ) + log Z(θ) − S(τ)`.

This is the `F` of `LyapBoundsSetup` / `LyapStepsSetup`: a definition on the existing model data,
adding no field. The partition function `Z θ` is carried as a complex number (`Tr exp(−β H(θ))`),
so `Real.log` is applied to its real part; in the model `Z θ` is real and positive and `.re` is
that number. -/
noncomputable def lossS (M : QbmModel d m β) (θ : Fin m → ℝ) : ℝ :=
  β * (∑ j, θ j * M.muTarget j) + Real.log ((M.Z θ).re) - S_tau M

/-- The quadratic form is linear in the matrix. -/
theorem quadForm_smul {m : ℕ} (c : ℝ) (C : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadForm (c • C) u = c * quadForm C u := by
  simp only [quadForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- From the entry bound `|Cov_jl| ≤ 1`: `uᵀ Cov u ≤ ‖u‖₁ ^ 2`. This is the step
`uᵀ Cov u ≤ ∑_j ∑_l |u_j| |u_l| = ‖u‖₁ ^ 2` of the upper bound. -/
theorem quadForm_cov_le_nrm1_sq (M : QbmModel d m β) (θ : Fin m → ℝ) (u : Fin m → ℝ) :
    quadForm (M.cov θ) u ≤ nrm1 u ^ 2 := by
  have hterm : ∀ j l : Fin m, u j * u l * M.cov θ j l ≤ |u j| * |u l| := by
    intro j l
    have h2 : |u j * u l * M.cov θ j l| = |u j| * |u l| * |M.cov θ j l| := by
      rw [abs_mul, abs_mul]
    calc u j * u l * M.cov θ j l ≤ |u j * u l * M.cov θ j l| := le_abs_self _
      _ = |u j| * |u l| * |M.cov θ j l| := h2
      _ ≤ |u j| * |u l| * 1 := mul_le_mul_of_nonneg_left (M.cov_entry θ j l) (by positivity)
      _ = |u j| * |u l| := by ring
  calc quadForm (M.cov θ) u = ∑ j, ∑ l, u j * u l * M.cov θ j l := rfl
    _ ≤ ∑ j, ∑ l, |u j| * |u l| :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hterm j l
    _ = (∑ j, |u j|) * (∑ l, |u l|) := by rw [Finset.sum_mul_sum]
    _ = nrm1 u ^ 2 := by rw [nrm1]; ring

/-- Cauchy–Schwarz in the form `‖u‖₁ ^ 2 ≤ m ‖u‖₂ ^ 2`, i.e. the operator norm of the
covariance matrix is at most `m`. -/
theorem nrm1_sq_le_card_mul_nrm2sq (u : Fin m → ℝ) : nrm1 u ^ 2 ≤ (m : ℝ) * nrm2sq u := by
  have h1 : (∑ j, |u j|) ^ 2 ≤ (∑ j, |u j| ^ 2) * (m : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j => |u j|) (fun _ => (1 : ℝ))
    simpa using h
  have h2 : (∑ j, |u j| ^ 2) = ∑ j, u j ^ 2 :=
    Finset.sum_congr rfl fun j _ => sq_abs (u j)
  rw [nrm1, nrm2sq]
  calc (∑ j, |u j|) ^ 2 ≤ (∑ j, |u j| ^ 2) * (m : ℝ) := h1
    _ = (m : ℝ) * ∑ j, u j ^ 2 := by rw [h2]; ring

/-- (Q4) at a point of the ball: if `‖θ‖₁ ≤ r`, then `exp(−2βr) ≤ d λ_min(ρ_θ)`. This is the
algebra that turns Lemma 70.3 into the strong-convexity constant `λ_min = β ^ 2 e^{−2βr}` of
Corollary 73.3e. -/
theorem lam_factor_ge (M : QbmModel d m β) {r : ℝ} {θ : Fin m → ℝ}
    (hθ : nrm1 θ ≤ r) : exp (-(2 * β) * r) ≤ (d : ℝ) * M.lmin θ := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast M.hd
  have h1 : (d : ℝ) * ((d : ℝ)⁻¹ * exp (-(2 * β) * nrm1 θ)) ≤ (d : ℝ) * M.lmin θ :=
    mul_le_mul_of_nonneg_left (M.rho_lmin_lower θ) hd0.le
  have h2 : (d : ℝ) * ((d : ℝ)⁻¹ * exp (-(2 * β) * nrm1 θ)) = exp (-(2 * β) * nrm1 θ) := by
    rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
  have hβ2 : 0 ≤ 2 * β := by linarith [M.hβ]
  have hmono : -(2 * β) * r ≤ -(2 * β) * nrm1 θ := by
    have := mul_le_mul_of_nonneg_left hθ hβ2
    linarith
  have h3 : exp (-(2 * β) * r) ≤ exp (-(2 * β) * nrm1 θ) := exp_le_exp.mpr hmono
  linarith [h1, h2, h3]

/-- (Q2) at the level of quadratic forms: `uᵀ ∇²S′(θ) u = β ^ 2 uᵀ Cov_θ u`. -/
theorem quadForm_hess (M : QbmModel d m β) (θ : Fin m → ℝ) (u : Fin m → ℝ) :
    quadForm (M.hess θ) u = β ^ 2 * quadForm (M.cov θ) u := by
  rw [M.hess_formula θ, quadForm_smul]

/-- **Corollary 73.3e.** On the ball `{‖θ‖₁ ≤ r}` the Hessian of the relative-entropy loss is
sandwiched by `β ^ 2 e^{−2βr}` and `m β ^ 2`:

`β ^ 2 e^{−2βr} ‖u‖₂² ≤ uᵀ ∇²S′(θ) u ≤ m β ^ 2 ‖u‖₂²`

from (Q2), (Q3), (Q4) and `|Cov_jl| ≤ 1`. -/
theorem qbm_strong_convex_on_ball (M : QbmModel d m β) {r : ℝ} {θ : Fin m → ℝ}
    (hθ : nrm1 θ ≤ r) (u : Fin m → ℝ) :
    β ^ 2 * exp (-(2 * β) * r) * nrm2sq u ≤ quadForm (M.hess θ) u ∧
      quadForm (M.hess θ) u ≤ (m : ℝ) * β ^ 2 * nrm2sq u := by
  have hβ2 : (0 : ℝ) ≤ β ^ 2 := sq_nonneg β
  have hn2 : 0 ≤ nrm2sq u := nrm2sq_nonneg u
  have hlow : exp (-(2 * β) * r) * nrm2sq u ≤ quadForm (M.cov θ) u := by
    have h1 := M.cov_lower θ u
    have h2 := mul_le_mul_of_nonneg_right (lam_factor_ge M hθ) hn2
    linarith
  have hup : quadForm (M.cov θ) u ≤ (m : ℝ) * nrm2sq u := by
    have h1 := quadForm_cov_le_nrm1_sq M θ u
    have h2 := nrm1_sq_le_card_mul_nrm2sq (m := m) u
    linarith
  constructor
  · rw [quadForm_hess]
    nlinarith [mul_le_mul_of_nonneg_left hlow hβ2]
  · rw [quadForm_hess]
    nlinarith [mul_le_mul_of_nonneg_left hup hβ2]

/-- `λ_min = β ^ 2 e^{−2βr}`: the strong-convexity constant of the loss on `{‖θ‖₁ ≤ r}`
(Corollary 73.3e), the `lam` of `LyapBoundsSetup`. -/
noncomputable def lamBall (_M : QbmModel d m β) (r : ℝ) : ℝ := β ^ 2 * exp (-(2 * β) * r)

/-- `Λ = Λ_off = β ^ 2`: the off-diagonal Lipschitz / smoothness constant of the loss, the `Λ`,
`Λ_off` of `LyapStepsSetup`. -/
noncomputable def lamOff (_M : QbmModel d m β) : ℝ := β ^ 2

/-- `Λ_eig = m β ^ 2`: the eigenvalue smoothness constant, the `Λe` of `LyapBoundsSetup`. -/
noncomputable def lamEig (_M : QbmModel d m β) : ℝ := (m : ℝ) * β ^ 2

/-- The constants `lam = β ^ 2 e^{−2βr}`, `Λ = Λ_off = β ^ 2`, `Λ_eig = m β ^ 2` with their
orderings `0 < lam ≤ Λ_off ≤ Λ_eig`, together with the two ball bounds stated at these constants.
These are the values `LyapBoundsSetup` (`lam`, `Λe`, bandwidth `R = r`) and `LyapStepsSetup`
(`Λ`, `Λ_off`, bandwidth `R' = r`) need. -/
theorem qbm_bounds (M : QbmModel d m β) {r : ℝ} (hr : 0 ≤ r) :
    0 < lamBall M r ∧ lamBall M r ≤ lamOff M ∧ lamOff M ≤ lamEig M ∧
      (∀ (θ : Fin m → ℝ), nrm1 θ ≤ r →
        ∀ u : Fin m → ℝ, lamBall M r * nrm2sq u ≤ quadForm (M.hess θ) u) ∧
      (∀ (θ : Fin m → ℝ) (u : Fin m → ℝ),
        quadForm (M.hess θ) u ≤ lamEig M * nrm2sq u) := by
  have hβ2 : 0 < β ^ 2 := pow_pos M.hβ 2
  have hexp : 0 < exp (-(2 * β) * r) := exp_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 < β ^ 2 * exp (-(2 * β) * r)
    exact mul_pos hβ2 hexp
  · show β ^ 2 * exp (-(2 * β) * r) ≤ β ^ 2
    have hle1 : exp (-(2 * β) * r) ≤ 1 := by
      rw [exp_le_one_iff]
      nlinarith [M.hβ, hr]
    simpa using mul_le_mul_of_nonneg_left hle1 hβ2.le
  · show β ^ 2 ≤ (m : ℝ) * β ^ 2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast M.hm
    simpa using mul_le_mul_of_nonneg_right hm1 hβ2.le
  · intro θ hθ u
    show β ^ 2 * exp (-(2 * β) * r) * nrm2sq u ≤ quadForm (M.hess θ) u
    exact (qbm_strong_convex_on_ball M hθ u).1
  · intro θ u
    show quadForm (M.hess θ) u ≤ (m : ℝ) * β ^ 2 * nrm2sq u
    exact (qbm_strong_convex_on_ball (r := nrm1 θ) M (le_refl (nrm1 θ)) u).2

/-- **`Λ_off = β ^ 2` from the entry bound (Q3′)**: every Hessian entry obeys
`|∂_jl S′(θ)| = β ^ 2 |Cov_jl| ≤ β ^ 2 = Λ_off`, because (Q2) writes the Hessian as `β ^ 2 • Cov_θ`
and (Q3′) bounds each covariance entry by `1`. The same estimate covers the diagonal, so it also
supplies the `Λ` of `LyapStepsSetup`. (The covariance entries themselves are bounded by `1`; the
factor `β ^ 2` is what makes them a Hessian bound.) -/
theorem lamOff_eq (M : QbmModel d m β) :
    lamOff M = β ^ 2 ∧ ∀ (θ : Fin m → ℝ) (j l : Fin m), |M.hess θ j l| ≤ lamOff M := by
  refine ⟨rfl, ?_⟩
  intro θ j l
  show |M.hess θ j l| ≤ β ^ 2
  rw [M.hess_formula θ]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hβ2 : (0 : ℝ) ≤ β ^ 2 := sq_nonneg β
  have hc := M.cov_entry θ j l
  calc |β ^ 2 * M.cov θ j l| = β ^ 2 * |M.cov θ j l| := by rw [abs_mul, abs_of_nonneg hβ2]
    _ ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left hc hβ2
    _ = β ^ 2 := mul_one _

/-- The logarithmic mean dominates the minimum: for `0 < a`, `0 < b`, `a ≠ b`,
`min a b ≤ (a − b)/(log a − log b)`. This is the scalar input of the spectral step of (Q3):
in an eigenbasis of `ρ_θ` the BKM weights are `(p_k − p_l)/(log p_k − log p_l) ≥ min(p_k, p_l) ≥
λ_min(ρ_θ)`. (The dual scalar bound `ℓ(a, b) ≤ 1/min a b` is
`KuboMoriScalar.abs_log_sub_le_abs_sub_div_min`.) -/
theorem logMean_ge_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    min a b ≤ (a - b) / (log a - log b) := by
  have key : ∀ {x y : ℝ}, 0 < y → y < x → y ≤ (x - y) / (log x - log y) := by
    intro x y hy hyx
    have hx : 0 < x := lt_trans hy hyx
    have hlog : 0 < log x - log y := by
      have := log_lt_log hy hyx
      linarith
    rw [le_div_iff₀ hlog]
    have h1 : log (x / y) ≤ x / y - 1 := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h1
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    rw [h2] at h1
    have h3 : y * ((x - y) / y) = x - y := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hy.le
    rw [h3] at h4
    exact h4
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le]
    have h5 := key ha h
    have heq : (a - b) / (log a - log b) = (b - a) / (log b - log a) := by
      rw [show a - b = -(b - a) by ring, show log a - log b = -(log b - log a) by ring,
        neg_div_neg_eq]
    rw [← heq] at h5
    exact h5
  · rw [min_eq_right h.le]
    exact key hb h

end QuantumMachineLearning.QuantumBoltzmannTraining
