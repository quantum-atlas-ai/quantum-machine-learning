module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# Theorem 104.1: the signed-drift counterexample (a one-sweep hit with a divergent discounted drift)

Round 104 (`research-drafts/round104-signed-drift.md`, Theorem 104.1 and §4.1) refutes the
discounted *signed*-drift residual (3.9) of the record by an explicit `2 x 2` family: on
`A_c(2, kappa) = I + (kappa - 1) 11^T` the clipped Gauss--Seidel learner of Algorithm 88 hits in
**one** sweep, while the signed drift of that sweep is `sqrt(kappa)`-large, so the constant required
by (3.9) at the horizon `K = C kappa_CD ln(m B_g / tau)` diverges with `kappa`. This module
formalises the three claims of the theorem.

## The setting

The round-88 constants, with the paper's `eps = 0.1` (`sdEps`): band `R' = eps/2` (`sdBand`),
bias budget `b_inf = 3 eps / 16` and exact readout `g = 0` (`sdBeta`), `tau = max (2 b_inf) R'`
(`sdTau`), and `B_g = R' + b_inf` (`sdBg`). Their arithmetic gives `tau = R' = 1/20`,
`B_g = 11/160`, `B_g < eps`, and the paper's `B_g = 11 tau / 8`.

The family, for `kappa > 1`: `Lambda = kappa`, diagonal `G_jj = kappa`, off-diagonal
`G_jl = kappa - 1`, so `gamma_rec = Lambda_off/Lambda = (kappa-1)/kappa` (`sdGamma`) and the
contraction factor is `r = 1 - 1/kappa` (`sdRate`). The entry is `f_0 = (c, c)` with
`c = B_g sqrt(8 (2 kappa - 1)) = 4 B_g sqrt(kappa - 1/2)` (`sdC`); its potential is
`V_0 = c^2/(2 kappa - 1) = 8 B_g^2 = V_enter` (`sdC_sq`). The learner rule is encoded, not assumed:
`sdXi f = sign(f) (|f| - b_inf - R')_+` written without `sign` as the difference of the two
positive parts (the conservative bias `b_j = -b_inf sign(f_j)` and `g = 0` are folded into the
definition), and `sdStep12` / `sdStep21` apply it in the two sweep orders, updating the whole
gradient `f <- f - (xi_j/Lambda) G e_j` (`sdUpdate12`, `sdUpdate21`).

## What is proved

1. **The entry is bad and both permutations hit in one sweep** (`sdEntry_bad`, `sdSteps12_head`,
   `sdSteps21_head`, `sdStep12_hit`, `sdStep21_hit`, `sd_hits_in_one_sweep`). After the order
   `(1,2)` the head is `(B_g - gamma_rec (c - B_g)/kappa, B_g)`; after `(2,1)` it is the mirror
   image. The bound uses `gamma_rec (c - B_g)/kappa = B_g * shape(kappa)` with
   `shape(kappa) = ((kappa-1)/kappa^2)(sqrt(8(2 kappa-1))-1) < 27/11` (`sdShape_lt`, split at
   `kappa = 3`), hence both coordinates are `< eps`.
2. **The drift identity (4.1)** (`sdDelta12_eq`, `sdDelta12_max`, `sdDelta21_max`,
   `sdDeltaMax_ratio`): the sweep's coordinate drifts are `delta_1 = gamma_rec xi_2`,
   `delta_2 = gamma_rec xi_1`, so `delta_1 = max_j |delta_j| = gamma_rec (c - B_g)` and
   `delta_1 / (tau/4) = (11/2) ((kappa-1)/kappa) (sqrt(8(2 kappa-1)) - 1) ~ 22 sqrt(kappa)`.
3. **No absolute horizon constant** (`sd_no_absolute_horizon_constant`). The run stopped at
   `k_hit = 1`, so at the horizon `K = C kappa_CD ln(2 B_g/tau)` the discounted sum of (3.9) is
   `r^(K-1) delta_1`; for every `C > 0` some `kappa > 1` makes it exceed `tau/4`. The proof uses
   `delta_1/(tau/4) >= (11/4) sqrt(2 kappa)` (`sdDeltaMax_ratio_lower`) against the exponential
   damping `r^(K-1) >= exp(-2 C ln(2 B_g/tau))`.

## What is a field and what is proved

There are **no structure fields**: the constants, the family, the learner rule and the sweep maps
are definitions, and every statement above is a theorem with the single hypothesis `kappa > 1`
(the paper's `eps = 0.1`, `g = 0` are fixed). The potential identity `V_0 = V_enter` is the
computation `sdC_sq`; the paper's `lambda_min(A_c(2,kappa)) = 1` is *not* formalised (only
`Lambda = kappa` is used).

## Numerics

The archived script `experiments/round82_signed_drift_check.py` (block F; output
`experiments/round82_signed_drift_check.out.txt`) checks the closed form and the one-sweep hit on
the explicit `A_c(2,kappa)` family: `delta_1/(tau/4) = 56.1` at `kappa = 10` and `211.8` at
`kappa = 100`, matching `(11/2)((kappa-1)/kappa)(sqrt(8(2 kappa-1))-1)`; the "needed C" values are
`3.88` and `5.28`, and they increase with `kappa`. The same block verifies `k_hit = 1` for both
permutations at `kappa = 1.5, 2, 3, 5, 10, 100, 1000, 10000`.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-! ## The round-88 constants (with `eps = 0.1`, `g = 0`) -/

/-- `eps = 0.1`: the round-88 target tolerance on `max_j |f_j|`. -/
noncomputable def sdEps : ℝ := 1 / 10

/-- `R' = eps/2`: the clipping band of Algorithm 88. -/
noncomputable def sdBand : ℝ := sdEps / 2

/-- `b_inf = 3 eps / 16`: the conservative bias budget `b_j = -b_inf sign(f_j)` (with `g = 0`). -/
noncomputable def sdBeta : ℝ := 3 * sdEps / 16

/-- `tau = max (2 beta) R'` with `beta = b_inf + g`; for `g = 0` this is `R'`. -/
noncomputable def sdTau : ℝ := max (2 * sdBeta) sdBand

/-- `B_g = R' + beta = R' + b_inf + g`: the band plus the bias-and-noise floor. -/
noncomputable def sdBg : ℝ := sdBand + sdBeta

theorem sdEps_pos : 0 < sdEps := by
  unfold sdEps
  norm_num

theorem sdBand_eq : sdBand = 1 / 20 := by
  unfold sdBand sdEps
  norm_num

theorem sdBeta_eq : sdBeta = 3 / 160 := by
  unfold sdBeta sdEps
  norm_num

theorem sdTau_eq : sdTau = 1 / 20 := by
  unfold sdTau
  rw [sdBeta_eq, sdBand_eq]
  rw [max_eq_right (by norm_num)]

theorem sdBg_eq : sdBg = 11 / 160 := by
  unfold sdBg
  rw [sdBand_eq, sdBeta_eq]
  norm_num

theorem sdBand_pos : 0 < sdBand := by
  rw [sdBand_eq]
  norm_num

theorem sdBeta_pos : 0 < sdBeta := by
  rw [sdBeta_eq]
  norm_num

theorem sdTau_pos : 0 < sdTau := by
  rw [sdTau_eq]
  norm_num

theorem sdBg_pos : 0 < sdBg := by
  rw [sdBg_eq]
  norm_num

/-- `B_g < eps`: the band floor is strictly inside the target tolerance. -/
theorem sdBg_lt_sdEps : sdBg < sdEps := by
  rw [sdBg_eq, show sdEps = (1 : ℝ) / 10 from rfl]
  norm_num

/-- `eps = B_g * 16 / 11`, written for the hit estimate. -/
theorem sdEps_eq_sixteen_bg_div_eleven : sdEps = 16 * sdBg / 11 := by
  rw [sdBg_eq, show sdEps = (1 : ℝ) / 10 from rfl]
  norm_num

/-- With `g = 0` the paper's `tau = max (2 beta) R'` is the band `R'`, and `B_g = 11 tau / 8`. -/
theorem sdBg_eq_eleven_tau_div_eight : sdBg = 11 * sdTau / 8 := by
  rw [sdBg_eq, sdTau_eq]
  norm_num

/-! ## The `2 x 2` family `A_c(2, kappa)` and the entry `f_0 = (c, c)` -/

/-- `gamma_rec = Lambda_off/Lambda = (kappa-1)/kappa` on `A_c(2, kappa)`. -/
noncomputable def sdGamma (κ : ℝ) : ℝ := (κ - 1) / κ

/-- The per-sweep contraction factor `r = 1 - 1/kappa = 1 - 1/kappa_CD`. -/
noncomputable def sdRate (κ : ℝ) : ℝ := 1 - 1 / κ

/-- The entry coordinate `c = B_g sqrt(8 (2 kappa - 1)) = 4 B_g sqrt(kappa - 1/2)`. -/
noncomputable def sdC (κ : ℝ) : ℝ := sdBg * Real.sqrt (8 * (2 * κ - 1))

/-- The entry `f_0 = (c, c)` of Theorem 104.1. -/
noncomputable def sdF0 (κ : ℝ) : ℝ × ℝ := (sdC κ, sdC κ)

/-- The whole potential of the entry: `c^2/(2 kappa - 1) = 8 B_g^2 = 4 m B_g^2/lambda_min`. -/
theorem sdC_sq {κ : ℝ} (hκ : 1 < κ) : sdC κ ^ 2 / (2 * κ - 1) = 8 * sdBg ^ 2 := by
  unfold sdC
  have h2κ : (0 : ℝ) < 2 * κ - 1 := by linarith
  have h : Real.sqrt (8 * (2 * κ - 1)) ^ 2 = 8 * (2 * κ - 1) :=
    Real.sq_sqrt (by linarith)
  rw [mul_pow, h]
  field_simp

theorem sdGamma_pos {κ : ℝ} (hκ : 1 < κ) : 0 < sdGamma κ := by
  unfold sdGamma
  exact div_pos (by linarith) (by linarith)

theorem sdGamma_lt_one {κ : ℝ} (hκ : 1 < κ) : sdGamma κ < 1 := by
  unfold sdGamma
  rw [div_lt_one (by linarith)]
  linarith

theorem sdRate_eq {κ : ℝ} (hκ : 1 < κ) : sdRate κ = (κ - 1) / κ := by
  unfold sdRate
  have hκ0 : (0 : ℝ) < κ := by linarith
  field_simp

theorem sdRate_pos {κ : ℝ} (hκ : 1 < κ) : 0 < sdRate κ := by
  unfold sdRate
  have hκ0 : (0 : ℝ) < κ := by linarith
  rw [sub_pos, div_lt_one hκ0]
  linarith

theorem sdRate_lt_one {κ : ℝ} (hκ : 1 < κ) : sdRate κ < 1 := by
  unfold sdRate
  have hκ0 : (0 : ℝ) < κ := by linarith
  have h1 : 0 < 1 / κ := by positivity
  linarith

theorem sdC_pos {κ : ℝ} (hκ : 1 < κ) : 0 < sdC κ := by
  unfold sdC
  have h0 : (0 : ℝ) < 8 * (2 * κ - 1) := by nlinarith
  exact mul_pos sdBg_pos (Real.sqrt_pos.mpr h0)

/-- `c > B_g`: the entry is above the band floor. -/
theorem sdC_gt_sdBg {κ : ℝ} (hκ : 1 < κ) : sdBg < sdC κ := by
  have hs : (1 : ℝ) < Real.sqrt (8 * (2 * κ - 1)) := by
    have h1 : (1 : ℝ) < 8 * (2 * κ - 1) := by nlinarith
    have h2 : Real.sqrt 1 < Real.sqrt (8 * (2 * κ - 1)) :=
      Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_one] at h2
  unfold sdC
  have h := mul_lt_mul_of_pos_left hs sdBg_pos
  simpa using h

/-- `c - B_g > 0`: the clipped first step is positive. -/
theorem sdC_sub_sdBg_pos {κ : ℝ} (hκ : 1 < κ) : 0 < sdC κ - sdBg :=
  sub_pos.mpr (sdC_gt_sdBg hκ)

/-- `c > 2 B_g > eps`: the entry is not `eps`-good, i.e. the run is bad at `k = 0`. -/
theorem sdEntry_bad {κ : ℝ} (hκ : 1 < κ) : sdEps < sdC κ := by
  have hs : (2 : ℝ) < Real.sqrt (8 * (2 * κ - 1)) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have h2 : 2 * sdBg < sdC κ := by
    unfold sdC
    have h := mul_lt_mul_of_pos_left hs sdBg_pos
    linarith
  have he : sdEps < 2 * sdBg := by
    rw [sdBg_eq, show sdEps = (1 : ℝ) / 10 from rfl]
    norm_num
  linarith

/-! ## The learner rule and the two sweep orders -/

/-- The clipped conservative step `sign(f) (|f| - b_inf - R')_+`, written as the difference of the
two positive parts: with `b_j = -b_inf sign(f_j)` and `g = 0` it is exactly Algorithm 88's
`xi = sign(Phi_hat)(|Phi_hat| - R')_+`. -/
noncomputable def sdXi (f : ℝ) : ℝ :=
  max (f - sdBeta - sdBand) 0 - max (-f - sdBeta - sdBand) 0

/-- Above the band floor the clipped step is the affine `f - B_g`. -/
theorem sdXi_eq_of_bg_lt {f : ℝ} (h : sdBg < f) : sdXi f = f - sdBg := by
  unfold sdXi
  have h1 : 0 ≤ f - sdBeta - sdBand := by
    rw [show sdBg = sdBand + sdBeta from rfl] at h
    linarith
  have h2 : -f - sdBeta - sdBand ≤ 0 := by
    rw [show sdBg = sdBand + sdBeta from rfl] at h
    have hb := sdBand_pos
    have ht := sdBeta_pos
    linarith
  have hm1 : max (f - sdBeta - sdBand) 0 = f - sdBeta - sdBand :=
    le_antisymm (max_le le_rfl h1) (le_max_left _ _)
  have hm2 : max (-f - sdBeta - sdBand) 0 = 0 :=
    le_antisymm (max_le h2 le_rfl) (le_max_right _ _)
  rw [hm1, hm2, sub_zero]
  rw [show sdBg = sdBand + sdBeta from rfl]
  ring

/-- The gradient update of one coordinate query: `f <- f - (xi/Lambda) G e_j`, with
`G_jj = Lambda = kappa` and `G_jl = kappa - 1`. The pair `(xi1, xi2)` collects the two coordinates'
steps, and the update is written for both coordinates at once (order `(1,2)`). -/
noncomputable def sdUpdate12 (κ ξ1 ξ2 f1 f2 : ℝ) : ℝ × ℝ :=
  (f1 - ξ1 - sdGamma κ * ξ2, f2 - sdGamma κ * ξ1 - ξ2)

/-- The gradient update for the order `(2,1)` (mirror of `sdUpdate12`). -/
noncomputable def sdUpdate21 (κ ξ1 ξ2 f1 f2 : ℝ) : ℝ × ℝ :=
  (f1 - sdGamma κ * ξ2 - ξ1, f2 - ξ2 - sdGamma κ * ξ1)

/-- The order `(1,2)`: query coordinate 1, update, then query coordinate 2, update. -/
noncomputable def sdStep12 (κ f1 f2 : ℝ) : ℝ × ℝ :=
  sdUpdate12 κ (sdXi f1) (sdXi (f2 - sdGamma κ * sdXi f1)) f1 f2

/-- The order `(2,1)`: query coordinate 2, update, then query coordinate 1, update. -/
noncomputable def sdStep21 (κ f1 f2 : ℝ) : ℝ × ℝ :=
  sdUpdate21 κ (sdXi (f1 - sdGamma κ * sdXi f2)) (sdXi f2) f1 f2

/-- The realized step vector of the order `(1,2)`. -/
noncomputable def sdSteps12 (κ f1 f2 : ℝ) : ℝ × ℝ :=
  (sdXi f1, sdXi (f2 - sdGamma κ * sdXi f1))

/-- The realized step vector of the order `(2,1)`. -/
noncomputable def sdSteps21 (κ f1 f2 : ℝ) : ℝ × ℝ :=
  (sdXi (f1 - sdGamma κ * sdXi f2), sdXi f2)

/-- After coordinate 1's step the second coordinate reads `B_g + (c-B_g)/kappa`. -/
theorem sd_head_g2 {κ : ℝ} (hκ : 1 < κ) :
    sdC κ - sdGamma κ * (sdC κ - sdBg) = sdBg + (sdC κ - sdBg) / κ := by
  unfold sdGamma
  have hκ0 : (0 : ℝ) < κ := by linarith
  field_simp
  ring

/-- The two steps of the order `(1,2)` at the entry: `(c - B_g, (c - B_g)/kappa)`. -/
theorem sdSteps12_head {κ : ℝ} (hκ : 1 < κ) :
    sdSteps12 κ (sdC κ) (sdC κ) = (sdC κ - sdBg, (sdC κ - sdBg) / κ) := by
  have hc : sdBg < sdC κ := sdC_gt_sdBg hκ
  have hg2 : sdBg < sdC κ - sdGamma κ * (sdC κ - sdBg) := by
    rw [sd_head_g2 hκ]
    have h : 0 < (sdC κ - sdBg) / κ := div_pos (sdC_sub_sdBg_pos hκ) (by linarith)
    linarith
  unfold sdSteps12
  rw [sdXi_eq_of_bg_lt hc, sdXi_eq_of_bg_lt hg2]
  apply Prod.ext
  · rfl
  · rw [sd_head_g2 hκ]
    ring

/-- The two steps of the order `(2,1)` at the entry (mirror image). -/
theorem sdSteps21_head {κ : ℝ} (hκ : 1 < κ) :
    sdSteps21 κ (sdC κ) (sdC κ) = ((sdC κ - sdBg) / κ, sdC κ - sdBg) := by
  have hc : sdBg < sdC κ := sdC_gt_sdBg hκ
  have hg1 : sdBg < sdC κ - sdGamma κ * (sdC κ - sdBg) := by
    rw [sd_head_g2 hκ]
    have h : 0 < (sdC κ - sdBg) / κ := div_pos (sdC_sub_sdBg_pos hκ) (by linarith)
    linarith
  unfold sdSteps21
  rw [sdXi_eq_of_bg_lt hc, sdXi_eq_of_bg_lt hg1]
  apply Prod.ext
  · rw [sd_head_g2 hκ]
    ring
  · rfl

/-- **The head after the order `(1,2)`: `(B_g - gamma_rec (c-B_g)/kappa, B_g)`.** -/
theorem sdStep12_head {κ : ℝ} (hκ : 1 < κ) :
    sdStep12 κ (sdC κ) (sdC κ) = (sdBg - sdGamma κ * ((sdC κ - sdBg) / κ), sdBg) := by
  have hc : sdBg < sdC κ := sdC_gt_sdBg hκ
  have hg2 : sdBg < sdC κ - sdGamma κ * (sdC κ - sdBg) := by
    rw [sd_head_g2 hκ]
    have h : 0 < (sdC κ - sdBg) / κ := div_pos (sdC_sub_sdBg_pos hκ) (by linarith)
    linarith
  have hξ2 : sdXi (sdC κ - sdGamma κ * (sdC κ - sdBg)) = (sdC κ - sdBg) / κ := by
    rw [sdXi_eq_of_bg_lt hg2, sd_head_g2 hκ]
    ring
  unfold sdStep12 sdUpdate12
  rw [sdXi_eq_of_bg_lt hc, hξ2]
  apply Prod.ext
  · ring
  · rw [sd_head_g2 hκ]
    ring

/-- **The head after the order `(2,1)`: `(B_g, B_g - gamma_rec (c-B_g)/kappa)`.** -/
theorem sdStep21_head {κ : ℝ} (hκ : 1 < κ) :
    sdStep21 κ (sdC κ) (sdC κ) = (sdBg, sdBg - sdGamma κ * ((sdC κ - sdBg) / κ)) := by
  have hc : sdBg < sdC κ := sdC_gt_sdBg hκ
  have hg1 : sdBg < sdC κ - sdGamma κ * (sdC κ - sdBg) := by
    rw [sd_head_g2 hκ]
    have h : 0 < (sdC κ - sdBg) / κ := div_pos (sdC_sub_sdBg_pos hκ) (by linarith)
    linarith
  have hξ1 : sdXi (sdC κ - sdGamma κ * (sdC κ - sdBg)) = (sdC κ - sdBg) / κ := by
    rw [sdXi_eq_of_bg_lt hg1, sd_head_g2 hκ]
    ring
  unfold sdStep21 sdUpdate21
  rw [sdXi_eq_of_bg_lt hc, hξ1]
  apply Prod.ext
  · rw [sd_head_g2 hκ]
    ring
  · ring

/-! ## The hit estimate -/

/-- The dimensionless shape `((kappa-1)/kappa^2)(sqrt(8(2 kappa-1))-1)` that multiplies `B_g` in
the second coordinate's excursion (and, through `sdDeltaMax_div_kappa_eq`, in the drift). -/
noncomputable def sdShape (κ : ℝ) : ℝ :=
  (κ - 1) / κ ^ 2 * (Real.sqrt (8 * (2 * κ - 1)) - 1)

/-- `shape(kappa) < 27/11` for every `kappa > 1`: the arithmetic behind "both permutations hit in
one sweep" (the paper's `gamma_rec (c-B_g)/kappa <= 2 B_g`). Split at `kappa = 3`; in both cases
the bound `1.5` and `4/sqrt 3 < 27/11` is enough. -/
theorem sdShape_lt {κ : ℝ} (hκ : 1 < κ) : sdShape κ < 27 / 11 := by
  have hκ0 : 0 < κ := by linarith
  have hs1 : (1 : ℝ) ≤ Real.sqrt (8 * (2 * κ - 1)) := by
    have h1 : (1 : ℝ) < 8 * (2 * κ - 1) := by nlinarith
    have h2 : Real.sqrt 1 < Real.sqrt (8 * (2 * κ - 1)) :=
      Real.sqrt_lt_sqrt (by norm_num) h1
    rw [Real.sqrt_one] at h2
    exact h2.le
  have hs0 : 0 ≤ Real.sqrt (8 * (2 * κ - 1)) - 1 := by linarith
  unfold sdShape
  by_cases h3 : 3 ≤ κ
  · have hfrac : (κ - 1) / κ ^ 2 ≤ 1 / κ := by
      have hk2 : (0 : ℝ) < κ ^ 2 := by positivity
      rw [div_le_div_iff₀ hk2 hκ0]
      nlinarith
    have hsqrt_le : Real.sqrt (8 * (2 * κ - 1)) - 1 ≤ 4 * Real.sqrt κ := by
      have hle : Real.sqrt (8 * (2 * κ - 1)) ≤ Real.sqrt (16 * κ) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      have heq : Real.sqrt (16 * κ) = 4 * Real.sqrt κ := by
        rw [show (16 : ℝ) * κ = 4 ^ 2 * κ by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 ^ 2),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    have hprod : (κ - 1) / κ ^ 2 * (Real.sqrt (8 * (2 * κ - 1)) - 1)
        ≤ (1 / κ) * (4 * Real.sqrt κ) :=
      mul_le_mul hfrac hsqrt_le hs0 (by positivity)
    have heq : (1 / κ) * (4 * Real.sqrt κ) = 4 / Real.sqrt κ := by
      have hs : Real.sqrt κ * Real.sqrt κ = κ := by
        rw [← sq, Real.sq_sqrt hκ0.le]
      have hkpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
      field_simp
      nlinarith
    have hle : 4 / Real.sqrt κ ≤ 4 / Real.sqrt 3 := by
      have h3le : Real.sqrt 3 ≤ Real.sqrt κ := Real.sqrt_le_sqrt (by linarith)
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hkpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
      rw [div_le_div_iff₀ hkpos h3pos]
      nlinarith
    have hlt : 4 / Real.sqrt 3 < 27 / 11 := by
      have h44 : (44 / 27 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 44 / 27)]
        norm_num
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ h3pos]
      linarith
    linarith
  · have hfrac : (κ - 1) / κ ^ 2 ≤ 1 / 4 := by
      have hk2 : (0 : ℝ) < κ ^ 2 := by positivity
      rw [div_le_div_iff₀ hk2 (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_nonneg (κ - 2)]
    have hsqrt_lt : Real.sqrt (8 * (2 * κ - 1)) - 1 < 6 := by
      have hlt : Real.sqrt (8 * (2 * κ - 1)) < 7 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7)]
        nlinarith
      linarith
    have hprod : (κ - 1) / κ ^ 2 * (Real.sqrt (8 * (2 * κ - 1)) - 1) ≤ (1 / 4) * 6 :=
      mul_le_mul hfrac (le_of_lt hsqrt_lt) hs0 (by norm_num)
    linarith

/-- The second coordinate's excursion after the order `(1,2)` is `B_g * shape(kappa)`. -/
theorem sdDeltaMax_div_kappa_eq {κ : ℝ} (hκ : 1 < κ) :
    sdGamma κ * ((sdC κ - sdBg) / κ) = sdBg * sdShape κ := by
  have hκ0 : (0 : ℝ) < κ := by linarith
  unfold sdGamma sdC sdShape
  field_simp

/-- `gamma_rec (c - B_g)/kappa < 27 B_g/11`, the bound used in the hit estimate. -/
theorem sdDeltaMax_div_kappa_lt {κ : ℝ} (hκ : 1 < κ) :
    sdGamma κ * ((sdC κ - sdBg) / κ) < 27 * sdBg / 11 := by
  rw [sdDeltaMax_div_kappa_eq hκ]
  have h := sdShape_lt hκ
  have hbg := sdBg_pos
  calc sdBg * sdShape κ < sdBg * (27 / 11) := mul_lt_mul_of_pos_left h hbg
    _ = 27 * sdBg / 11 := by ring

/-- **The order `(1,2)` hits in one sweep**: both coordinates of the head are `<= eps`. -/
theorem sdStep12_hit {κ : ℝ} (hκ : 1 < κ) :
    max |(sdStep12 κ (sdC κ) (sdC κ)).1| |(sdStep12 κ (sdC κ) (sdC κ)).2| ≤ sdEps := by
  rw [sdStep12_head hκ]
  have hD : sdGamma κ * ((sdC κ - sdBg) / κ) < 27 * sdBg / 11 := sdDeltaMax_div_kappa_lt hκ
  have hD0 : 0 ≤ sdGamma κ * ((sdC κ - sdBg) / κ) := by
    have h1 : 0 < sdGamma κ := sdGamma_pos hκ
    have h2 : 0 < (sdC κ - sdBg) / κ := div_pos (sdC_sub_sdBg_pos hκ) (by linarith)
    exact (mul_pos h1 h2).le
  have hf1 : |sdBg - sdGamma κ * ((sdC κ - sdBg) / κ)| ≤ sdEps := by
    rw [abs_le]
    constructor
    · rw [sdEps_eq_sixteen_bg_div_eleven]
      nlinarith
    · linarith [sdBg_lt_sdEps]
  have hf2 : |sdBg| ≤ sdEps := by
    rw [abs_of_pos sdBg_pos]
    exact sdBg_lt_sdEps.le
  exact max_le hf1 hf2

/-- **The order `(2,1)` hits in one sweep** (mirror image). -/
theorem sdStep21_hit {κ : ℝ} (hκ : 1 < κ) :
    max |(sdStep21 κ (sdC κ) (sdC κ)).1| |(sdStep21 κ (sdC κ) (sdC κ)).2| ≤ sdEps := by
  rw [sdStep21_head hκ]
  have hD : sdGamma κ * ((sdC κ - sdBg) / κ) < 27 * sdBg / 11 := sdDeltaMax_div_kappa_lt hκ
  have hD0 : 0 ≤ sdGamma κ * ((sdC κ - sdBg) / κ) := by
    have h1 : 0 < sdGamma κ := sdGamma_pos hκ
    have h2 : 0 < (sdC κ - sdBg) / κ := div_pos (sdC_sub_sdBg_pos hκ) (by linarith)
    exact (mul_pos h1 h2).le
  have hf2 : |sdBg - sdGamma κ * ((sdC κ - sdBg) / κ)| ≤ sdEps := by
    rw [abs_le]
    constructor
    · rw [sdEps_eq_sixteen_bg_div_eleven]
      nlinarith
    · linarith [sdBg_lt_sdEps]
  have hf1 : |sdBg| ≤ sdEps := by
    rw [abs_of_pos sdBg_pos]
    exact sdBg_lt_sdEps.le
  exact max_le hf1 hf2

/-- **The one-sweep hit of Theorem 104.1**: the entry is bad and both permutations are `eps`-good
one sweep later (`k_hit = 1`). -/
theorem sd_hits_in_one_sweep {κ : ℝ} (hκ : 1 < κ) :
    sdEps < sdC κ ∧
      max |(sdStep12 κ (sdC κ) (sdC κ)).1| |(sdStep12 κ (sdC κ) (sdC κ)).2| ≤ sdEps ∧
      max |(sdStep21 κ (sdC κ) (sdC κ)).1| |(sdStep21 κ (sdC κ) (sdC κ)).2| ≤ sdEps :=
  ⟨sdEntry_bad hκ, sdStep12_hit hκ, sdStep21_hit hκ⟩

/-! ## The signed drift of the sweep -/

/-- `delta_1 = max_j |delta_j|` of the sweep, where
`delta_j = sum_{l != j} (G_jl/Lambda) xi_l`: for `A_c(2,kappa)` this is `gamma_rec xi_1`. -/
noncomputable def sdDeltaMax (κ : ℝ) : ℝ := sdGamma κ * (sdC κ - sdBg)

/-- The coordinate drifts `(delta_1, delta_2)` of the order `(1,2)`, from the realized steps. -/
noncomputable def sdDelta12 (κ : ℝ) : ℝ × ℝ :=
  (sdGamma κ * (sdSteps12 κ (sdC κ) (sdC κ)).2, sdGamma κ * (sdSteps12 κ (sdC κ) (sdC κ)).1)

/-- The coordinate drifts `(delta_1, delta_2)` of the order `(2,1)`. -/
noncomputable def sdDelta21 (κ : ℝ) : ℝ × ℝ :=
  (sdGamma κ * (sdSteps21 κ (sdC κ) (sdC κ)).2, sdGamma κ * (sdSteps21 κ (sdC κ) (sdC κ)).1)

/-- The order `(1,2)` drifts: `(gamma_rec (c-B_g)/kappa, gamma_rec (c-B_g))`. -/
theorem sdDelta12_eq {κ : ℝ} (hκ : 1 < κ) :
    sdDelta12 κ = (sdGamma κ * ((sdC κ - sdBg) / κ), sdDeltaMax κ) := by
  unfold sdDelta12 sdDeltaMax
  rw [sdSteps12_head hκ]

/-- The order `(2,1)` drifts (mirror image). -/
theorem sdDelta21_eq {κ : ℝ} (hκ : 1 < κ) :
    sdDelta21 κ = (sdDeltaMax κ, sdGamma κ * ((sdC κ - sdBg) / κ)) := by
  unfold sdDelta21 sdDeltaMax
  rw [sdSteps21_head hκ]

/-- `max_j |delta_j| = gamma_rec (c - B_g)` for the order `(1,2)`. -/
theorem sdDelta12_max {κ : ℝ} (hκ : 1 < κ) :
    max |(sdDelta12 κ).1| |(sdDelta12 κ).2| = sdDeltaMax κ := by
  rw [sdDelta12_eq hκ]
  unfold sdDeltaMax
  have hγ : 0 < sdGamma κ := sdGamma_pos hκ
  have hc : 0 < sdC κ - sdBg := sdC_sub_sdBg_pos hκ
  have hκ0 : (0 : ℝ) < κ := by linarith
  have h1 : 0 ≤ sdGamma κ * ((sdC κ - sdBg) / κ) :=
    mul_nonneg hγ.le (div_nonneg hc.le hκ0.le)
  have h2 : 0 ≤ sdGamma κ * (sdC κ - sdBg) := mul_nonneg hγ.le hc.le
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  have hlt : sdGamma κ * ((sdC κ - sdBg) / κ) ≤ sdGamma κ * (sdC κ - sdBg) := by
    have hdiv : (sdC κ - sdBg) / κ ≤ sdC κ - sdBg := by
      rw [div_le_iff₀ hκ0]
      nlinarith
    exact mul_le_mul_of_nonneg_left hdiv hγ.le
  exact max_eq_right hlt

/-- `max_j |delta_j| = gamma_rec (c - B_g)` for the order `(2,1)`. -/
theorem sdDelta21_max {κ : ℝ} (hκ : 1 < κ) :
    max |(sdDelta21 κ).1| |(sdDelta21 κ).2| = sdDeltaMax κ := by
  rw [sdDelta21_eq hκ]
  unfold sdDeltaMax
  have hγ : 0 < sdGamma κ := sdGamma_pos hκ
  have hc : 0 < sdC κ - sdBg := sdC_sub_sdBg_pos hκ
  have hκ0 : (0 : ℝ) < κ := by linarith
  have h1 : 0 ≤ sdGamma κ * ((sdC κ - sdBg) / κ) :=
    mul_nonneg hγ.le (div_nonneg hc.le hκ0.le)
  have h2 : 0 ≤ sdGamma κ * (sdC κ - sdBg) := mul_nonneg hγ.le hc.le
  rw [abs_of_nonneg h2, abs_of_nonneg h1]
  have hlt : sdGamma κ * ((sdC κ - sdBg) / κ) ≤ sdGamma κ * (sdC κ - sdBg) := by
    have hdiv : (sdC κ - sdBg) / κ ≤ sdC κ - sdBg := by
      rw [div_le_iff₀ hκ0]
      nlinarith
    exact mul_le_mul_of_nonneg_left hdiv hγ.le
  exact max_eq_left hlt

/-- **Theorem 104.1, (4.1)**: `delta_1/(tau/4) = (11/2)((kappa-1)/kappa)(sqrt(8(2 kappa-1))-1)`.
The factor `11/2` is `4 B_g/tau = 4 (11 tau/8)/tau`. -/
theorem sdDeltaMax_ratio {κ : ℝ} (hκ : 1 < κ) :
    sdDeltaMax κ / (sdTau / 4) =
      (11 / 2) * ((κ - 1) / κ) * (Real.sqrt (8 * (2 * κ - 1)) - 1) := by
  have hκ0 : (0 : ℝ) < κ := by linarith
  unfold sdDeltaMax sdGamma sdC
  rw [sdTau_eq, sdBg_eq]
  field_simp
  ring

/-- The drift ratio grows at least like `(11/4) sqrt(2 kappa)` for `kappa >= 2`; this is the
`~ 22 sqrt(kappa)` reading of (4.1) in the form used by the divergence proof. -/
theorem sdDeltaMax_ratio_lower {κ : ℝ} (hκ : 2 ≤ κ) :
    (11 / 4) * Real.sqrt (2 * κ) ≤ sdDeltaMax κ / (sdTau / 4) := by
  have hκ1 : 1 < κ := by linarith
  have hκ0 : (0 : ℝ) < κ := by linarith
  rw [sdDeltaMax_ratio hκ1]
  have hs1 : (1 / 2 : ℝ) ≤ (κ - 1) / κ := by
    rw [le_div_iff₀ hκ0]
    nlinarith
  have hsq : (2 : ℝ) ≤ Real.sqrt (8 * (2 * κ - 1)) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by nlinarith)]
    nlinarith
  have hs2 : (1 / 2 : ℝ) * Real.sqrt (8 * (2 * κ - 1))
      ≤ Real.sqrt (8 * (2 * κ - 1)) - 1 := by
    linarith
  have hs3 : Real.sqrt (8 * κ) ≤ Real.sqrt (8 * (2 * κ - 1)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have h23 : (1 / 2 : ℝ) * ((1 / 2) * Real.sqrt (8 * (2 * κ - 1)))
      ≤ ((κ - 1) / κ) * (Real.sqrt (8 * (2 * κ - 1)) - 1) :=
    mul_le_mul hs1 hs2 (by positivity) (le_trans (by norm_num) hs1)
  have hstep1 : (11 / 2 : ℝ) * (1 / 2) * ((1 / 2) * Real.sqrt (8 * (2 * κ - 1)))
      ≤ (11 / 2) * ((κ - 1) / κ) * (Real.sqrt (8 * (2 * κ - 1)) - 1) := by
    have h := mul_le_mul_of_nonneg_left h23 (by norm_num : (0 : ℝ) ≤ 11 / 2)
    nlinarith
  have hstep2 : (11 / 2 : ℝ) * (1 / 2) * ((1 / 2) * Real.sqrt (8 * κ))
      ≤ (11 / 2) * (1 / 2) * ((1 / 2) * Real.sqrt (8 * (2 * κ - 1))) := by
    have hc0 : (0 : ℝ) ≤ (11 / 2) * (1 / 2) * (1 / 2) := by norm_num
    have h := mul_le_mul_of_nonneg_left hs3 hc0
    nlinarith
  have hs4 : Real.sqrt (8 * κ) = 2 * Real.sqrt (2 * κ) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (8 : ℝ) * κ = 4 * (2 * κ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hstep3 : (11 / 2 : ℝ) * (1 / 2) * ((1 / 2) * Real.sqrt (8 * κ))
      = (11 / 4) * Real.sqrt (2 * κ) := by
    rw [hs4]
    ring
  linarith [hstep1, hstep2, hstep3]

/-! ## The consequence: no absolute horizon constant -/

/-- **Theorem 104.1, the consequence.** For every `C > 0` there is `kappa > 1` such that at the
horizon `K = C kappa_CD ln(2 B_g/tau)` the stopped run's discounted signed drift
`sum_{k=1}^{K} r^{K-k} delta_k = r^{K-1} delta_1` exceeds `tau/4`: the residual (3.9) fails, so no
absolute constant `C` makes it true on this family. -/
theorem sd_no_absolute_horizon_constant (C : ℝ) (hC : 0 < C) :
    ∃ κ : ℝ, 1 < κ ∧
      sdTau / 4 <
        sdRate κ ^ (Nat.ceil (C * κ * Real.log (2 * sdBg / sdTau)) - 1) * sdDeltaMax κ := by
  set L : ℝ := Real.log (2 * sdBg / sdTau) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    rw [sdBg_eq, sdTau_eq]
    norm_num
  let κ0 : ℝ := max 2 ((320 * Real.exp (2 * C * L) / (11 * Real.sqrt 2)) ^ 2 + 1)
  have hκ0ge : (2 : ℝ) ≤ κ0 := le_max_left _ _
  have hκ0gt : 1 < κ0 := by linarith
  refine ⟨κ0, hκ0gt, ?_⟩
  set K : ℕ := Nat.ceil (C * κ0 * L) with hK
  have hx : 0 < C * κ0 * L := mul_pos (mul_pos hC (by linarith)) hLpos
  have hKpos : 0 < K := by
    rw [hK]
    exact Nat.ceil_pos.mpr hx
  have hK1 : 1 ≤ K := hKpos
  have hKle : ((K - 1 : ℕ) : ℝ) ≤ C * κ0 * L := by
    have h1 : (K : ℝ) < C * κ0 * L + 1 := by
      rw [hK]
      exact Nat.ceil_lt_add_one hx.le
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK1]
      norm_num
    linarith
  have hlogr : -Real.log (sdRate κ0) ≤ 2 / κ0 := by
    have hκ0pos : (0 : ℝ) < κ0 := by linarith
    have hlogeq : Real.log (sdRate κ0) = -Real.log (κ0 / (κ0 - 1)) := by
      rw [sdRate_eq hκ0gt,
        show (κ0 - 1) / κ0 = (κ0 / (κ0 - 1))⁻¹ by
          field_simp,
        Real.log_inv]
    rw [hlogeq, neg_neg]
    have hpos : 0 < κ0 / (κ0 - 1) := div_pos hκ0pos (by linarith)
    have h2 := Real.log_le_sub_one_of_pos hpos
    have heq : κ0 / (κ0 - 1) - 1 = 1 / (κ0 - 1) := by
      field_simp
      ring
    rw [heq] at h2
    have h3 : 1 / (κ0 - 1) ≤ 2 / κ0 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < κ0 - 1) hκ0pos]
      nlinarith
    linarith
  have ha : -(2 * C * L) ≤ ((K - 1 : ℕ) : ℝ) * Real.log (sdRate κ0) := by
    have hstep1 : ((K - 1 : ℕ) : ℝ) * (-Real.log (sdRate κ0))
        ≤ ((K - 1 : ℕ) : ℝ) * (2 / κ0) :=
      mul_le_mul_of_nonneg_left hlogr (Nat.cast_nonneg _)
    have hκ0pos : (0 : ℝ) < κ0 := by linarith
    have hstep2 : ((K - 1 : ℕ) : ℝ) * (2 / κ0) ≤ 2 * C * L := by
      have h1 : ((K - 1 : ℕ) : ℝ) * (2 / κ0) ≤ (C * κ0 * L) * (2 / κ0) :=
        mul_le_mul_of_nonneg_right hKle (by positivity)
      have heq : (C * κ0 * L) * (2 / κ0) = 2 * C * L := by
        field_simp
      linarith
    have hrew : ((K - 1 : ℕ) : ℝ) * Real.log (sdRate κ0)
        = -(((K - 1 : ℕ) : ℝ) * (-Real.log (sdRate κ0))) := by ring
    linarith
  have hκ0big : (320 * Real.exp (2 * C * L) / (11 * Real.sqrt 2)) ^ 2 < κ0 := by
    have h := le_max_right (2 : ℝ) ((320 * Real.exp (2 * C * L) / (11 * Real.sqrt 2)) ^ 2 + 1)
    linarith
  have hbase : (0 : ℝ) ≤ 320 * Real.exp (2 * C * L) / (11 * Real.sqrt 2) := by positivity
  have hsqrtκ : 320 * Real.exp (2 * C * L) / (11 * Real.sqrt 2) < Real.sqrt κ0 := by
    rw [Real.lt_sqrt hbase]
    exact hκ0big
  have h80 : 80 * Real.exp (2 * C * L) < (11 / 4) * Real.sqrt (2 * κ0) := by
    have hs2 : Real.sqrt (2 * κ0) = Real.sqrt 2 * Real.sqrt κ0 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) κ0]
    rw [hs2]
    have hpos : 0 < 11 * Real.sqrt 2 / 4 := by positivity
    have hmul := mul_lt_mul_of_pos_left hsqrtκ hpos
    have heq : 11 * Real.sqrt 2 / 4 * (320 * Real.exp (2 * C * L) / (11 * Real.sqrt 2))
        = 80 * Real.exp (2 * C * L) := by
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      ring
    have h3 : 11 * Real.sqrt 2 / 4 * Real.sqrt κ0
        = (11 / 4) * (Real.sqrt 2 * Real.sqrt κ0) := by ring
    rw [h3] at hmul
    linarith [hmul, heq]
  have hRlower := sdDeltaMax_ratio_lower hκ0ge
  have hR : 80 * Real.exp (2 * C * L) < sdDeltaMax κ0 / (sdTau / 4) :=
    lt_of_lt_of_le h80 hRlower
  have htau : sdTau / 4 = 1 / 80 := by
    rw [sdTau_eq]
    norm_num
  have hδ : Real.exp (2 * C * L) < sdDeltaMax κ0 := by
    rw [htau] at hR
    have h2 : sdDeltaMax κ0 / (1 / 80 : ℝ) = 80 * sdDeltaMax κ0 := by
      field_simp
    rw [h2] at hR
    linarith
  have hlogδ : 2 * C * L < Real.log (sdDeltaMax κ0) := by
    have h := Real.log_lt_log (Real.exp_pos (2 * C * L)) hδ
    rwa [Real.log_exp] at h
  have hDpos : 0 < sdDeltaMax κ0 := lt_trans (Real.exp_pos _) hδ
  have hp1 : sdRate κ0 ^ (K - 1)
      = Real.exp (((K - 1 : ℕ) : ℝ) * Real.log (sdRate κ0)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (sdRate_pos hκ0gt), mul_comm]
  have hprod_gt : 1 < sdRate κ0 ^ (K - 1) * sdDeltaMax κ0 := by
    calc (1 : ℝ) = Real.exp 0 := by rw [Real.exp_zero]
      _ < Real.exp (((K - 1 : ℕ) : ℝ) * Real.log (sdRate κ0) + Real.log (sdDeltaMax κ0)) := by
          apply Real.exp_lt_exp.mpr
          linarith
      _ = sdRate κ0 ^ (K - 1) * sdDeltaMax κ0 := by
          rw [Real.exp_add, ← hp1, Real.exp_log hDpos]
  rw [htau]
  linarith

end QuantumMachineLearning.QuantumBoltzmannTraining
