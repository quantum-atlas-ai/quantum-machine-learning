module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# Theorem 95.1: the diagonal instance `D_m` (exact hitting time, order independence, the `c_F` gap)

Round 95 (`round95-lower-bound-final.md`, sections 1.2--1.4) closes the lower-bound side of item 7U
as far as the record can take it by an explicit admissible instance on which the record's clipped
Gauss--Seidel learner (Algorithm 88: band `R' = eps/2`, step `1/Lambda`, a fresh uniform permutation
at every sweep, an admissible measurable bias field) has an **exact** hitting time.

The instance is `D_m = diag(1/kappa, ..., 1/kappa, 1)`: `m - 1` slow coordinates of curvature
`1/kappa = lambda_min` and one fast coordinate of curvature `1 = Lambda`, with
`F(x) = (1/2) x^T D_m x`, `x* = 0`, `f = D_m x`. The bias field is the conservative
`b_j(x) = -b_inf sign(f_j(x))` with `b_inf = 3 eps / 16`, and the model's bias budget is
`b_inf + g <= eps / 4`. The coordinates are **exactly decoupled**: the query of coordinate `j` sees
`u - b_inf` with `u = |f_j|`, the clipped movement is `(u - b_inf - R')_+`, and the update touches no
other coordinate.

## What is proved here

1. **The constants.** `b_inf = 3 eps/16`, `R' = eps/2`, `B_g = R' + b_inf + g`, and the model's
   `b_inf + g <= eps/4` give `B_g <= 3 eps/4 < eps` (`diagBg_lt_eps`): `eps > B_g` is a consequence
   of the bias budget, not an extra hypothesis.
2. **The per-sweep contraction and the exact closed form.** One sweep maps a slow coordinate's
   magnitude by `u^+ = u - (u - B_g)/kappa = (1 - 1/kappa) u + B_g/kappa`
   (`DiagSetup.slowMap`; at `g = 0` this is the clipped step, `slowUpdate_eq_slowMap`), and `k`
   sweeps give `u_k = B_g + (R0 - B_g) (1 - 1/kappa)^k` (`iterate_closed`). The trajectory never
   enters the band (`iterate_gt`), which is why the recursion needs no case distinction.
3. **The exact hitting time, (1.1).**
   `k* = ceil ( log((R0 - B_g)/(eps - B_g)) / log(kappa/(kappa - 1)) )` (`DiagSetup.kstar`), and
   `k* <= k <-> u_k <= eps` (`kstar_spec`): `k*` sweeps suffice (`hit_at_kstar`) and no earlier
   sweep is `eps`-good (`not_hit_of_lt`).
4. **`k* = Theta(kappa)`, `m`-free.** `(kappa/2) L <= k*` and `k* <= ceil (kappa L) <= 2 kappa L`
   (`kstar_lower`, `kstar_le_ceil_mul`, `kstar_le_two_kappa`), where
   `L = log((R0 - B_g)/(eps - B_g))`. Since `k*`'s definition does not mention `m` the sweep count
   is `m`-free, so the preparation count `N = m k* n_s` is `Omega(m kappa n_s)`
   (`preparation_lower_bound`).
5. **Order independence, section 1.2.** On a decoupled instance every sweep order applies the same
   map to every coordinate; for any sequence of orders (fixed, cyclic or i.i.d. uniform, and
   possibly different at each sweep) a slow coordinate's magnitude after `k` sweeps is the closed
   form, so the first `eps`-good sweep is `k*` whatever the orders (`foldl_coordStep_apply`,
   `foldl_coordStep_eq_of_forall_mem`, `DiagSetup.trajectory_slow`,
   `DiagSetup.hitting_order_independent`).
6. **The `c_F` gap, Corollary 95.1.**
   `c_F = lambda_min/(2 m Lambda) = 1/(2 m kappa)` (`DiagSetup.cF`); the slow potential
   `V_slow = sum_{j <= m-1} f_j^2/(2 lambda_min)` squares the coordinate contraction, so its
   per-sweep rate is `rate_V = 2 log(kappa/(kappa - 1))` (`DiagSetup.rateV`) and
   `rate_V / c_F = 4 m * (kappa log(kappa/(kappa - 1)))` with
   `1 <= kappa log(kappa/(kappa - 1)) <= 2` (`rateV_over_cF`, `four_m_le_rateV_over_cF`,
   `rateV_over_cF_le_eight_m`). So the hypothesis of Proposition 92.3 (`c_F` tight) fails by a
   factor `4m` on `D_m`: the potential contracts `4m` times faster than `c_F` predicts. The
   gradient magnitude's rate `log(kappa/(kappa - 1)) = 1/kappa (1 + O(1/kappa))` is
   `2 m (1 + O(1/kappa))` times `c_F` (`coordRate_over_cF`, `two_m_le_coordRate_over_cF`,
   `coordRate_over_cF_le_four_m`), one factor of `m` less.
7. **Noise only helps the clock.** With a readout error up to `g` the equality becomes the inequality
   `u_{k+1} <= u_k (1 - 1/kappa) + B_g/kappa`; `hit_of_le_recursion` shows that `k*` is then still an
   upper bound on the hitting sweep. The exact formula (3) is the `g = 0` case of the archived
   numerical checks (`G_ERR = 0` in `experiments/round77_lower_bound_final_check.py`).

## What is a field and what is proved

`DiagSetup` records the instance and the theorem's hypotheses: `m >= 2`, `kappa >= 2`, `eps > 0`,
`g >= 0`, `b_inf + g <= eps/4` (written `g <= eps/16` with `b_inf = 3 eps/16` fixed), `B_g < R0` and
`eps < R0` (the paper's `R0 = 10 eps`). Those are only the paper's data. Everything else is proved:
the constant arithmetic, the clipped one-step map, the closed form, the hitting-time formula and its
`Theta(kappa)` reading, the order independence, and the `c_F` ratio. In particular nothing is assumed
about the sweep order -- that is the content of claim 5.

Not formalised: the ledger's copy cost `n_s` (only its positivity and its place in `N = m k* n_s`
are used), the construction of the learner on `D_m` from the device model (the module starts from the
scalar magnitude recursion that the paper derives for one slow coordinate), and the residual step
`max_j |f_j| <= eps` at the sweep head (the statements are about the slow block's maximum, the fast
coordinate being at `B_g < eps` after one sweep).

## Numerics

The archived script `experiments/round77_lower_bound_final_check.py` (block B) simulates the learner
on `D_m` and compares with (1.1): `k* = 33, 338, 3393` at `kappa = 10, 100, 1000` with the
conservative bias (`28, 293, 2943` at `b_inf = 0`), `R0 = 10 eps`, and the run ends with
`CHECKS_OK`. The same constants here: `eps = 0.1` gives `B_g = 11 eps/16 = 0.06875`,
`L = log(29.8)`, and `k* = ceil(ln(29.8)/ln(10/9)) = 33`, `ceil(ln(29.8)/ln(100/99)) = 338`,
`ceil(ln(29.8)/ln(1000/999)) = 3393`.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-! ## The constants of the diagonal instance -/

/-- `b_inf := 3 eps / 16`: the budget of the conservative bias field
`b_j(x) = -b_inf sign(f_j(x))` of Theorem 95.1 (the paper's `b_inf + g <= eps / 4`). -/
noncomputable def diagBiasInf (ε : ℝ) : ℝ := 3 * ε / 16

/-- `R' := eps / 2`: the clipping band of Algorithm 88. -/
noncomputable def diagBand (ε : ℝ) : ℝ := ε / 2

/-- `B_g := R' + b_inf + g`: the band plus the bias-and-noise floor; the fixed point of the slow
coordinate recursion of Theorem 95.1. -/
noncomputable def diagBg (ε g : ℝ) : ℝ := diagBand ε + diagBiasInf ε + g

theorem diagBand_pos {ε : ℝ} (hε : 0 < ε) : 0 < diagBand ε := by
  unfold diagBand
  linarith

theorem diagBiasInf_pos {ε : ℝ} (hε : 0 < ε) : 0 < diagBiasInf ε := by
  unfold diagBiasInf
  linarith

theorem diagBg_pos {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) : 0 < diagBg ε g := by
  unfold diagBg
  have h1 := diagBand_pos hε
  have h2 := diagBiasInf_pos hε
  linarith

/-- **The constant arithmetic of Theorem 95.1.** With `b_inf = 3 eps/16`, `R' = eps/2` and the
model's `b_inf + g <= eps/4` (written `g <= eps/16`), the band floor is `B_g <= 3 eps/4 < eps`. So
`eps > B_g` is a consequence of the bias budget and not an extra hypothesis. -/
theorem diagBg_lt_eps {ε g : ℝ} (hε : 0 < ε) (hg4 : g ≤ ε / 16) : diagBg ε g < ε := by
  unfold diagBg diagBand diagBiasInf
  linarith

theorem diagBg_le_three_quarters {ε g : ℝ} (hg4 : g ≤ ε / 16) : diagBg ε g ≤ 3 * ε / 4 := by
  unfold diagBg diagBand diagBiasInf
  linarith

theorem diagBand_lt_diagBg {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) : diagBand ε < diagBg ε g := by
  unfold diagBg
  have h := diagBiasInf_pos hε
  linarith

/-! ## The `kappa` arithmetic of the contraction -/

/-- `0 < 1 - 1/kappa` for `kappa >= 2`: the per-sweep contraction factor of every slow coordinate is
positive. -/
theorem one_sub_inv_kappa_pos {κ : ℝ} (hκ : 2 ≤ κ) : 0 < 1 - 1 / κ := by
  have h0 : (0 : ℝ) < κ := by linarith
  rw [sub_pos, div_lt_one h0]
  linarith

theorem one_sub_inv_kappa_lt_one {κ : ℝ} (hκ : 2 ≤ κ) : 1 - 1 / κ < 1 := by
  have h0 : (0 : ℝ) < κ := by linarith
  have h : 0 < 1 / κ := div_pos one_pos h0
  linarith

/-- `log(1 - 1/kappa) = -log(kappa/(kappa - 1))`: the logarithm of the per-sweep contraction. -/
theorem log_one_sub_inv_kappa {κ : ℝ} (hκ : 2 ≤ κ) :
    Real.log (1 - 1 / κ) = - Real.log (κ / (κ - 1)) := by
  have h0 : (0 : ℝ) < κ := by linarith
  have h2 : 1 - 1 / κ = (κ / (κ - 1))⁻¹ := by
    rw [inv_div]
    field_simp
  rw [h2, Real.log_inv]

theorem log_kappa_div_pred_pos {κ : ℝ} (hκ : 2 ≤ κ) : 0 < Real.log (κ / (κ - 1)) := by
  apply Real.log_pos
  rw [one_lt_div (by linarith : (0 : ℝ) < κ - 1)]
  linarith

/-- `log(kappa/(kappa - 1)) <= 2/kappa`: `log x <= x - 1` at `x = kappa/(kappa - 1)`, and
`kappa/(kappa - 1) - 1 = 1/(kappa - 1) <= 2/kappa`. -/
theorem log_kappa_div_pred_le_two_over_kappa {κ : ℝ} (hκ : 2 ≤ κ) :
    Real.log (κ / (κ - 1)) ≤ 2 / κ := by
  have h0 : (0 : ℝ) < κ := by linarith
  have hp : 0 < κ / (κ - 1) := div_pos h0 (by linarith)
  have h := Real.log_le_sub_one_of_pos hp
  have hx : κ / (κ - 1) - 1 = 1 / (κ - 1) := by
    rw [div_sub_one (by linarith : κ - 1 ≠ 0)]
    ring_nf
  have h2 : 1 / (κ - 1) ≤ 2 / κ := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < κ - 1) h0]
    nlinarith
  linarith

/-- `1/kappa <= log(kappa/(kappa - 1))`: `log y <= y - 1` at `y = 1 - 1/kappa`. -/
theorem one_over_kappa_le_log {κ : ℝ} (hκ : 2 ≤ κ) :
    1 / κ ≤ Real.log (κ / (κ - 1)) := by
  have hy : 0 < 1 - 1 / κ := one_sub_inv_kappa_pos hκ
  have h := Real.log_le_sub_one_of_pos hy
  have hlog := log_one_sub_inv_kappa hκ
  linarith

/-- `1 <= kappa log(kappa/(kappa - 1))` for `kappa >= 2`. -/
theorem one_le_kappa_mul_log {κ : ℝ} (hκ : 2 ≤ κ) :
    1 ≤ κ * Real.log (κ / (κ - 1)) := by
  have h0 : (0 : ℝ) < κ := by linarith
  have h := mul_le_mul_of_nonneg_left (one_over_kappa_le_log hκ) h0.le
  have h1 : κ * (1 / κ) = 1 := by
    rw [mul_one_div, div_self (ne_of_gt h0)]
  linarith

/-- `kappa log(kappa/(kappa - 1)) <= 2` for `kappa >= 2`: with the previous lemma,
`kappa log(kappa/(kappa - 1))` is in `[1, 2]`, the exact `O(1/kappa)` factor of Corollary 95.1. -/
theorem kappa_mul_log_le_two {κ : ℝ} (hκ : 2 ≤ κ) :
    κ * Real.log (κ / (κ - 1)) ≤ 2 := by
  have h0 : (0 : ℝ) < κ := by linarith
  have h := mul_le_mul_of_nonneg_left (log_kappa_div_pred_le_two_over_kappa hκ) h0.le
  have h1 : κ * (2 / κ) = 2 := by
    field_simp
  linarith

/-! ## Order independence on a decoupled instance -/

section OrderIndependence

variable {ι : Type*} [DecidableEq ι]

/-- One coordinate step of a decoupled sweep: coordinate `i` is replaced by `psi i (x i)`, all
other coordinates are untouched. -/
def coordStep (psi : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) : ι → ℝ :=
  Function.update x i (psi i (x i))

@[simp]
theorem coordStep_self (psi : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) :
    coordStep psi i x i = psi i (x i) := by
  unfold coordStep
  exact Function.update_self i (psi i (x i)) x

theorem coordStep_of_ne (psi : ι → ℝ → ℝ) {i j : ι} (h : j ≠ i) (x : ι → ℝ) :
    coordStep psi i x j = x j := by
  unfold coordStep
  exact Function.update_of_ne h (psi i (x i)) x

/-- The coordinate steps of a decoupled sweep commute. -/
theorem coordStep_comm (psi : ι → ℝ → ℝ) {i j : ι} (h : i ≠ j) (x : ι → ℝ) :
    coordStep psi i (coordStep psi j x) = coordStep psi j (coordStep psi i x) := by
  have h1 : (Function.update x j (psi j (x j))) i = x i :=
    Function.update_of_ne h (psi j (x j)) x
  have h2 : (Function.update x i (psi i (x i))) j = x j :=
    Function.update_of_ne (Ne.symm h) (psi i (x i)) x
  show Function.update (coordStep psi j x) i (psi i ((coordStep psi j x) i))
      = Function.update (coordStep psi i x) j (psi j ((coordStep psi i x) j))
  rw [show coordStep psi j x = Function.update x j (psi j (x j)) from rfl,
    show coordStep psi i x = Function.update x i (psi i (x i)) from rfl, h1, h2]
  exact (Function.update_comm h (psi i (x i)) (psi j (x j)) x).symm

/-- A sweep visits a list of coordinates in order: folding `coordStep` over the list. Each visited
coordinate has `psi` applied to its initial value exactly once, and the result does not depend on
the order of the visits. -/
theorem foldl_coordStep_apply (psi : ι → ℝ → ℝ) (l : List ι) (hnd : l.Nodup) (x : ι → ℝ) (i : ι) :
    (l.foldl (fun x c => coordStep psi c x) x) i = if i ∈ l then psi i (x i) else x i := by
  induction l generalizing x with
  | nil => simp
  | cons j l ih =>
      have hnd' : l.Nodup := (List.nodup_cons.mp hnd).2
      have hjl : j ∉ l := (List.nodup_cons.mp hnd).1
      rw [List.foldl_cons, ih hnd' (coordStep psi j x)]
      by_cases hij : i = j
      · subst hij
        simp [hjl]
      · have hstep : coordStep psi j x i = x i := coordStep_of_ne psi hij x
        rw [hstep]
        by_cases hil : i ∈ l
        · have hmem : i ∈ j :: l := by
            rw [List.mem_cons]
            exact Or.inr hil
          simp [hil, hmem]
        · have hmem : i ∉ j :: l := by
            rw [List.mem_cons, not_or]
            exact ⟨hij, hil⟩
          simp [hil, hmem]

/-- **Order independence of one sweep**: two orders that visit the same set of coordinates, each
coordinate once, give the same head. -/
theorem foldl_coordStep_eq_of_forall_mem (psi : ι → ℝ → ℝ) {l₁ l₂ : List ι}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hm₁ : ∀ i, i ∈ l₁) (hm₂ : ∀ i, i ∈ l₂) (x : ι → ℝ) :
    l₁.foldl (fun x c => coordStep psi c x) x = l₂.foldl (fun x c => coordStep psi c x) x := by
  funext i
  rw [foldl_coordStep_apply psi l₁ hnd₁ x i, foldl_coordStep_apply psi l₂ hnd₂ x i]
  simp [hm₁ i, hm₂ i]

end OrderIndependence

/-! ## The instance and its hypotheses -/

/-- The diagonal instance `D_m = diag(1/kappa, ..., 1/kappa, 1)` of Theorem 95.1 and the hypotheses
the theorem uses. `kappa = kappa_CD` is the condition number, `eps` the target tolerance, `g` the
device's estimation error, `R0 = max_{j <= m-1} |f_j(x^0)|` the initial maximum over the slow block,
and `m >= 2` the dimension (`m - 1` slow coordinates and one fast coordinate).

The paper's hypotheses on the constants are `b_inf + g <= eps/4`, `R0 > B_g` and `eps > B_g`; the
last one is *derived* (`DiagSetup.Bg_lt_eps`), and `eps < R0` (the paper's `R0 = 10 eps`) is carried
as `hεR0` so that `L = log((R0 - B_g)/(eps - B_g))` is positive. -/
structure DiagSetup where
  /-- `m`, the dimension (`m >= 2`). -/
  m : ℕ
  /-- `kappa_CD = Lambda / lambda_min`, the condition number of `D_m`. -/
  κ : ℝ
  /-- `eps`, the target tolerance on `max_j |f_j|`. -/
  ε : ℝ
  /-- `R0 = max_{j <= m-1} |f_j(x^0)|`, the initial maximum over the slow block. -/
  R0 : ℝ
  /-- `g`, the device's estimation error (`g = 0` in the archived numerical checks). -/
  g : ℝ
  /-- `m >= 2`: at least one slow coordinate and one fast coordinate. -/
  hm : 2 ≤ m
  /-- `kappa >= 2`. -/
  hκ : 2 ≤ κ
  /-- `eps > 0`. -/
  hε : 0 < ε
  /-- `g >= 0`. -/
  hg : 0 ≤ g
  /-- `b_inf + g <= eps/4` with `b_inf = 3 eps/16`, i.e. `g <= eps/16`: the model's bias budget. -/
  hg4 : g ≤ ε / 16
  /-- `eps < R0` (the paper's `R0 = 10 eps`); it makes `L > 0`. -/
  hεR0 : ε < R0
  /-- `R0 > B_g`: the initial head is above the band floor. -/
  hR0 : diagBg ε g < R0

namespace DiagSetup

variable (D : DiagSetup)

/-- `B_g = R' + b_inf + g`, the fixed point of the slow-coordinate recursion. -/
noncomputable def Bg : ℝ := diagBg D.ε D.g

/-- `lambda_min = 1/kappa`, the curvature of the slow coordinates of `D_m`. -/
noncomputable def lam : ℝ := 1 / D.κ

/-- The per-sweep contraction factor `1 - 1/kappa` of every slow coordinate. -/
noncomputable def slowFactor : ℝ := 1 - 1 / D.κ

theorem Bg_eq : D.Bg = diagBand D.ε + diagBiasInf D.ε + D.g := rfl

theorem Bg_pos : 0 < D.Bg := diagBg_pos D.hε D.hg

/-- `eps > B_g`: derived from the bias budget (`diagBg_lt_eps`). -/
theorem Bg_lt_eps : D.Bg < D.ε := diagBg_lt_eps D.hε D.hg4

theorem eps_sub_Bg_pos : 0 < D.ε - D.Bg := sub_pos.mpr D.Bg_lt_eps

theorem R0_sub_Bg_pos : 0 < D.R0 - D.Bg := sub_pos.mpr D.hR0

theorem slowFactor_pos : 0 < D.slowFactor := one_sub_inv_kappa_pos D.hκ

theorem slowFactor_lt_one : D.slowFactor < 1 := one_sub_inv_kappa_lt_one D.hκ

theorem slowFactor_nonneg : 0 ≤ D.slowFactor := D.slowFactor_pos.le

/-- `L := log((R0 - B_g)/(eps - B_g))`: the numerator of the hitting-time formula (1.1). It is
positive because `eps < R0`. -/
noncomputable def L : ℝ := Real.log ((D.R0 - D.Bg) / (D.ε - D.Bg))

theorem L_pos : 0 < D.L := by
  unfold L
  apply Real.log_pos
  rw [one_lt_div D.eps_sub_Bg_pos]
  linarith [D.hεR0]

/-! ## The slow-coordinate recursion -/

/-- One sweep of a slow coordinate of `D_m` seen on the gradient magnitude `u = |f_j|`:
`u^+ = u - (u - B_g)/kappa = (1 - 1/kappa) u + B_g/kappa`. -/
noncomputable def slowMap (u : ℝ) : ℝ := u - (u - D.Bg) / D.κ

/-- `slowMap` in the affine form of Theorem 95.1: `u^+ = (1 - 1/kappa) u + B_g/kappa`. -/
theorem slowMap_eq (u : ℝ) : D.slowMap u = D.slowFactor * u + D.Bg / D.κ := by
  unfold slowMap slowFactor
  field_simp
  ring

/-- The contraction-centred affine form: `u^+ = B_g + (1 - 1/kappa) (u - B_g)`. -/
theorem slowMap_affine (u : ℝ) : D.slowMap u = D.Bg + D.slowFactor * (u - D.Bg) := by
  unfold slowMap slowFactor
  field_simp
  ring

theorem slowMap_mono : Monotone D.slowMap := by
  intro a b hab
  rw [D.slowMap_affine a, D.slowMap_affine b]
  have hf := D.slowFactor_pos.le
  nlinarith

/-- Above the band the recursion stays above the band: `B_g < u -> B_g < u^+`. -/
theorem slowMap_gt {u : ℝ} (hu : D.Bg < u) : D.Bg < D.slowMap u := by
  rw [D.slowMap_affine]
  have h : 0 < D.slowFactor * (u - D.Bg) :=
    mul_pos D.slowFactor_pos (by linarith)
  linarith

/-- **The exact closed form of Theorem 95.1**: `k` sweeps send `u0` to
`B_g + (u0 - B_g) (1 - 1/kappa)^k`. -/
theorem iterate_closed (u0 : ℝ) (k : ℕ) :
    (D.slowMap^[k]) u0 = D.Bg + (u0 - D.Bg) * D.slowFactor ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, D.slowMap_affine, pow_succ]
      ring

/-- The trajectory never enters the band (so the recursion needs no case distinction). -/
theorem iterate_gt {u0 : ℝ} (hu0 : D.Bg < u0) (k : ℕ) : D.Bg < (D.slowMap^[k]) u0 := by
  rw [D.iterate_closed]
  have h : 0 < (u0 - D.Bg) * D.slowFactor ^ k :=
    mul_pos (by linarith) (pow_pos D.slowFactor_pos k)
  linarith

/-- The clipped Gauss--Seidel step of one slow coordinate at gradient magnitude `u`: the device
reports `u - b_inf` (the conservative field `b_j = -b_inf sign(f_j)`), the clipped movement is
`(|Phi| - R')_+ = (u - b_inf - R')_+`, the curvature is `1/kappa` and the step is `1/Lambda = 1`, so
`u^+ = u - (1/kappa) (u - b_inf - R')_+`. -/
noncomputable def slowUpdate (u : ℝ) : ℝ :=
  u - (1 / D.κ) * max (u - diagBiasInf D.ε - diagBand D.ε) 0

/-- **The one-step map of Theorem 95.1, (1.2).** With exact readout (`g = 0`), above the band the
clipped step is the affine map `u^+ = u - (u - B_g)/kappa`. -/
theorem slowUpdate_eq_slowMap (hg0 : D.g = 0) {u : ℝ} (hu : D.Bg < u) :
    D.slowUpdate u = D.slowMap u := by
  have hmax : max (u - diagBiasInf D.ε - diagBand D.ε) 0 = u - D.Bg := by
    have h0 : 0 ≤ u - diagBiasInf D.ε - diagBand D.ε := by
      rw [show D.Bg = diagBg D.ε D.g from rfl,
        show diagBg D.ε D.g = diagBand D.ε + diagBiasInf D.ε + D.g from rfl, hg0] at hu
      linarith
    rw [max_eq_left h0]
    rw [show D.Bg = diagBg D.ε D.g from rfl,
      show diagBg D.ε D.g = diagBand D.ε + diagBiasInf D.ε + D.g from rfl, hg0]
    ring
  unfold slowUpdate slowMap
  rw [hmax]
  ring

/-! ## The hitting criterion and the exact hitting sweep `k*` -/

/-- The hitting criterion in closed form: `u_k <= eps` iff
`(R0 - B_g)(1 - 1/kappa)^k <= eps - B_g`. -/
theorem hit_iff (k : ℕ) :
    (D.slowMap^[k]) D.R0 ≤ D.ε ↔ (D.R0 - D.Bg) * D.slowFactor ^ k ≤ D.ε - D.Bg := by
  rw [D.iterate_closed]
  constructor <;> intro h <;> linarith

/-- The hitting criterion in logarithmic form: `u_k <= eps` iff
`L <= k log(kappa/(kappa - 1))`. -/
theorem hit_iff_log (k : ℕ) :
    (D.slowMap^[k]) D.R0 ≤ D.ε ↔ D.L ≤ (k : ℝ) * Real.log (D.κ / (D.κ - 1)) := by
  rw [D.hit_iff]
  have hR0 : 0 < D.R0 - D.Bg := D.R0_sub_Bg_pos
  have heB : 0 < D.ε - D.Bg := D.eps_sub_Bg_pos
  have hpow : 0 < D.slowFactor ^ k := pow_pos D.slowFactor_pos k
  have hprod : 0 < (D.R0 - D.Bg) * D.slowFactor ^ k := mul_pos hR0 hpow
  have hlogX : Real.log ((D.R0 - D.Bg) * D.slowFactor ^ k)
      = Real.log (D.R0 - D.Bg) + (k : ℝ) * Real.log D.slowFactor := by
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hpow), Real.log_pow]
  have hlogf : Real.log D.slowFactor = - Real.log (D.κ / (D.κ - 1)) := by
    unfold slowFactor
    exact log_one_sub_inv_kappa D.hκ
  have hL : D.L = Real.log (D.R0 - D.Bg) - Real.log (D.ε - D.Bg) := by
    unfold L
    rw [Real.log_div (ne_of_gt hR0) (ne_of_gt heB)]
  rw [← Real.log_le_log_iff hprod heB, hlogX, hlogf, hL]
  constructor <;> intro h <;> linarith

/-- **`k*` of Theorem 95.1, (1.1)**:
`k* = ceil ( log((R0 - B_g)/(eps - B_g)) / log(kappa/(kappa - 1)) )`. The definition mentions
neither `m` nor the dimension of the fast block: the sweep count is `m`-free by construction. -/
noncomputable def kstar : ℕ := Nat.ceil (D.L / Real.log (D.κ / (D.κ - 1)))

/-- **Theorem 95.1, (1.1)**: `k* <= k` exactly when the slow block is `eps`-good after `k` sweeps. -/
theorem kstar_spec (k : ℕ) : D.kstar ≤ k ↔ (D.slowMap^[k]) D.R0 ≤ D.ε := by
  have hlogpos : 0 < Real.log (D.κ / (D.κ - 1)) := log_kappa_div_pred_pos D.hκ
  have hL : D.L = Real.log ((D.R0 - D.Bg) / (D.ε - D.Bg)) := rfl
  rw [D.hit_iff_log, show D.kstar = Nat.ceil (D.L / Real.log (D.κ / (D.κ - 1))) from rfl,
    Nat.ceil_le, div_le_iff₀ hlogpos, hL]

/-- `k*` sweeps suffice: the first `eps`-good sweep is at most `k*`. -/
theorem hit_at_kstar : (D.slowMap^[D.kstar]) D.R0 ≤ D.ε :=
  (D.kstar_spec D.kstar).mp le_rfl

/-- No earlier sweep is `eps`-good: for `k < k*` the slow block is still strictly above `eps`. -/
theorem not_hit_of_lt {k : ℕ} (hk : k < D.kstar) : D.ε < (D.slowMap^[k]) D.R0 := by
  by_contra h
  push Not at h
  exact absurd ((D.kstar_spec k).mpr h) (not_le.mpr hk)

/-- **The lower half of `k* = Theta(kappa)`**: `k* >= (kappa/2) L`. -/
theorem kstar_lower : (D.κ / 2) * D.L ≤ (D.kstar : ℝ) := by
  have hlogpos : 0 < Real.log (D.κ / (D.κ - 1)) := log_kappa_div_pred_pos D.hκ
  have hinv : D.κ / 2 ≤ 1 / Real.log (D.κ / (D.κ - 1)) := by
    rw [le_div_iff₀ hlogpos]
    nlinarith [kappa_mul_log_le_two D.hκ]
  have hstep : (D.κ / 2) * D.L ≤ (1 / Real.log (D.κ / (D.κ - 1))) * D.L :=
    mul_le_mul_of_nonneg_right hinv D.L_pos.le
  have hceil : D.L / Real.log (D.κ / (D.κ - 1)) ≤ (D.kstar : ℝ) := by
    rw [show D.kstar = Nat.ceil (D.L / Real.log (D.κ / (D.κ - 1))) from rfl]
    exact Nat.le_ceil _
  calc (D.κ / 2) * D.L ≤ (1 / Real.log (D.κ / (D.κ - 1))) * D.L := hstep
    _ = D.L / Real.log (D.κ / (D.κ - 1)) := by ring
    _ ≤ (D.kstar : ℝ) := hceil

/-- **The upper half of `k* = Theta(kappa)`**: `k* <= ceil(kappa L)`. -/
theorem kstar_le_ceil_mul : D.kstar ≤ Nat.ceil (D.κ * D.L) := by
  have hlogpos : 0 < Real.log (D.κ / (D.κ - 1)) := log_kappa_div_pred_pos D.hκ
  have hinv : 1 / Real.log (D.κ / (D.κ - 1)) ≤ D.κ := by
    rw [div_le_iff₀ hlogpos]
    exact one_le_kappa_mul_log D.hκ
  have hA : D.L / Real.log (D.κ / (D.κ - 1)) ≤ D.κ * D.L := by
    have h := mul_le_mul_of_nonneg_right hinv D.L_pos.le
    calc D.L / Real.log (D.κ / (D.κ - 1))
        = (1 / Real.log (D.κ / (D.κ - 1))) * D.L := by ring
      _ ≤ D.κ * D.L := h
  show D.kstar ≤ Nat.ceil (D.κ * D.L)
  rw [show D.kstar = Nat.ceil (D.L / Real.log (D.κ / (D.κ - 1))) from rfl]
  exact Nat.ceil_le_ceil hA

/-- `k* <= 2 kappa L` whenever `1 <= kappa L` (always true in the application, where `L > 0` and
`kappa >= 2`). -/
theorem kstar_le_two_kappa (hκL : 1 ≤ D.κ * D.L) : (D.kstar : ℝ) ≤ 2 * D.κ * D.L := by
  have h1 : (D.kstar : ℝ) ≤ (Nat.ceil (D.κ * D.L) : ℝ) := by
    exact_mod_cast D.kstar_le_ceil_mul
  have h2 : (Nat.ceil (D.κ * D.L) : ℝ) < D.κ * D.L + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

/-- **The ledger**: `N = m k* n_s = Omega(m kappa n_s)` on `D_m`. -/
theorem preparation_lower_bound (ns : ℝ) (hns : 0 < ns) :
    (ns * (D.m : ℝ) * D.κ / 2) * D.L ≤ (D.m : ℝ) * (D.kstar : ℝ) * ns := by
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := by exact_mod_cast Nat.zero_le D.m
  have hstep : ((D.κ / 2) * D.L) * (D.m : ℝ) ≤ (D.kstar : ℝ) * (D.m : ℝ) :=
    mul_le_mul_of_nonneg_right D.kstar_lower hm0
  have hstep' : (((D.κ / 2) * D.L) * (D.m : ℝ)) * ns
      ≤ ((D.kstar : ℝ) * (D.m : ℝ)) * ns :=
    mul_le_mul_of_nonneg_right hstep hns.le
  calc (ns * (D.m : ℝ) * D.κ / 2) * D.L = (((D.κ / 2) * D.L) * (D.m : ℝ)) * ns := by ring
    _ ≤ ((D.kstar : ℝ) * (D.m : ℝ)) * ns := hstep'
    _ = (D.m : ℝ) * (D.kstar : ℝ) * ns := by ring

/-- `k*` does not depend on `m`: two instances with the same `kappa`, `eps`, `R0` and `g` have the
same hitting sweep. -/
theorem kstar_congr (D₁ D₂ : DiagSetup) (hκ : D₁.κ = D₂.κ) (hε : D₁.ε = D₂.ε)
    (hR0 : D₁.R0 = D₂.R0) (hg : D₁.g = D₂.g) : D₁.kstar = D₂.kstar := by
  have hBg : D₁.Bg = D₂.Bg := by
    unfold Bg
    rw [hε, hg]
  have hL : D₁.L = D₂.L := by
    unfold L
    rw [hBg, hε, hR0]
  unfold kstar
  rw [hL, hκ]



/-! ## The sweep of `D_m` and the order independence of `k*` -/

/-- The per-coordinate map of one sweep of `D_m`, on the gradient magnitudes: every slow coordinate
is updated by `slowMap`; the single fast coordinate (`j = m - 1`, curvature `1 = Lambda`) is put
exactly at `B_g` by the same rule, which is irrelevant to the hitting time because `B_g < eps`. -/
noncomputable def headStep (i : Fin D.m) (u : ℝ) : ℝ :=
  if i.val + 1 = D.m then D.Bg else D.slowMap u

/-- One sweep in the order `l`. -/
noncomputable def sweep (l : List (Fin D.m)) (x : Fin D.m → ℝ) : Fin D.m → ℝ :=
  l.foldl (fun x c => coordStep D.headStep c x) x

/-- On a slow coordinate (`j + 1 != m`) every sweep order applies the same map `slowMap`, whatever
the order. -/
theorem sweep_slow {l : List (Fin D.m)} (hnd : l.Nodup) (hmem : ∀ i, i ∈ l) (x : Fin D.m → ℝ)
    {i : Fin D.m} (hslow : i.val + 1 ≠ D.m) :
    D.sweep l x i = D.slowMap (x i) := by
  unfold sweep
  rw [foldl_coordStep_apply D.headStep l hnd x i]
  have hmem' : i ∈ l := hmem i
  have hone : (if i ∈ l then D.headStep i (x i) else x i) = D.headStep i (x i) := by
    simp [hmem']
  rw [hone]
  unfold headStep
  simp [hslow]

/-- The head magnitudes after `k` sweeps, the `s`-th sweep using the order `ords s`. -/
noncomputable def trajectory (ords : ℕ → List (Fin D.m)) (x : Fin D.m → ℝ) (k : ℕ) :
    Fin D.m → ℝ :=
  Nat.rec x (fun s xs => D.sweep (ords s) xs) k

/-- **Order independence of the trajectory**: on a slow coordinate the magnitude after `k` sweeps is
the closed form, for every sequence of sweep orders. -/
theorem trajectory_slow {ords : ℕ → List (Fin D.m)}
    (hnd : ∀ s, (ords s).Nodup) (hmem : ∀ s, ∀ i, i ∈ ords s)
    (x : Fin D.m → ℝ) {i : Fin D.m} (hslow : i.val + 1 ≠ D.m) (k : ℕ) :
    D.trajectory ords x k i = (D.slowMap^[k]) (x i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show D.trajectory ords x (k + 1) i = (D.slowMap^[k + 1]) (x i)
      rw [show D.trajectory ords x (k + 1) = D.sweep (ords k) (D.trajectory ords x k) from rfl,
        D.sweep_slow (hnd k) (hmem k) (D.trajectory ords x k) hslow, ih,
        Function.iterate_succ_apply']

/-- **Theorem 95.1, order independence**: the first `eps`-good sweep is `k*` for *every* choice of
sweep orders (fixed, cyclic, i.i.d. uniform, or different at each sweep). -/
theorem hitting_order_independent {ords₁ ords₂ : ℕ → List (Fin D.m)}
    (hnd₁ : ∀ s, (ords₁ s).Nodup) (hmem₁ : ∀ s, ∀ i, i ∈ ords₁ s)
    (hnd₂ : ∀ s, (ords₂ s).Nodup) (hmem₂ : ∀ s, ∀ i, i ∈ ords₂ s)
    {i : Fin D.m} (hslow : i.val + 1 ≠ D.m) {x : Fin D.m → ℝ} (hx : x i = D.R0) (k : ℕ) :
    (D.trajectory ords₁ x k i ≤ D.ε ↔ D.kstar ≤ k) ∧
      (D.trajectory ords₂ x k i ≤ D.ε ↔ D.kstar ≤ k) := by
  rw [D.trajectory_slow hnd₁ hmem₁ x hslow k, D.trajectory_slow hnd₂ hmem₂ x hslow k, hx]
  exact ⟨(D.kstar_spec k).symm, (D.kstar_spec k).symm⟩

/-! ## The `c_F` gap of Corollary 95.1 -/

/-- The potential `V_slow = sum_{j <= m-1} f_j^2/(2 lambda_min)` of the slow block; each `f_j`
contracts by `slowFactor`, so `V_slow` contracts by `slowFactor^2`. The rate below is `-log` of that
factor. -/
noncomputable def rateV : ℝ := - Real.log (D.slowFactor ^ 2)

/-- The per-sweep rate `-log(slowFactor) = log(kappa/(kappa - 1))` of a slow coordinate's gradient
magnitude. -/
noncomputable def coordRate : ℝ := - Real.log D.slowFactor

/-- `c_F = lambda_min/(2 m Lambda) = 1/(2 m kappa)` of Lemma 88.4 on `D_m` (`Lambda = 1`). -/
noncomputable def cF : ℝ := 1 / (2 * (D.m : ℝ) * D.κ)

theorem cF_eq : D.cF = (1 / D.κ) / (2 * (D.m : ℝ) * 1) := by
  unfold cF
  field_simp

theorem coordRate_eq : D.coordRate = Real.log (D.κ / (D.κ - 1)) := by
  unfold coordRate slowFactor
  rw [log_one_sub_inv_kappa D.hκ]
  ring

/-- `rate_V = 2 log(kappa/(kappa - 1)) = 2/kappa (1 + O(1/kappa))`: the potential squares the
coordinate contraction. -/
theorem rateV_eq : D.rateV = 2 * Real.log (D.κ / (D.κ - 1)) := by
  unfold rateV slowFactor
  rw [Real.log_pow, log_one_sub_inv_kappa D.hκ]
  ring

/-- **Corollary 95.1, the exact ratio**: `rate_V / c_F = 4 m (kappa log(kappa/(kappa - 1)))`, i.e.
`4 m (1 + O(1/kappa))` since `kappa log(kappa/(kappa - 1)) -> 1`. -/
theorem rateV_over_cF :
    D.rateV / D.cF = 4 * (D.m : ℝ) * (D.κ * Real.log (D.κ / (D.κ - 1))) := by
  have hm0 : (0 : ℝ) < (D.m : ℝ) := by
    exact_mod_cast (by linarith [D.hm] : 0 < D.m)
  have hκ0 : (0 : ℝ) < D.κ := by linarith [D.hκ]
  unfold rateV cF slowFactor
  rw [Real.log_pow, log_one_sub_inv_kappa D.hκ]
  field_simp
  ring

/-- `4m <= rate_V/c_F`: the potential contracts at least `4m` times faster than `c_F` on `D_m`. -/
theorem four_m_le_rateV_over_cF : 4 * (D.m : ℝ) ≤ D.rateV / D.cF := by
  rw [D.rateV_over_cF]
  have h1 := one_le_kappa_mul_log D.hκ
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := by exact_mod_cast Nat.zero_le D.m
  nlinarith

theorem rateV_over_cF_le_eight_m : D.rateV / D.cF ≤ 8 * (D.m : ℝ) := by
  rw [D.rateV_over_cF]
  have h1 := kappa_mul_log_le_two D.hκ
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := by exact_mod_cast Nat.zero_le D.m
  nlinarith

/-- The gradient magnitude's rate is `2 m (kappa log(kappa/(kappa - 1)))` times `c_F`, one factor of
`m` less than the potential's `4m`. -/
theorem coordRate_over_cF :
    D.coordRate / D.cF = 2 * (D.m : ℝ) * (D.κ * Real.log (D.κ / (D.κ - 1))) := by
  have hm0 : (0 : ℝ) < (D.m : ℝ) := by
    exact_mod_cast (by linarith [D.hm] : 0 < D.m)
  have hκ0 : (0 : ℝ) < D.κ := by linarith [D.hκ]
  unfold coordRate cF slowFactor
  rw [log_one_sub_inv_kappa D.hκ]
  field_simp

theorem two_m_le_coordRate_over_cF : 2 * (D.m : ℝ) ≤ D.coordRate / D.cF := by
  rw [D.coordRate_over_cF]
  have h1 := one_le_kappa_mul_log D.hκ
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := by exact_mod_cast Nat.zero_le D.m
  nlinarith

theorem coordRate_over_cF_le_four_m : D.coordRate / D.cF ≤ 4 * (D.m : ℝ) := by
  rw [D.coordRate_over_cF]
  have h1 := kappa_mul_log_le_two D.hκ
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := by exact_mod_cast Nat.zero_le D.m
  nlinarith

/-! ## The conservative (noisy) recursion still gives the hitting upper bound -/

/-- **The conservative recursion suffices.** If a slow coordinate's magnitude only satisfies the
*upper* recursion `u_{k+1} <= u_k(1 - 1/kappa) + B_g/kappa` (the conservative readout, which is what
a readout error `g > 0` gives in the worst case), then `k*` sweeps still suffice. -/
theorem hit_of_le_recursion {u : ℕ → ℝ} (hu0 : u 0 = D.R0)
    (hstep : ∀ k, u (k + 1) ≤ D.slowMap (u k)) : u D.kstar ≤ D.ε := by
  have key : ∀ k : ℕ, u k ≤ (D.slowMap^[k]) D.R0 := by
    intro k
    induction k with
    | zero => simp [hu0]
    | succ k ih =>
        calc u (k + 1) ≤ D.slowMap (u k) := hstep k
          _ ≤ D.slowMap ((D.slowMap^[k]) D.R0) := D.slowMap_mono ih
          _ = (D.slowMap^[k + 1]) D.R0 := by rw [Function.iterate_succ_apply']
  exact (key D.kstar).trans D.hit_at_kstar

end DiagSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
