import QuantumMachineLearning.QuantumBoltzmannTraining.LowerBoundDiagonal

/-! Strict consumer for the round-98 module `LowerBoundDiagonal`
(the research draft): Theorem 95.1 (the diagonal instance `D_m`) and its
Corollary 95.1 (the `c_F` gap).

It restates, literally and independently of the source:

* the constants `diagBiasInf`, `diagBand`, `diagBg` by their defining equations, and their
  arithmetic (`diagBand_pos`, `diagBiasInf_pos`, `diagBg_pos`, `diagBg_lt_eps`,
  `diagBg_le_three_quarters`, `diagBand_lt_diagBg`);
* the `kappa`-arithmetic of the contraction (`one_sub_inv_kappa_pos`, `one_sub_inv_kappa_lt_one`,
  `log_one_sub_inv_kappa`, `log_kappa_div_pred_pos`, `log_kappa_div_pred_le_two_over_kappa`,
  `one_over_kappa_le_log`, `one_le_kappa_mul_log`, `kappa_mul_log_le_two`);
* the structure `DiagSetup` (`m`, `kappa`, `eps`, `R0`, `g` and the paper's hypotheses `m >= 2`,
  `kappa >= 2`, `eps > 0`, `g >= 0`, `g <= eps/16`, `eps < R0`, `B_g < R0`);
* the instance's derived constants `Bg`, `lam`, `slowFactor`, `L` by their defining equations and
  the lemmas `Bg_eq`, `Bg_pos`, `Bg_lt_eps`, `eps_sub_Bg_pos`, `R0_sub_Bg_pos`, `slowFactor_pos`,
  `slowFactor_lt_one`, `slowFactor_nonneg`, `L_pos`;
* the slow-coordinate recursion `slowMap` (`slowMap_eq`, `slowMap_affine`, `slowMap_mono`,
  `slowMap_gt`), its closed form `iterate_closed` / `iterate_gt`, and the clipped one-step map
  `slowUpdate` together with `slowUpdate_eq_slowMap`;
* the hitting criterion (`hit_iff`, `hit_iff_log`), the hitting sweep `kstar` and the exact formula
  (`kstar_spec`, `hit_at_kstar`, `not_hit_of_lt`);
* the `Theta(kappa)` bounds (`kstar_lower`, `kstar_le_ceil_mul`, `kstar_le_two_kappa`), the ledger
  (`preparation_lower_bound`) and the `m`-independence `kstar_congr`;
* the order-independence core (`coordStep` and its `_self` / `_of_ne` / `_comm` lemmas, the
  `foldl_coordStep_apply` formula, `foldl_coordStep_eq_of_forall_mem`), the sweep map of `D_m`
  (`headStep`, `sweep`, `sweep_slow`), the trajectory (`trajectory`, `trajectory_slow`) and the
  order-independence theorem `hitting_order_independent`;
* Corollary 95.1: `rateV`, `coordRate`, `cF` by their defining equations, `cF_eq`,
  `coordRate_eq`, `rateV_eq`, the exact ratio `rateV_over_cF` with its bracket
  (`four_m_le_rateV_over_cF`, `rateV_over_cF_le_eight_m`), and the gradient-magnitude version
  (`coordRate_over_cF`, `two_m_le_coordRate_over_cF`, `coordRate_over_cF_le_four_m`);
* the conservative (noisy) recursion `hit_of_le_recursion`.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.LowerBoundDiagonalRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

/-! ### The constants of the diagonal instance, by their defining equations -/

example (ε : ℝ) : diagBiasInf ε = 3 * ε / 16 := rfl

example (ε : ℝ) : diagBand ε = ε / 2 := rfl

example (ε g : ℝ) : diagBg ε g = diagBand ε + diagBiasInf ε + g := rfl

example {ε : ℝ} (hε : 0 < ε) : 0 < diagBand ε := diagBand_pos hε

example {ε : ℝ} (hε : 0 < ε) : 0 < diagBiasInf ε := diagBiasInf_pos hε

example {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) : 0 < diagBg ε g := diagBg_pos hε hg

example {ε g : ℝ} (hε : 0 < ε) (hg4 : g ≤ ε / 16) : diagBg ε g < ε := diagBg_lt_eps hε hg4

example {ε g : ℝ} (hg4 : g ≤ ε / 16) : diagBg ε g ≤ 3 * ε / 4 := diagBg_le_three_quarters hg4

example {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) : diagBand ε < diagBg ε g := diagBand_lt_diagBg hε hg

/-! ### The `kappa`-arithmetic of the contraction -/

example {κ : ℝ} (hκ : 2 ≤ κ) : 0 < 1 - 1 / κ := one_sub_inv_kappa_pos hκ

example {κ : ℝ} (hκ : 2 ≤ κ) : 1 - 1 / κ < 1 := one_sub_inv_kappa_lt_one hκ

example {κ : ℝ} (hκ : 2 ≤ κ) : Real.log (1 - 1 / κ) = - Real.log (κ / (κ - 1)) :=
  log_one_sub_inv_kappa hκ

example {κ : ℝ} (hκ : 2 ≤ κ) : 0 < Real.log (κ / (κ - 1)) := log_kappa_div_pred_pos hκ

example {κ : ℝ} (hκ : 2 ≤ κ) : Real.log (κ / (κ - 1)) ≤ 2 / κ :=
  log_kappa_div_pred_le_two_over_kappa hκ

example {κ : ℝ} (hκ : 2 ≤ κ) : 1 / κ ≤ Real.log (κ / (κ - 1)) := one_over_kappa_le_log hκ

example {κ : ℝ} (hκ : 2 ≤ κ) : 1 ≤ κ * Real.log (κ / (κ - 1)) := one_le_kappa_mul_log hκ

example {κ : ℝ} (hκ : 2 ≤ κ) : κ * Real.log (κ / (κ - 1)) ≤ 2 := kappa_mul_log_le_two hκ

/-! ### The structure `DiagSetup` and its hypotheses -/

example (m : ℕ) (κ ε R0 g : ℝ) (hm : 2 ≤ m) (hκ : 2 ≤ κ) (hε : 0 < ε) (hg : 0 ≤ g)
    (hg4 : g ≤ ε / 16) (hεR0 : ε < R0) (hR0 : diagBg ε g < R0) : DiagSetup :=
  { m, κ, ε, R0, g, hm, hκ, hε, hg, hg4, hεR0, hR0 }

example (D : DiagSetup) : 2 ≤ D.m := D.hm

example (D : DiagSetup) : 2 ≤ D.κ := D.hκ

example (D : DiagSetup) : 0 < D.ε := D.hε

example (D : DiagSetup) : 0 ≤ D.g := D.hg

example (D : DiagSetup) : D.g ≤ D.ε / 16 := D.hg4

example (D : DiagSetup) : D.ε < D.R0 := D.hεR0

example (D : DiagSetup) : diagBg D.ε D.g < D.R0 := D.hR0

/-! ### The derived constants of the instance -/

example (D : DiagSetup) : D.Bg = diagBg D.ε D.g := rfl

example (D : DiagSetup) : D.lam = 1 / D.κ := rfl

example (D : DiagSetup) : D.slowFactor = 1 - 1 / D.κ := rfl

example (D : DiagSetup) : D.Bg = diagBand D.ε + diagBiasInf D.ε + D.g := D.Bg_eq

example (D : DiagSetup) : 0 < D.Bg := D.Bg_pos

example (D : DiagSetup) : D.Bg < D.ε := D.Bg_lt_eps

example (D : DiagSetup) : 0 < D.ε - D.Bg := D.eps_sub_Bg_pos

example (D : DiagSetup) : 0 < D.R0 - D.Bg := D.R0_sub_Bg_pos

example (D : DiagSetup) : 0 < D.slowFactor := D.slowFactor_pos

example (D : DiagSetup) : D.slowFactor < 1 := D.slowFactor_lt_one

example (D : DiagSetup) : 0 ≤ D.slowFactor := D.slowFactor_nonneg

example (D : DiagSetup) : D.L = Real.log ((D.R0 - D.Bg) / (D.ε - D.Bg)) := rfl

example (D : DiagSetup) : 0 < D.L := D.L_pos

/-! ### The slow-coordinate recursion and the clipped one-step map -/

example (D : DiagSetup) (u : ℝ) : D.slowMap u = u - (u - D.Bg) / D.κ := rfl

example (D : DiagSetup) (u : ℝ) : D.slowMap u = D.slowFactor * u + D.Bg / D.κ := D.slowMap_eq u

example (D : DiagSetup) (u : ℝ) : D.slowMap u = D.Bg + D.slowFactor * (u - D.Bg) :=
  D.slowMap_affine u

example (D : DiagSetup) : Monotone D.slowMap := D.slowMap_mono

example (D : DiagSetup) {u : ℝ} (hu : D.Bg < u) : D.Bg < D.slowMap u := D.slowMap_gt hu

example (D : DiagSetup) (u0 : ℝ) (k : ℕ) :
    (D.slowMap^[k]) u0 = D.Bg + (u0 - D.Bg) * D.slowFactor ^ k := D.iterate_closed u0 k

example (D : DiagSetup) {u0 : ℝ} (hu0 : D.Bg < u0) (k : ℕ) :
    D.Bg < (D.slowMap^[k]) u0 := D.iterate_gt hu0 k

example (D : DiagSetup) (u : ℝ) :
    D.slowUpdate u = u - (1 / D.κ) * max (u - diagBiasInf D.ε - diagBand D.ε) 0 := rfl

example (D : DiagSetup) (hg0 : D.g = 0) {u : ℝ} (hu : D.Bg < u) :
    D.slowUpdate u = D.slowMap u := D.slowUpdate_eq_slowMap hg0 hu

/-! ### The hitting criterion and the exact hitting sweep `k*` -/

example (D : DiagSetup) (k : ℕ) :
    (D.slowMap^[k]) D.R0 ≤ D.ε ↔ (D.R0 - D.Bg) * D.slowFactor ^ k ≤ D.ε - D.Bg :=
  D.hit_iff k

example (D : DiagSetup) (k : ℕ) :
    (D.slowMap^[k]) D.R0 ≤ D.ε ↔ D.L ≤ (k : ℝ) * Real.log (D.κ / (D.κ - 1)) :=
  D.hit_iff_log k

example (D : DiagSetup) : D.kstar = Nat.ceil (D.L / Real.log (D.κ / (D.κ - 1))) := rfl

example (D : DiagSetup) (k : ℕ) : D.kstar ≤ k ↔ (D.slowMap^[k]) D.R0 ≤ D.ε := D.kstar_spec k

example (D : DiagSetup) : (D.slowMap^[D.kstar]) D.R0 ≤ D.ε := D.hit_at_kstar

example (D : DiagSetup) {k : ℕ} (hk : k < D.kstar) : D.ε < (D.slowMap^[k]) D.R0 :=
  D.not_hit_of_lt hk

/-! ### `k* = Theta(kappa)`, the ledger, and the `m`-independence -/

example (D : DiagSetup) : (D.κ / 2) * D.L ≤ (D.kstar : ℝ) := D.kstar_lower

example (D : DiagSetup) : D.kstar ≤ Nat.ceil (D.κ * D.L) := D.kstar_le_ceil_mul

example (D : DiagSetup) (hκL : 1 ≤ D.κ * D.L) : (D.kstar : ℝ) ≤ 2 * D.κ * D.L :=
  D.kstar_le_two_kappa hκL

example (D : DiagSetup) (ns : ℝ) (hns : 0 < ns) :
    (ns * (D.m : ℝ) * D.κ / 2) * D.L ≤ (D.m : ℝ) * (D.kstar : ℝ) * ns :=
  D.preparation_lower_bound ns hns

example (D₁ D₂ : DiagSetup) (hκ : D₁.κ = D₂.κ) (hε : D₁.ε = D₂.ε) (hR0 : D₁.R0 = D₂.R0)
    (hg : D₁.g = D₂.g) : D₁.kstar = D₂.kstar := DiagSetup.kstar_congr D₁ D₂ hκ hε hR0 hg

/-! ### Order independence on a decoupled instance -/

example {ι : Type*} [DecidableEq ι] (psi : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) :
    coordStep psi i x = Function.update x i (psi i (x i)) := rfl

example {ι : Type*} [DecidableEq ι] (psi : ι → ℝ → ℝ) (i : ι) (x : ι → ℝ) :
    coordStep psi i x i = psi i (x i) := coordStep_self psi i x

example {ι : Type*} [DecidableEq ι] (psi : ι → ℝ → ℝ) {i j : ι} (h : j ≠ i) (x : ι → ℝ) :
    coordStep psi i x j = x j := coordStep_of_ne psi h x

example {ι : Type*} [DecidableEq ι] (psi : ι → ℝ → ℝ) {i j : ι} (h : i ≠ j) (x : ι → ℝ) :
    coordStep psi i (coordStep psi j x) = coordStep psi j (coordStep psi i x) :=
  coordStep_comm psi h x

example {ι : Type*} [DecidableEq ι] (psi : ι → ℝ → ℝ) (l : List ι) (hnd : l.Nodup) (x : ι → ℝ)
    (i : ι) :
    (l.foldl (fun x c => coordStep psi c x) x) i = if i ∈ l then psi i (x i) else x i :=
  foldl_coordStep_apply psi l hnd x i

example {ι : Type*} [DecidableEq ι] (psi : ι → ℝ → ℝ) {l₁ l₂ : List ι} (hnd₁ : l₁.Nodup)
    (hnd₂ : l₂.Nodup) (hm₁ : ∀ i, i ∈ l₁) (hm₂ : ∀ i, i ∈ l₂) (x : ι → ℝ) :
    l₁.foldl (fun x c => coordStep psi c x) x = l₂.foldl (fun x c => coordStep psi c x) x :=
  foldl_coordStep_eq_of_forall_mem psi hnd₁ hnd₂ hm₁ hm₂ x

/-! ### The sweep of `D_m` and the order independence of `k*` -/

example (D : DiagSetup) (i : Fin D.m) (u : ℝ) :
    D.headStep i u = if i.val + 1 = D.m then D.Bg else D.slowMap u := rfl

example (D : DiagSetup) (l : List (Fin D.m)) (x : Fin D.m → ℝ) :
    D.sweep l x = l.foldl (fun x c => coordStep D.headStep c x) x := rfl

example (D : DiagSetup) {l : List (Fin D.m)} (hnd : l.Nodup) (hmem : ∀ i, i ∈ l)
    (x : Fin D.m → ℝ) {i : Fin D.m} (hslow : i.val + 1 ≠ D.m) :
    D.sweep l x i = D.slowMap (x i) := D.sweep_slow hnd hmem x hslow

example (D : DiagSetup) (ords : ℕ → List (Fin D.m)) (x : Fin D.m → ℝ) (k : ℕ) :
    D.trajectory ords x k = Nat.rec x (fun s xs => D.sweep (ords s) xs) k := rfl

example (D : DiagSetup) {ords : ℕ → List (Fin D.m)} (hnd : ∀ s, (ords s).Nodup)
    (hmem : ∀ s, ∀ i, i ∈ ords s) (x : Fin D.m → ℝ) {i : Fin D.m} (hslow : i.val + 1 ≠ D.m)
    (k : ℕ) : D.trajectory ords x k i = (D.slowMap^[k]) (x i) :=
  D.trajectory_slow hnd hmem x hslow k

example (D : DiagSetup) {ords₁ ords₂ : ℕ → List (Fin D.m)}
    (hnd₁ : ∀ s, (ords₁ s).Nodup) (hmem₁ : ∀ s, ∀ i, i ∈ ords₁ s)
    (hnd₂ : ∀ s, (ords₂ s).Nodup) (hmem₂ : ∀ s, ∀ i, i ∈ ords₂ s)
    {i : Fin D.m} (hslow : i.val + 1 ≠ D.m) {x : Fin D.m → ℝ} (hx : x i = D.R0) (k : ℕ) :
    (D.trajectory ords₁ x k i ≤ D.ε ↔ D.kstar ≤ k) ∧
      (D.trajectory ords₂ x k i ≤ D.ε ↔ D.kstar ≤ k) :=
  D.hitting_order_independent hnd₁ hmem₁ hnd₂ hmem₂ hslow hx k

/-! ### Corollary 95.1: the `c_F` gap -/

example (D : DiagSetup) : D.rateV = - Real.log (D.slowFactor ^ 2) := rfl

example (D : DiagSetup) : D.coordRate = - Real.log D.slowFactor := rfl

example (D : DiagSetup) : D.cF = 1 / (2 * (D.m : ℝ) * D.κ) := rfl

example (D : DiagSetup) : D.cF = (1 / D.κ) / (2 * (D.m : ℝ) * 1) := D.cF_eq

example (D : DiagSetup) : D.coordRate = Real.log (D.κ / (D.κ - 1)) := D.coordRate_eq

example (D : DiagSetup) : D.rateV = 2 * Real.log (D.κ / (D.κ - 1)) := D.rateV_eq

example (D : DiagSetup) :
    D.rateV / D.cF = 4 * (D.m : ℝ) * (D.κ * Real.log (D.κ / (D.κ - 1))) := D.rateV_over_cF

example (D : DiagSetup) : 4 * (D.m : ℝ) ≤ D.rateV / D.cF := D.four_m_le_rateV_over_cF

example (D : DiagSetup) : D.rateV / D.cF ≤ 8 * (D.m : ℝ) := D.rateV_over_cF_le_eight_m

example (D : DiagSetup) :
    D.coordRate / D.cF = 2 * (D.m : ℝ) * (D.κ * Real.log (D.κ / (D.κ - 1))) :=
  D.coordRate_over_cF

example (D : DiagSetup) : 2 * (D.m : ℝ) ≤ D.coordRate / D.cF := D.two_m_le_coordRate_over_cF

example (D : DiagSetup) : D.coordRate / D.cF ≤ 4 * (D.m : ℝ) := D.coordRate_over_cF_le_four_m

/-! ### The conservative (noisy) recursion -/

example (D : DiagSetup) {u : ℕ → ℝ} (hu0 : u 0 = D.R0)
    (hstep : ∀ k, u (k + 1) ≤ D.slowMap (u k)) : u D.kstar ≤ D.ε :=
  D.hit_of_le_recursion hu0 hstep

end QuantumMachineLearningTests.QuantumBoltzmannTraining.LowerBoundDiagonalRegression
