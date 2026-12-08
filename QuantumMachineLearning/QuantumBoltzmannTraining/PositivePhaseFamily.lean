module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# Scalar and finite-dimensional core of Proposition 21 and Theorem 20 (round 6)

Research draft `closed-loop-calibration`,
Section 6.7.

Proposition 21's family lives on one visible and one hidden qubit, indexed here by
`Fin 2 × Fin 2` (visible, hidden). Vectors are real.

Proved here:

* `ptrH_outer_psi0_psi1_*` — the partial trace over the hidden qubit of `|ψ₀⟩⟨ψ₁|`, entrywise:
  `diag(-√(1-w)√w, √w√(1-w))`, off-diagonal `0`.
* `sigmaV_unnorm_*` — the unnormalised visible marginal
  `Tr_h(|ψ₀⟩⟨ψ₀| + p(|ψ₁⟩⟨ψ₁| + |01⟩⟨01| + |10⟩⟨10|)) = diag(1 - w + p(1+w), w + p(2-w))`.
* `duhamel_integral` — `∫₀¹ exp(-Λ(1-u)) du = (1 - exp(-Λ))/Λ`, the Duhamel weight of the
  `ψ₀ ↔ ψ₁` coherence.
* `famNorm_lower` — for `α = 2` (`p = w²`, `Λ = -2 log w`) and `0 < w ≤ 1/8`, the closed form
  `famNorm w = 2(1-p)√w√(1-w)/(Λ(w + p(2-w)))` of `‖∂_j log σ_v‖` satisfies
  `√κ/(2 log(2κ)) ≤ famNorm w`, where `κ = (1+3w²)/(w + w²(2-w))` is `1/λ_min(σ_v)`
  (`famKappa_bounds`, `sigmaV_small_le_large`).
* `sqrt_mul_abs_log_sub_le` — the scalar Schur-kernel bound of Theorem 20(a):
  `√(ab)·|log a - log b| ≤ |a - b|` for `a, b > 0` (logarithmic mean ≥ geometric mean); the
  positive-definiteness of the kernel is **not** formalised.

Not formalised: the matrix-level Duhamel formula, `L_j = ∂_jσ_v σ_v^{-1}` for the commuting
`2×2` case, the first-order formula (Proposition 19), and the rest of Theorem 20.
-/

@[expose] public section

open Real

namespace QuantumMachineLearning.QuantumBoltzmannTraining.PositivePhaseFamily

/-- Partial trace over the hidden qubit of a real `4 × 4` matrix indexed by `Fin 2 × Fin 2`. -/
def ptrH (M : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ) (a b : Fin 2) : ℝ :=
  ∑ h : Fin 2, M (a, h) (b, h)

/-- Outer product `|x⟩⟨y|`. -/
def outer (x y : Fin 2 × Fin 2 → ℝ) : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ :=
  fun i j ↦ x i * y j

/-- `ψ₀ = √(1-w)|00⟩ + √w|11⟩`. -/
noncomputable def psi0 (w : ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => √(1 - w)
  | (1, 1) => √w
  | _ => 0

/-- `ψ₁ = -√w|00⟩ + √(1-w)|11⟩`. -/
noncomputable def psi1 (w : ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => -√w
  | (1, 1) => √(1 - w)
  | _ => 0

/-- Basis vector `|a h⟩`. -/
def ket (a h : Fin 2) : Fin 2 × Fin 2 → ℝ := fun i ↦ if i = (a, h) then 1 else 0

lemma ptrH_outer_psi0_psi1_00 (w : ℝ) :
    ptrH (outer (psi0 w) (psi1 w)) 0 0 = -(√(1 - w) * √w) := by
  simp [ptrH, outer, psi0, psi1, Fin.sum_univ_two]

lemma ptrH_outer_psi0_psi1_11 (w : ℝ) :
    ptrH (outer (psi0 w) (psi1 w)) 1 1 = √w * √(1 - w) := by
  simp [ptrH, outer, psi0, psi1, Fin.sum_univ_two]

lemma ptrH_outer_psi0_psi1_01 (w : ℝ) : ptrH (outer (psi0 w) (psi1 w)) 0 1 = 0 := by
  simp [ptrH, outer, psi0, psi1, Fin.sum_univ_two]

lemma ptrH_outer_psi0_psi1_10 (w : ℝ) : ptrH (outer (psi0 w) (psi1 w)) 1 0 = 0 := by
  simp [ptrH, outer, psi0, psi1, Fin.sum_univ_two]

/-- Unnormalised Gibbs state of the family: `|ψ₀⟩⟨ψ₀| + p(|ψ₁⟩⟨ψ₁| + |01⟩⟨01| + |10⟩⟨10|)`. -/
noncomputable def sigmaUnnorm (w p : ℝ) : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ :=
  fun i j ↦ outer (psi0 w) (psi0 w) i j
    + p * (outer (psi1 w) (psi1 w) i j + outer (ket 0 1) (ket 0 1) i j
      + outer (ket 1 0) (ket 1 0) i j)

lemma sigmaV_unnorm_00 {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (p : ℝ) :
    ptrH (sigmaUnnorm w p) 0 0 = 1 - w + p * (1 + w) := by
  have h1 : √(1 - w) * √(1 - w) = 1 - w := Real.mul_self_sqrt (by linarith)
  have h2 : √w * √w = w := Real.mul_self_sqrt hw0
  simp [ptrH, sigmaUnnorm, outer, psi0, psi1, ket, Fin.sum_univ_two]
  rw [h1, h2]; ring

lemma sigmaV_unnorm_11 {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (p : ℝ) :
    ptrH (sigmaUnnorm w p) 1 1 = w + p * (2 - w) := by
  have h1 : √(1 - w) * √(1 - w) = 1 - w := Real.mul_self_sqrt (by linarith)
  have h2 : √w * √w = w := Real.mul_self_sqrt hw0
  simp [ptrH, sigmaUnnorm, outer, psi0, psi1, ket, Fin.sum_univ_two]
  rw [h1, h2]; ring

lemma sigmaV_unnorm_01 (w p : ℝ) : ptrH (sigmaUnnorm w p) 0 1 = 0 := by
  simp [ptrH, sigmaUnnorm, outer, psi0, psi1, ket, Fin.sum_univ_two]

lemma sigmaV_unnorm_10 (w p : ℝ) : ptrH (sigmaUnnorm w p) 1 0 = 0 := by
  simp [ptrH, sigmaUnnorm, outer, psi0, psi1, ket, Fin.sum_univ_two]

/-- The Duhamel weight `∫₀¹ e^{-Λ(1-u)} du = (1 - e^{-Λ})/Λ`. -/
theorem duhamel_integral {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ∫ u in (0 : ℝ)..1, exp (-Λ * (1 - u)) = (1 - exp (-Λ)) / Λ := by
  have hfun : (fun u : ℝ ↦ exp (-Λ * (1 - u))) = fun u ↦ exp (Λ * u + -Λ) := by
    funext u; congr 1; ring
  rw [hfun, intervalIntegral.integral_comp_mul_add (fun x ↦ exp x) hΛ, integral_exp]
  simp only [mul_zero, zero_add, mul_one, add_neg_cancel, exp_zero, smul_eq_mul]
  field_simp

/-- Closed form of `‖∂_j log σ_v‖` for the family with `α = 2` (`p = w²`, `Λ = -2 log w`). -/
noncomputable def famNorm (w : ℝ) : ℝ :=
  2 * (1 - w ^ 2) * (√w * √(1 - w)) / ((-2 * log w) * (w + w ^ 2 * (2 - w)))

/-- `κ = 1/λ_min(σ_v) = Z / (w + p(2-w))` with `Z = 1 + 3p`, `p = w²`. -/
noncomputable def famKappa (w : ℝ) : ℝ := (1 + 3 * w ^ 2) / (w + w ^ 2 * (2 - w))

/-- The small visible eigenvalue is the `|1⟩` entry (`p = w²`, `w ≤ 1/2`). -/
lemma sigmaV_small_le_large {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    w + w ^ 2 * (2 - w) ≤ 1 - w + w ^ 2 * (1 + w) := by
  have h1 : 0 ≤ 1 - 2 * w := by linarith
  have h2 : 0 ≤ 1 - w ^ 2 := by nlinarith
  nlinarith [mul_nonneg h1 h2]

lemma famKappa_bounds {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    1 / (2 * w) ≤ famKappa w ∧ famKappa w ≤ 1 / w := by
  have hd : 0 < w + w ^ 2 * (2 - w) := by nlinarith
  unfold famKappa
  constructor
  · rw [div_le_div_iff₀ (by positivity) hd]; nlinarith [sq_nonneg w]
  · rw [div_le_div_iff₀ hd hw0]; nlinarith [sq_nonneg w, mul_pos hw0 (mul_pos hw0 hw0)]

/-- **Proposition 21 lower bound (α = 2), scalar form.** For `0 < w ≤ 1/8`,
`1/(2 √w (-log w)) ≤ famNorm w`. -/
theorem famNorm_ge {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 8) :
    1 / (2 * √w * (-log w)) ≤ famNorm w := by
  have hlog : 0 < -log w := by
    have : log w < 0 := Real.log_neg hw0 (by linarith)
    linarith
  have hsw : 0 < √w := Real.sqrt_pos.2 hw0
  have hs1 : 1 - w ≤ √(1 - w) := by
    have h0 : 0 ≤ 1 - w := by linarith
    have h1 : 1 - w ≤ 1 := by linarith
    calc 1 - w = √((1 - w) * (1 - w)) := (Real.sqrt_mul_self h0).symm
      _ ≤ √(1 - w) := Real.sqrt_le_sqrt (by nlinarith)
  have hww : √w * √w = w := Real.mul_self_sqrt hw0.le
  have hd : 0 < w + w ^ 2 * (2 - w) := by nlinarith
  unfold famNorm
  have hden : 0 < (-2 * log w) * (w + w ^ 2 * (2 - w)) := mul_pos (by linarith) hd
  have hden2 : 0 < 2 * √w * (-log w) := mul_pos (mul_pos two_pos hsw) hlog
  rw [div_le_div_iff₀ hden2 hden]
  -- reduce to `(1+2w-w²) ≤ 2(1-w²)√(1-w)` after cancelling `√w · (-log w) · w`
  have key : w * (1 + 2 * w - w ^ 2) ≤ 2 * (1 - w ^ 2) * √(1 - w) * w := by
    have : 1 + 2 * w - w ^ 2 ≤ 2 * (1 - w ^ 2) * (1 - w) := by nlinarith
    have h3 : 2 * (1 - w ^ 2) * (1 - w) ≤ 2 * (1 - w ^ 2) * √(1 - w) := by
      have : 0 ≤ 2 * (1 - w ^ 2) := by nlinarith
      exact mul_le_mul_of_nonneg_left hs1 this
    nlinarith
  have e1 : 1 * ((-2 * log w) * (w + w ^ 2 * (2 - w)))
      = 2 * (-log w) * (w * (1 + 2 * w - w ^ 2)) := by ring
  have e2 : 2 * (1 - w ^ 2) * (√w * √(1 - w)) * (2 * √w * (-log w))
      = 2 * (-log w) * (2 * (1 - w ^ 2) * √(1 - w) * (√w * √w)) := by ring
  rw [e1, e2, hww]
  exact mul_le_mul_of_nonneg_left key (by linarith)

/-- **Proposition 21 lower bound in terms of `κ`.** For `0 < w ≤ 1/8`,
`√κ / (2 log (2κ)) ≤ famNorm w` with `κ = famKappa w`. -/
theorem famNorm_lower {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 8) :
    √(famKappa w) / (2 * log (2 * famKappa w)) ≤ famNorm w := by
  obtain ⟨hk1, hk2⟩ := famKappa_bounds hw0 (by linarith)
  have hsw : 0 < √w := Real.sqrt_pos.2 hw0
  have hlog : 0 < -log w := by
    have : log w < 0 := Real.log_neg hw0 (by linarith)
    linarith
  -- `√κ ≤ 1/√w`
  have hsk : √(famKappa w) ≤ 1 / √w := by
    calc √(famKappa w) ≤ √(1 / w) := Real.sqrt_le_sqrt hk2
      _ = 1 / √w := by rw [one_div, Real.sqrt_inv, one_div]
  -- `-log w ≤ log (2κ)`
  have hl : -log w ≤ log (2 * famKappa w) := by
    have h2k : 1 / w ≤ 2 * famKappa w := by
      have : 1 / w = 2 * (1 / (2 * w)) := by field_simp
      linarith
    rw [← Real.log_inv, inv_eq_one_div]
    exact Real.log_le_log (by positivity) h2k
  have hpos : 0 < log (2 * famKappa w) := lt_of_lt_of_le hlog hl
  calc √(famKappa w) / (2 * log (2 * famKappa w))
      ≤ (1 / √w) / (2 * (-log w)) := by
        exact div_le_div₀ (by positivity) hsk (by linarith) (by linarith)
    _ = 1 / (2 * √w * (-log w)) := by field_simp
    _ ≤ famNorm w := famNorm_ge hw0 hw

/-- **Theorem 20(a), scalar kernel bound**: logarithmic mean ≥ geometric mean,
`√(ab)·|log a - log b| ≤ |a - b|` for `a, b > 0`. -/
theorem sqrt_mul_abs_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a * b) * |log a - log b| ≤ |a - b| := by
  set x := log a; set y := log b
  have hax : a = exp x := (exp_log ha).symm
  have hby : b = exp y := (exp_log hb).symm
  have hsq : √(a * b) = exp ((x + y) / 2) := by
    rw [hax, hby, ← exp_add, Real.sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,
      ← exp_add]
    congr 1; ring
  have hdiff : a - b = exp ((x + y) / 2) * (2 * sinh ((x - y) / 2)) := by
    rw [hax, hby, Real.sinh_eq]
    have e1 : exp x = exp ((x + y) / 2) * exp ((x - y) / 2) := by rw [← exp_add]; congr 1; ring
    have e2 : exp y = exp ((x + y) / 2) * exp (-((x - y) / 2)) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  rw [hsq, hdiff, abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_two, Real.abs_sinh]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h := (Real.self_le_sinh_iff (x := |(x - y) / 2|)).2 (abs_nonneg _)
  have : |x - y| = 2 * |(x - y) / 2| := by
    rw [abs_div, abs_two]; ring
  rw [this]; linarith

end QuantumMachineLearning.QuantumBoltzmannTraining.PositivePhaseFamily
