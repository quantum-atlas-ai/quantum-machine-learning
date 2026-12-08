module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# The descent lemma and the strong-convexity lower bound from Hessian bounds (round 74)

`LyapBoundsSetup` in `LyapBounds` carries two textbook facts of convex analysis as assumptions:

* the descent lemma of `Λe`-smoothness,
  `F y ≤ F x + ⟨∇F x, y - x⟩ + (Λe / 2) ‖y - x‖^2`;
* the lower bound of `lam`-strong convexity,
  `F x + ⟨∇F x, y - x⟩ + (lam / 2) ‖y - x‖^2 ≤ F y`.

`LyapStepsSetup.coord_descent` in `LyapSteps` is the coordinate special case of the descent lemma
(`y = update x j (x j + Δ)`, i.e. the direction `Δ • e_j`). This file proves all three from a
pointwise bound on the Hessian of `F` on a convex set `C`.

## What is assumed

`HessianSetup m` records the objective `F : (Fin m → ℝ) → ℝ`, a map `f` playing the role of its
gradient, a convex set `C`, the constants `lam` and `Λe`, smoothness `ContDiff ℝ 2 F`, and the two
coordinate forms of the textbook hypotheses, restricted to the segment `[x, y] ⊆ C`:

* `∇F = f`: for `x ∈ C` and every direction `v`, the one-sided derivative
  `d/dt F (x + t v)` at `t = 0` is `∑ i, f x i * v i`;
* `lam ‖u‖^2 ≤ uᵀ ∇²F u ≤ Λe ‖u‖^2`: along the segment `t ↦ x + t • (y - x)`, the
  one-dimensional restriction `φ t = F (x + t • (y - x))` has a differentiable derivative with
  `lam * ‖y - x‖^2 ≤ φ'' t ≤ Λe * ‖y - x‖^2` for `t ∈ (0, 1)`.

The second item is the *segment form* of the Hessian bound: `φ'' t` is the second derivative of `F`
along the direction `y - x`, which under the chain rule is `⟨y - x, ∇²F (x + t (y - x)) (y - x)⟩`.
Taking the Hessian bound as this one-dimensional statement keeps the file free of the second-order
chain rule (`fderiv` of `fderiv`), which Mathlib does not package in the coordinate form used by the
paper. Everything else — the chain rule for `φ'`, the quadratic bounds along the segment (obtained
from convexity, not from an integral remainder), and the reduction of the coordinate move to a
segment — is proved here.

## The route

The core is one-dimensional. If `φ` is differentiable on `[0, 1]`, `φ'` is differentiable on
`(0, 1)` and `φ'' ≥ c` there, then

`φ 0 + φ' 0 + c / 2 ≤ φ 1`   (`quadratic_lower_of_second_deriv_ge`),

because `t ↦ φ t - (c / 2) t ^ 2` is convex (`convexOn_of_hasDerivWithinAt2_nonneg`) and a convex
function lies above its tangent line (`ConvexOn.le_slope_of_hasDerivAt`). The same lemma applied to
`t ↦ (c / 2) * t ^ 2 - φ t` gives the mirror statement `φ'' ≤ c ⟹ φ 1 ≤ φ 0 + φ' 0 + c / 2`
(`quadratic_upper_of_second_deriv_le`). Applying these two lemmas to the profile of the segment
`[x, y]`, with `c = lam * ‖y - x‖^2` and `c = Λe * ‖y - x‖^2`, gives `strong_convex_lb` and
`descent_lemma`; `coord_descent` is `descent_lemma` at `y = update x j (x j + Δ)`, where the two
sums collapse to `Δ * f x j` and `Δ ^ 2`.

## Proved here

* `quadratic_lower_of_second_deriv_ge`, `quadratic_upper_of_second_deriv_le` — the one-dimensional
  engine;
* `HessianSetup.profile`, `profileDeriv`, `profile_mem`, `profile_shift`, `profile_hasDerivAt`,
  `deriv_profile` — the segment, its membership in `C`, and the chain rule
  `φ' t = ∑ i, f (x + t (y - x)) i * (y - x) i`;
* `HessianSetup.strong_convex_lb` — (SL), `HessianSetup.descent_lemma` — (DL),
  `HessianSetup.coord_descent` — (CD);
* `HessianSetup.strong_convex_lb_of_univ`, `descent_lemma_of_univ`, `coord_descent_of_univ` — the
  same three statements without the membership hypotheses when `C = univ`, at the literal types of
  the `LyapBoundsSetup` / `LyapStepsSetup` fields.

## Not covered

The derivation of the segment second-derivative bound from a matrix-valued Hessian
`H x = hessian F x` (this is the second-order chain rule), and the identification of `f` with
`∇F` from a `HasFDerivAt` hypothesis (the coordinate form `hgrad` is assumed instead). Both are
statements about the data that the paper reads off directly from `ContDiff ℝ 2 F`; `hF` is recorded
in the structure but not used below.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-! ## The one-dimensional engine -/

/-- `d/dt (c / 2 * t ^ 2) = c * t`. -/
private theorem hasDerivAt_const_mul_sq (c t : ℝ) :
    HasDerivAt (fun s : ℝ => c / 2 * s ^ 2) (c * t) t := by
  have h := (hasDerivAt_pow 2 t).const_mul (c / 2)
  convert h using 1
  rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
  ring

/-- `d/dt (c * t) = c`. -/
private theorem hasDerivAt_const_mul_id (c t : ℝ) : HasDerivAt (fun s : ℝ => c * s) c t := by
  have h := (hasDerivAt_id t).const_mul c
  simpa using h

/-- **The one-dimensional engine, lower bound.** If `φ` is differentiable on `[0, 1]`, its
derivative `φ'` is differentiable on `(0, 1)` with `φ'' ≥ c` there, then the tangent parabola at `0`
lies below `φ 1`: `φ 0 + φ' 0 + c / 2 ≤ φ 1`. -/
theorem quadratic_lower_of_second_deriv_ge {φ φ' φ'' : ℝ → ℝ} {c : ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (h2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c ≤ φ'' t) :
    φ 0 + φ' 0 + c / 2 ≤ φ 1 := by
  set ψ : ℝ → ℝ := fun s => φ s - c / 2 * s ^ 2 with hψdef
  set ψ' : ℝ → ℝ := fun s => φ' s - c * s with hψ'def
  set ψ'' : ℝ → ℝ := fun s => φ'' s - c with hψ''def
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    exact (hφ t ht).sub (hasDerivAt_const_mul_sq c t)
  have hψ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    exact (hφ' t ht).sub (hasDerivAt_const_mul_id c t)
  have hcont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht =>
      ((hφ t ht).continuousAt).continuousWithinAt
    have h2c : ContinuousOn (fun s : ℝ => c / 2 * s ^ 2) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (continuous_id.pow 2).continuousOn
    exact h1.sub h2c
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ ψ'' t := by
    intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    have h := h2 t ht'
    show 0 ≤ φ'' t - c
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hcont
      (fun t ht => (hψ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
        exact (hψ' t ht').hasDerivWithinAt)
      hnonneg
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hslope := hconv.le_slope_of_hasDerivAt hmem0 hmem1 (by norm_num) (hψ 0 hmem0)
  rw [slope_def_field] at hslope
  simp only [hψdef] at hslope
  norm_num at hslope
  linarith

/-- **The one-dimensional engine, upper bound.** If `φ` is differentiable on `[0, 1]`, its
derivative `φ'` is differentiable on `(0, 1)` with `φ'' ≤ c` there, then the tangent parabola at `0`
lies above `φ 1`: `φ 1 ≤ φ 0 + φ' 0 + c / 2`. Obtained from the lower bound applied to
`t ↦ c / 2 * t ^ 2 - φ t`. -/
theorem quadratic_upper_of_second_deriv_le {φ φ' φ'' : ℝ → ℝ} {c : ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (h2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ'' t ≤ c) :
    φ 1 ≤ φ 0 + φ' 0 + c / 2 := by
  have hχ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => c / 2 * s ^ 2 - φ s)
      ((fun s : ℝ => c * s - φ' s) t) t := by
    intro t ht
    exact (hasDerivAt_const_mul_sq c t).sub (hφ t ht)
  have hχ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => c * s - φ' s)
      ((fun s : ℝ => c - φ'' s) t) t := by
    intro t ht
    exact (hasDerivAt_const_mul_id c t).sub (hφ' t ht)
  have hχ2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (fun s : ℝ => c - φ'' s) t := by
    intro t ht
    have h := h2 t ht
    show 0 ≤ c - φ'' t
    linarith
  have hkey := quadratic_lower_of_second_deriv_ge hχ hχ' hχ2
  norm_num at hkey
  linarith

/-! ## The multivariate setup -/

/-- Data for the descent lemma and the strong-convexity lower bound of Theorem 69.1, derived from a
pointwise Hessian bound on a convex set `C ⊆ ℝ^m`.

The fields `hgrad` and `hseg` are the two textbook hypotheses in the coordinate form used by the
paper: `f` is the gradient of `F` (`hgrad`), and the second derivative of `F` along any segment of
`C` lies between `lam` and `Λe` times the squared length of the segment (`hseg`, `hsegsmooth`). -/
structure HessianSetup (m : ℕ) where
  /-- The objective `F`. -/
  F : (Fin m → ℝ) → ℝ
  /-- The gradient field `f = ∇F`. -/
  f : (Fin m → ℝ) → (Fin m → ℝ)
  /-- The convex set on which the Hessian bound is assumed. -/
  C : Set (Fin m → ℝ)
  /-- `C` is convex, so that segments of `C` stay in `C`. -/
  hC : Convex ℝ C
  /-- `λ_min`, the strong-convexity constant. -/
  lam : ℝ
  /-- `Λ_eig`, the smoothness constant. -/
  Λe : ℝ
  hlam : 0 < lam
  hΛe : 0 < Λe
  /-- `F` is twice continuously differentiable. -/
  hF : ContDiff ℝ 2 F
  /-- `f` is the gradient of `F`: the directional derivative of `F` at `x ∈ C` in the direction `v`
  is `∑ i, f x i * v i`. This is the coordinate form of `HasFDerivAt F (innerSL ℝ (f x)) x`. -/
  hgrad : ∀ x ∈ C, ∀ v : Fin m → ℝ,
      HasDerivAt (fun s : ℝ => F (x + s • v)) (∑ i, f x i * v i) 0
  /-- The Hessian bound along segments: for `x, y ∈ C` the one-dimensional restriction
  `t ↦ F (x + t • (y - x))` has second derivative between `lam ‖y - x‖^2` and `Λe ‖y - x‖^2`. -/
  hseg : ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      lam * (∑ i, (y i - x i) ^ 2) ≤ deriv (deriv (fun s : ℝ => F (x + s • (y - x)))) t ∧
      deriv (deriv (fun s : ℝ => F (x + s • (y - x)))) t ≤ Λe * (∑ i, (y i - x i) ^ 2)
  /-- The second derivative above exists: the derivative of the profile is differentiable on
  `(0, 1)`. -/
  hsegsmooth : ∀ x ∈ C, ∀ y ∈ C,
    DifferentiableOn ℝ (deriv (fun s : ℝ => F (x + s • (y - x)))) (Set.Ioo (0 : ℝ) 1)

namespace HessianSetup

variable {m : ℕ}

/-- The one-dimensional restriction of `F` to the line through `x` in the direction `y - x`:
`φ t = F (x + t • (y - x))`. -/
def profile (h : HessianSetup m) (x y : Fin m → ℝ) : ℝ → ℝ := fun t => h.F (x + t • (y - x))

/-- The derivative of the profile: `φ' t = ∑ i, f (x + t • (y - x)) i * (y - x) i`. -/
def profileDeriv (h : HessianSetup m) (x y : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, h.f (x + t • (y - x)) i * (y i - x i)

/-- The segment point `x + t • (y - x)` lies in `C` when `x, y ∈ C` and `t ∈ [0, 1]`. -/
lemma profile_mem (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (y - x) ∈ h.C := by
  have hcombo : (1 - t) • x + t • y ∈ h.C :=
    (h.hC hx) hy (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
  have hEq : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rwa [hEq] at hcombo

/-- The profile written through the point `x + t • (y - x)` is the profile itself. -/
lemma profile_shift {m : ℕ} (x y : Fin m → ℝ) (t s : ℝ) :
    x + t • (y - x) + (s - t) • (y - x) = x + s • (y - x) := by
  rw [add_assoc, ← add_smul, show t + (s - t) = s by ring]

/-- **The chain rule along a segment**: the derivative of the profile at `t` is the directional
derivative of `F` at `x + t • (y - x)` in the direction `y - x`, i.e. `⟨f, y - x⟩` there. -/
lemma profile_hasDerivAt (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (h.profile x y) (h.profileDeriv x y t) t := by
  have hp : x + t • (y - x) ∈ h.C := h.profile_mem hx hy ht
  have hg : HasDerivAt (fun s : ℝ => h.F (x + t • (y - x) + s • (y - x)))
      (∑ i, h.f (x + t • (y - x)) i * (y - x) i) (t - t) := by
    simpa using h.hgrad (x + t • (y - x)) hp (y - x)
  have hcomp := hg.comp_sub_const t t
  have hfun : (fun s : ℝ => h.F (x + t • (y - x) + (s - t) • (y - x))) = h.profile x y := by
    funext s
    simp only [profile]
    rw [profile_shift x y t s]
  rw [hfun] at hcomp
  simpa [profileDeriv] using hcomp

/-- The derivative of the profile is `profileDeriv`, wherever the profile is differentiable. -/
lemma deriv_profile (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : deriv (h.profile x y) t = h.profileDeriv x y t :=
  (h.profile_hasDerivAt hx hy ht).deriv

/-- **Strong convexity (SL)**: the lower bound of `lam`-strong convexity, from the segment lower
bound `lam ‖y - x‖^2 ≤ φ''`. -/
theorem strong_convex_lb (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y := by
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h.profile x y) (deriv (h.profile x y) t) t := by
    intro t ht
    rw [h.deriv_profile hx hy ht]
    exact h.profile_hasDerivAt hx hy ht
  have hφ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv (h.profile x y)) (deriv (deriv (h.profile x y)) t) t := by
    intro t ht
    exact (h.hsegsmooth x hx y hy).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have h2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      h.lam * (∑ i, (y i - x i) ^ 2) ≤ deriv (deriv (h.profile x y)) t := by
    intro t ht
    exact (h.hseg x hx y hy t ht).1
  have hkey := quadratic_lower_of_second_deriv_ge (φ := h.profile x y)
    (φ' := deriv (h.profile x y)) (φ'' := deriv (deriv (h.profile x y)))
    (c := h.lam * (∑ i, (y i - x i) ^ 2)) hφ hφ' h2
  have h0 : h.profile x y 0 = h.F x := by simp [profile]
  have h1 : h.profile x y 1 = h.F y := by
    simp only [profile]
    rw [one_smul, show x + (y - x) = y by abel]
  have hd0 : deriv (h.profile x y) 0 = ∑ i, h.f x i * (y i - x i) := by
    rw [h.deriv_profile hx hy (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl 0, zero_le_one⟩)]
    simp [profileDeriv]
  rw [h0, h1, hd0] at hkey
  have heq : h.lam * (∑ i, (y i - x i) ^ 2) / 2 = (h.lam / 2) * (∑ i, (y i - x i) ^ 2) := by
    ring
  rw [heq] at hkey
  exact hkey

/-- **The descent lemma (DL)**: the upper bound of `Λe`-smoothness, from the segment upper bound
`φ'' ≤ Λe ‖y - x‖^2`. -/
theorem descent_lemma (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) := by
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h.profile x y) (deriv (h.profile x y) t) t := by
    intro t ht
    rw [h.deriv_profile hx hy ht]
    exact h.profile_hasDerivAt hx hy ht
  have hφ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv (h.profile x y)) (deriv (deriv (h.profile x y)) t) t := by
    intro t ht
    exact (h.hsegsmooth x hx y hy).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have h2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (h.profile x y)) t ≤ h.Λe * (∑ i, (y i - x i) ^ 2) := by
    intro t ht
    exact (h.hseg x hx y hy t ht).2
  have hkey := quadratic_upper_of_second_deriv_le (φ := h.profile x y)
    (φ' := deriv (h.profile x y)) (φ'' := deriv (deriv (h.profile x y)))
    (c := h.Λe * (∑ i, (y i - x i) ^ 2)) hφ hφ' h2
  have h0 : h.profile x y 0 = h.F x := by simp [profile]
  have h1 : h.profile x y 1 = h.F y := by
    simp only [profile]
    rw [one_smul, show x + (y - x) = y by abel]
  have hd0 : deriv (h.profile x y) 0 = ∑ i, h.f x i * (y i - x i) := by
    rw [h.deriv_profile hx hy (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl 0, zero_le_one⟩)]
    simp [profileDeriv]
  rw [h0, h1, hd0] at hkey
  have heq : h.Λe * (∑ i, (y i - x i) ^ 2) / 2 = (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) := by
    ring
  rw [heq] at hkey
  exact hkey

/-- The coordinate move `y = update x j (x j + Δ)` differs from `x` only in coordinate `j`, by
`Δ`. -/
private lemma update_sub (x : Fin m → ℝ) (j : Fin m) (Δ : ℝ) (i : Fin m) :
    Function.update x j (x j + Δ) i - x i = if i = j then Δ else 0 := by
  rw [Function.update_apply]
  split_ifs with h
  · rw [h]
    ring
  · ring

/-- **The coordinate descent lemma (CD)**: moving `Δ` along coordinate `j` costs at most
`Δ * f x j + (Λe / 2) Δ ^ 2`. This is the descent lemma at `y = update x j (x j + Δ)`, direction
`Δ • e_j`. -/
theorem coord_descent (h : HessianSetup m) {x : Fin m → ℝ} (hx : x ∈ h.C) (j : Fin m) (Δ : ℝ)
    (hy : Function.update x j (x j + Δ) ∈ h.C) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 := by
  have hdl := h.descent_lemma hx hy
  have hsum1 : ∑ i, h.f x i * (Function.update x j (x j + Δ) i - x i) = Δ * h.f x j := by
    have hcongr : ∑ i, h.f x i * (Function.update x j (x j + Δ) i - x i)
        = ∑ i, h.f x i * (if i = j then Δ else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [update_sub x j Δ i]
    rw [hcongr, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hsum2 : ∑ i, (Function.update x j (x j + Δ) i - x i) ^ 2 = Δ ^ 2 := by
    have hcongr : ∑ i, (Function.update x j (x j + Δ) i - x i) ^ 2
        = ∑ i, (if i = j then Δ else 0) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [update_sub x j Δ i]
    rw [hcongr, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hsum1, hsum2] at hdl
  exact hdl

/-! ## The membership-free forms on `C = univ` -/

/-- `strong_convex_lb` without the membership hypotheses, when `C = univ`: at the literal type of
`LyapBoundsSetup.strong_convex_lb`. -/
theorem strong_convex_lb_of_univ (h : HessianSetup m) (hC : h.C = Set.univ) (x y : Fin m → ℝ) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y :=
  h.strong_convex_lb (by rw [hC]; trivial) (by rw [hC]; trivial)

/-- `descent_lemma` without the membership hypotheses, when `C = univ`: at the literal type of
`LyapBoundsSetup.descent_lemma`. -/
theorem descent_lemma_of_univ (h : HessianSetup m) (hC : h.C = Set.univ) (x y : Fin m → ℝ) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) :=
  h.descent_lemma (by rw [hC]; trivial) (by rw [hC]; trivial)

/-- `coord_descent` without the membership hypotheses, when `C = univ`: at the literal type of
`LyapStepsSetup.coord_descent`. -/
theorem coord_descent_of_univ (h : HessianSetup m) (hC : h.C = Set.univ) (x : Fin m → ℝ)
    (j : Fin m) (Δ : ℝ) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 :=
  h.coord_descent (x := x) (by rw [hC]; trivial) j Δ (by rw [hC]; trivial)

end HessianSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
