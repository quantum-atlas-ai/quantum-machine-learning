module

public import QuantumMachineLearning.QuantumBoltzmannTraining.HessianBounds
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!

# From pointwise matrix Hessian bounds to the segment second-derivative bounds (round 80)

`HessianBounds` (round 74) takes the second-derivative bound along every segment of the convex set
`C` as a hypothesis `HessianSetup.hseg`: for `x, y ∈ C` and `t ∈ (0, 1)`,

`lam * ∑ i, (y i - x i)^2 ≤ φ'' t ≤ Λe * ∑ i, (y i - x i)^2`,

where `φ t = F (x + t • (y - x))`. The "Not covered" section of that file names the missing link:
the derivation of `hseg` from a pointwise bound on the matrix Hessian `H x = D²F x`. This file
closes that link.

## What is new

`MatrixHessianSetup m` replaces the segment bound `hseg` by two hypotheses on a matrix field
`H : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ` playing the role of the Hessian:

* `hH`: the pointwise matrix bound. For `x ∈ C` and every `u : Fin m → ℝ`,
  `lam * ∑ i, u i ^ 2 ≤ matrixQuadForm (H x) u ≤ Λe * ∑ i, u i ^ 2`, where
  `matrixQuadForm (H x) u = ∑ i, ∑ l, u i * H x i l * u l` is the matrix quadratic form `uᵀ H u`;
* `hgradH`: `H` is the derivative of the gradient field `f`, i.e. `d/ds f (x + s • v) = H x *ᵥ v`
  at `s = 0`.

The gradient identification `hgrad` is kept in exactly the coordinate form of `HessianSetup`.

The main theorem `segment_second_deriv_bound` then *proves* the round-74 `hseg`. The chain rule is
done in two one-dimensional steps, both using the first-order chain rule `HasFDerivAt`/
`HasDerivAt` of Mathlib:

1. `φ' t = ∑ i, f (x + t (y - x)) i * (y - x) i` (`profile_hasDerivAt`), from `hgrad` shifted
   along the segment;
2. differentiating `φ'` through `hgradH` gives the second-order chain rule
   `φ'' t = ∑ i, ∑ l, (y - x) i * H (x + t (y - x)) i l * (y - x) l`
   (`profileDeriv_hasDerivAt`), and the matrix bound `hH` at the point
   `x + t (y - x) ∈ C` bounds this quadratic form.

`MatrixHessianSetup.toHessianSetup` assembles a round-74 `HessianSetup` whose `hseg` is the theorem
`segment_second_deriv_bound` and whose `hsegsmooth` is also proved (not assumed) from the same chain
rule. Hence `HessianSetup.strong_convex_lb`, `HessianSetup.descent_lemma` and
`HessianSetup.coord_descent` (and their `_of_univ` forms) become available verbatim; the three
corollaries `strong_convex_lb`, `descent_lemma`, `coord_descent` and their `_of_univ` versions are
restated here for the matrix setup.

## The layer reached

Mathlib (v4.35.0) has no `hessian` and no packaged second-order chain rule in matrix/coordinate
form: `grep "def hessian"` over `Mathlib/` returns nothing, and
`Mathlib.Analysis.Calculus.FDeriv.Symmetric` only packages symmetry of the second Fréchet
derivative. Following the fallback stated for this round, the second differentiability is kept as a
structure hypothesis: `H` is the matrix of `D²F`, measured as the Jacobian of the gradient field
`f`, and `hgradH` records the identification `Df x = H x`. What is *proved* — the genuinely missing
content — is the chain rule from the matrix bound to the segment bound, and the differentiability
of the segment profile's derivative. The bound is stated on the matrix quadratic form `uᵀ H x u`
(`matrixQuadForm`), i.e. a matrix Hessian bound, not a renamed segment bound.

## Proved here

* `matrixQuadForm` — the matrix quadratic form `u ↦ ∑ i, ∑ l, u i * H i l * u l`;
* `MatrixHessianSetup` — the data (`F`, `f`, `C`, `lam`, `Λe`, `ContDiff ℝ 2 F`, the matrix
  Hessian `H`, the pointwise matrix bound `hH`, `∇F = f`, and `Df = H`);
* `MatrixHessianSetup.profile`, `profileDeriv`, `profile_mem`, `profile_hasDerivAt`,
  `deriv_profile` — the segment profile, its membership in `C`, and its first derivative;
* `MatrixHessianSetup.profileDeriv_hasDerivAt` — the second-order chain rule
  `φ'' t = uᵀ H (x + t u) u` with `u = y - x`;
* `MatrixHessianSetup.segment_second_deriv_bound` — the round-74 `hseg`, now a theorem;
* `MatrixHessianSetup.differentiableOn_deriv_profile` — the round-74 `hsegsmooth`, now a theorem;
* `MatrixHessianSetup.toHessianSetup` — the round-74 structure;
* `MatrixHessianSetup.strong_convex_lb`, `descent_lemma`, `coord_descent` and their `_of_univ`
  forms — the three round-74 conclusions for the matrix setup.

## Not covered

The construction of the matrix `H` from `ContDiff ℝ 2 F` (the second Fréchet derivative
`fderiv ℝ (fderiv ℝ F)`) and the proof of `Df x = H x` from `hF`: this would need the
`fderiv`-level second-order chain rule, which Mathlib does not package in this coordinate form.
`hF` is recorded in the structure but not used below, exactly as in `HessianBounds`.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-! ## The matrix quadratic form -/

/-- The quadratic form of a matrix: `u ↦ ∑ i, ∑ l, u i * H i l * u l`, i.e. `uᵀ H u`. -/
def matrixQuadForm {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ l, u i * H i l * u l

/-! ## The matrix Hessian setup -/

/-- Data for the descent lemma and the strong-convexity lower bound of Theorem 69.1, derived from a
pointwise bound on the matrix Hessian on a convex set `C ⊆ ℝ^m`.

Compared with `HessianSetup` (round 74), the segment second-derivative bound `hseg` is *not* a
field: it is replaced by the pointwise matrix bound `hH` on `H x` together with the identification
`hgradH` of `H x` with the derivative of the gradient field `f`. The segment bound is then the
theorem `segment_second_deriv_bound`. -/
structure MatrixHessianSetup (m : ℕ) where
  /-- The objective `F`. -/
  F : (Fin m → ℝ) → ℝ
  /-- The gradient field `f = ∇F`. -/
  f : (Fin m → ℝ) → (Fin m → ℝ)
  /-- The convex set on which the Hessian bound holds. -/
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
  /-- The matrix Hessian `H x`, the matrix of the second derivative `D²F x`. -/
  H : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- `f` is the gradient of `F` in the coordinate form used by `HessianSetup`: the directional
  derivative of `F` at `x ∈ C` in the direction `v` is `∑ i, f x i * v i`. -/
  hgrad : ∀ x ∈ C, ∀ v : Fin m → ℝ,
      HasDerivAt (fun s : ℝ => F (x + s • v)) (∑ i, f x i * v i) 0
  /-- The pointwise matrix Hessian bound: for `x ∈ C` and every direction `u`,
  `lam ‖u‖^2 ≤ uᵀ H x u ≤ Λe ‖u‖^2`. -/
  hH : ∀ x ∈ C, ∀ u : Fin m → ℝ,
      lam * (∑ i, u i ^ 2) ≤ matrixQuadForm (H x) u ∧
      matrixQuadForm (H x) u ≤ Λe * (∑ i, u i ^ 2)
  /-- `H x` is the derivative of the gradient field `f` at `x`: in the direction `v`,
  `d/ds f (x + s • v) = H x *ᵥ v` at `s = 0`. This is the identification `Df x = H x`, i.e. the
  second derivative of `F` in matrix form. -/
  hgradH : ∀ x ∈ C, ∀ v : Fin m → ℝ,
      HasDerivAt (fun s : ℝ => f (x + s • v)) ((H x).mulVec v) 0

namespace MatrixHessianSetup

variable {m : ℕ}

/-! ## The segment profile and its first derivative -/

/-- Sliding the parameter along the segment: `x + t v + (s - t) v = x + s v`. -/
private lemma seg_shift (x v : Fin m → ℝ) (t s : ℝ) :
    x + t • v + (s - t) • v = x + s • v := by
  rw [add_assoc, ← add_smul, show t + (s - t) = s by ring]

/-- The one-dimensional restriction of `F` to the line through `x` in the direction `y - x`:
`φ t = F (x + t • (y - x))`. This is the profile of `HessianBounds`. -/
def profile (h : MatrixHessianSetup m) (x y : Fin m → ℝ) : ℝ → ℝ :=
  fun t => h.F (x + t • (y - x))

/-- The derivative of the profile: `φ' t = ∑ i, f (x + t • (y - x)) i * (y - x) i`. -/
def profileDeriv (h : MatrixHessianSetup m) (x y : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i, h.f (x + t • (y - x)) i * (y i - x i)

/-- The segment point `x + t • (y - x)` lies in `C` when `x, y ∈ C` and `t ∈ [0, 1]`. -/
lemma profile_mem (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (y - x) ∈ h.C := by
  have hcombo : (1 - t) • x + t • y ∈ h.C :=
    (h.hC hx) hy (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
  have hEq : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rwa [hEq] at hcombo

/-- **The first-order chain rule along a segment**: the derivative of the profile at `t` is the
directional derivative of `F` at `x + t • (y - x)` in the direction `y - x`, i.e.
`⟨f, y - x⟩` there. -/
lemma profile_hasDerivAt (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C)
    (hy : y ∈ h.C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (h.profile x y) (h.profileDeriv x y t) t := by
  have hp : x + t • (y - x) ∈ h.C := h.profile_mem hx hy ht
  have hg : HasDerivAt (fun s : ℝ => h.F (x + t • (y - x) + s • (y - x)))
      (∑ i, h.f (x + t • (y - x)) i * (y - x) i) (t - t) := by
    simpa using h.hgrad (x + t • (y - x)) hp (y - x)
  have hcomp := hg.comp_sub_const t t
  have hfun : (fun s : ℝ => h.F (x + t • (y - x) + (s - t) • (y - x))) = h.profile x y := by
    funext s
    simp only [profile]
    rw [seg_shift x (y - x) t s]
  rw [hfun] at hcomp
  simpa [profileDeriv] using hcomp

/-- The derivative of the profile is `profileDeriv`, wherever the profile is differentiable. -/
lemma deriv_profile (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : deriv (h.profile x y) t = h.profileDeriv x y t :=
  (h.profile_hasDerivAt hx hy ht).deriv

/-! ## The second-order chain rule -/

/-- **The second-order chain rule along a segment**: the derivative of `φ'` at `t` is the matrix
quadratic form of the Hessian at the segment point in the direction `y - x`,
`φ'' t = (y - x)ᵀ H (x + t (y - x)) (y - x)`. -/
lemma profileDeriv_hasDerivAt (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C)
    (hy : y ∈ h.C) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (h.profileDeriv x y)
      (matrixQuadForm (h.H (x + t • (y - x))) (y - x)) t := by
  have hp : x + t • (y - x) ∈ h.C := h.profile_mem hx hy (Set.Ioo_subset_Icc_self ht)
  -- the derivative of the gradient field along the segment, at `0`, shifted to `t`
  have hg : HasDerivAt (fun s : ℝ => h.f (x + t • (y - x) + s • (y - x)))
      ((h.H (x + t • (y - x))).mulVec (y - x)) (t - t) := by
    simpa using h.hgradH (x + t • (y - x)) hp (y - x)
  have hcomp := hg.comp_sub_const t t
  have hfun : (fun s : ℝ => h.f (x + t • (y - x) + (s - t) • (y - x)))
      = fun s => h.f (x + s • (y - x)) := by
    funext s
    rw [seg_shift x (y - x) t s]
  rw [hfun] at hcomp
  -- the components of the gradient field, then the scalar product with `y - x`
  have hcomp_i : ∀ i, HasDerivAt (fun s : ℝ => h.f (x + s • (y - x)) i)
      (((h.H (x + t • (y - x))).mulVec (y - x)) i) t :=
    fun i => hasDerivAt_pi.mp hcomp i
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i, h.f (x + s • (y - x)) i * (y i - x i))
      (∑ i, ((h.H (x + t • (y - x))).mulVec (y - x)) i * (y i - x i)) t := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => h.f (x + s • (y - x)) i * (y i - x i))
      (A' := fun i => ((h.H (x + t • (y - x))).mulVec (y - x)) i * (y i - x i))
      (fun i _ => (hcomp_i i).mul_const (y i - x i))
  -- identify the derivative value with the matrix quadratic form
  have hval : (∑ i, ((h.H (x + t • (y - x))).mulVec (y - x)) i * (y i - x i))
      = matrixQuadForm (h.H (x + t • (y - x))) (y - x) := by
    rw [matrixQuadForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [hval] at hsum
  convert hsum using 1
  funext s
  rfl

/-- **The derivative of the profile is differentiable**, with derivative the matrix quadratic form:
`φ'' t = (y - x)ᵀ H (x + t (y - x)) (y - x)` for `t ∈ (0, 1)`. -/
theorem hasDerivAt_deriv_profile (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C)
    (hy : y ∈ h.C) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (h.profile x y))
      (matrixQuadForm (h.H (x + t • (y - x))) (y - x)) t := by
  have heq : Filter.EventuallyEq (nhds t) (deriv (h.profile x y)) (h.profileDeriv x y) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
      (fun s hs => h.deriv_profile hx hy (Set.Ioo_subset_Icc_self hs))
  exact (h.profileDeriv_hasDerivAt hx hy ht).congr_of_eventuallyEq heq

/-- **The round-74 segment second-derivative bound, now a theorem**: for `x, y ∈ C` and
`t ∈ (0, 1)`, `lam * ∑ i, (y i - x i)^2 ≤ φ'' t ≤ Λe * ∑ i, (y i - x i)^2`. -/
theorem segment_second_deriv_bound (h : MatrixHessianSetup m) {x y : Fin m → ℝ}
    (hx : x ∈ h.C) (hy : y ∈ h.C) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    h.lam * (∑ i, (y i - x i) ^ 2) ≤ deriv (deriv (h.profile x y)) t ∧
    deriv (deriv (h.profile x y)) t ≤ h.Λe * (∑ i, (y i - x i) ^ 2) := by
  have hval : deriv (deriv (h.profile x y)) t
      = matrixQuadForm (h.H (x + t • (y - x))) (y - x) :=
    (h.hasDerivAt_deriv_profile hx hy ht).deriv
  have hbound :=
    h.hH (x + t • (y - x)) (h.profile_mem hx hy (Set.Ioo_subset_Icc_self ht)) (y - x)
  rw [hval]
  exact hbound

/-- **The round-74 `hsegsmooth`, now a theorem**: `deriv φ` is differentiable on `(0, 1)`. -/
theorem differentiableOn_deriv_profile (h : MatrixHessianSetup m) {x y : Fin m → ℝ}
    (hx : x ∈ h.C) (hy : y ∈ h.C) :
    DifferentiableOn ℝ (deriv (h.profile x y)) (Set.Ioo (0 : ℝ) 1) :=
  fun _t ht => (h.hasDerivAt_deriv_profile hx hy ht).differentiableAt.differentiableWithinAt


/-! ## Assembling the round-74 structure and its conclusions -/

/-- **The round-74 `HessianSetup`, with `hseg` and `hsegsmooth` now proved** from the pointwise
matrix Hessian bound. -/
def toHessianSetup (h : MatrixHessianSetup m) : HessianSetup m where
  F := h.F
  f := h.f
  C := h.C
  hC := h.hC
  lam := h.lam
  Λe := h.Λe
  hlam := h.hlam
  hΛe := h.hΛe
  hF := h.hF
  hgrad := h.hgrad
  hseg := fun _x hx _y hy _t ht => h.segment_second_deriv_bound hx hy ht
  hsegsmooth := fun _x hx _y hy => h.differentiableOn_deriv_profile hx hy

/-- **Strong convexity (SL)** for the matrix setup: the lower bound of `lam`-strong convexity,
via `HessianSetup.strong_convex_lb` on `toHessianSetup`. -/
theorem strong_convex_lb (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C)
    (hy : y ∈ h.C) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y :=
  h.toHessianSetup.strong_convex_lb hx hy

/-- **The descent lemma (DL)** for the matrix setup, via `HessianSetup.descent_lemma` on
`toHessianSetup`. -/
theorem descent_lemma (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C)
    (hy : y ∈ h.C) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) :=
  h.toHessianSetup.descent_lemma hx hy

/-- **The coordinate descent lemma (CD)** for the matrix setup, via
`HessianSetup.coord_descent` on `toHessianSetup`. -/
theorem coord_descent (h : MatrixHessianSetup m) {x : Fin m → ℝ} (hx : x ∈ h.C) (j : Fin m)
    (Δ : ℝ) (hy : Function.update x j (x j + Δ) ∈ h.C) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 :=
  h.toHessianSetup.coord_descent hx j Δ hy

/-- `strong_convex_lb` without the membership hypotheses, when `C = univ`. -/
theorem strong_convex_lb_of_univ (h : MatrixHessianSetup m) (hC : h.C = Set.univ)
    (x y : Fin m → ℝ) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y :=
  h.toHessianSetup.strong_convex_lb_of_univ hC x y

/-- `descent_lemma` without the membership hypotheses, when `C = univ`. -/
theorem descent_lemma_of_univ (h : MatrixHessianSetup m) (hC : h.C = Set.univ)
    (x y : Fin m → ℝ) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) :=
  h.toHessianSetup.descent_lemma_of_univ hC x y

/-- `coord_descent` without the membership hypotheses, when `C = univ`. -/
theorem coord_descent_of_univ (h : MatrixHessianSetup m) (hC : h.C = Set.univ)
    (x : Fin m → ℝ) (j : Fin m) (Δ : ℝ) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 :=
  h.toHessianSetup.coord_descent_of_univ hC x j Δ

end MatrixHessianSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
