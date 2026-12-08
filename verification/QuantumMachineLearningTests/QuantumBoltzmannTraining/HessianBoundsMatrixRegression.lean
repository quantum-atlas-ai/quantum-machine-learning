import QuantumMachineLearning.QuantumBoltzmannTraining.HessianBoundsMatrix

/-! Strict consumer for `HessianBoundsMatrix` (the research draft, round 80):
the pointwise matrix Hessian bound implies the segment second-derivative bound that `HessianBounds`
(round 74) used to assume, and hence the descent lemma, the strong-convexity lower bound and the
coordinate descent lemma.

* `matrixQuadForm` — the matrix quadratic form `u ↦ ∑ i, ∑ l, u i * H i l * u l`;
* `MatrixHessianSetup` — the data (`F`, `f`, `C`, `lam`, `Λe`, `ContDiff ℝ 2 F`, the matrix Hessian
  `H`, the pointwise matrix bound, `∇F = f`, and `Df = H`);
* `MatrixHessianSetup.profile`, `profileDeriv` — the segment profile and its derivative;
* `MatrixHessianSetup.profile_mem` — the segment point lies in `C`;
* `MatrixHessianSetup.profile_hasDerivAt` — the first-order chain rule along the segment;
* `MatrixHessianSetup.deriv_profile` — `deriv φ t = profileDeriv t`;
* `MatrixHessianSetup.profileDeriv_hasDerivAt` — the second-order chain rule
  `φ'' t = (y - x)ᵀ H (x + t (y - x)) (y - x)`;
* `MatrixHessianSetup.hasDerivAt_deriv_profile` — `deriv φ` has that derivative at `t`;
* `MatrixHessianSetup.segment_second_deriv_bound` — the round-74 `hseg`, now a theorem;
* `MatrixHessianSetup.differentiableOn_deriv_profile` — the round-74 `hsegsmooth`, now a theorem;
* `MatrixHessianSetup.toHessianSetup` — the round-74 `HessianSetup`, with both fields proved;
* `MatrixHessianSetup.strong_convex_lb`, `descent_lemma`, `coord_descent` — the three round-74
  conclusions, obtained through `HessianSetup`, and their `_of_univ` forms.

Each `example` restates the literal type independently of the source.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.HessianBoundsMatrixRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    matrixQuadForm H u = ∑ i, ∑ l, u i * H i l * u l := rfl

example (m : ℕ) (F : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (C : Set (Fin m → ℝ)) (hC : Convex ℝ C) (lam Λe : ℝ) (hlam : 0 < lam) (hΛe : 0 < Λe)
    (hF : ContDiff ℝ 2 F) (H : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hgrad : ∀ x ∈ C, ∀ v : Fin m → ℝ,
      HasDerivAt (fun s : ℝ => F (x + s • v)) (∑ i, f x i * v i) 0)
    (hH : ∀ x ∈ C, ∀ u : Fin m → ℝ,
      lam * (∑ i, u i ^ 2) ≤ matrixQuadForm (H x) u ∧
      matrixQuadForm (H x) u ≤ Λe * (∑ i, u i ^ 2))
    (hgradH : ∀ x ∈ C, ∀ v : Fin m → ℝ,
      HasDerivAt (fun s : ℝ => f (x + s • v)) ((H x).mulVec v) 0) :
    MatrixHessianSetup m :=
  { F, f, C, hC, lam, Λe, hlam, hΛe, hF, H, hgrad, hH, hgradH }

example {m : ℕ} (h : MatrixHessianSetup m) (x y : Fin m → ℝ) :
    h.profile x y = fun t => h.F (x + t • (y - x)) := rfl

example {m : ℕ} (h : MatrixHessianSetup m) (x y : Fin m → ℝ) (t : ℝ) :
    h.profileDeriv x y t = ∑ i, h.f (x + t • (y - x)) i * (y i - x i) := rfl

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (y - x) ∈ h.C :=
  h.profile_mem hx hy ht

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (h.profile x y) (h.profileDeriv x y t) t :=
  h.profile_hasDerivAt hx hy ht

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : deriv (h.profile x y) t = h.profileDeriv x y t :=
  h.deriv_profile hx hy ht

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (h.profileDeriv x y) (matrixQuadForm (h.H (x + t • (y - x))) (y - x)) t :=
  h.profileDeriv_hasDerivAt hx hy ht

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (h.profile x y)) (matrixQuadForm (h.H (x + t • (y - x))) (y - x)) t :=
  h.hasDerivAt_deriv_profile hx hy ht

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    h.lam * (∑ i, (y i - x i) ^ 2) ≤ deriv (deriv (h.profile x y)) t ∧
    deriv (deriv (h.profile x y)) t ≤ h.Λe * (∑ i, (y i - x i) ^ 2) :=
  h.segment_second_deriv_bound hx hy ht

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C) :
    DifferentiableOn ℝ (deriv (h.profile x y)) (Set.Ioo (0 : ℝ) 1) :=
  h.differentiableOn_deriv_profile hx hy

example {m : ℕ} (h : MatrixHessianSetup m) : HessianSetup m := h.toHessianSetup

-- The two round-74 fields of the assembled structure are theorems, not hypotheses.
example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    h.toHessianSetup.lam * (∑ i, (y i - x i) ^ 2) ≤
        deriv (deriv (fun s : ℝ => h.toHessianSetup.F (x + s • (y - x)))) t ∧
      deriv (deriv (fun s : ℝ => h.toHessianSetup.F (x + s • (y - x)))) t ≤
        h.toHessianSetup.Λe * (∑ i, (y i - x i) ^ 2) :=
  h.toHessianSetup.hseg x hx y hy t ht

-- The three round-74 conclusions, through `HessianSetup`.
example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y :=
  h.strong_convex_lb hx hy

example {m : ℕ} (h : MatrixHessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) :=
  h.descent_lemma hx hy

example {m : ℕ} (h : MatrixHessianSetup m) {x : Fin m → ℝ} (hx : x ∈ h.C) (j : Fin m) (Δ : ℝ)
    (hy : Function.update x j (x j + Δ) ∈ h.C) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 :=
  h.coord_descent hx j Δ hy

-- The membership-free forms, directly through `HessianSetup`'s `_of_univ` theorems.
example {m : ℕ} (h : MatrixHessianSetup m) (hC : h.C = Set.univ) (x y : Fin m → ℝ) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y :=
  h.strong_convex_lb_of_univ hC x y

example {m : ℕ} (h : MatrixHessianSetup m) (hC : h.C = Set.univ) (x y : Fin m → ℝ) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) :=
  h.descent_lemma_of_univ hC x y

example {m : ℕ} (h : MatrixHessianSetup m) (hC : h.C = Set.univ) (x : Fin m → ℝ) (j : Fin m)
    (Δ : ℝ) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 :=
  h.coord_descent_of_univ hC x j Δ

example {m : ℕ} (h : MatrixHessianSetup m) (hC : h.C = Set.univ) (x y : Fin m → ℝ) :
    h.toHessianSetup.F x + ∑ i, h.toHessianSetup.f x i * (y i - x i)
        + (h.toHessianSetup.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.toHessianSetup.F y :=
  h.toHessianSetup.strong_convex_lb_of_univ hC x y

end QuantumMachineLearningTests.QuantumBoltzmannTraining.HessianBoundsMatrixRegression
