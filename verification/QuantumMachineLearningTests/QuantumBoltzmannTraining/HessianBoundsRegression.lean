import QuantumMachineLearning.QuantumBoltzmannTraining.HessianBounds

/-! Strict consumer for `HessianBounds` (the research draft): the descent
lemma and the strong-convexity lower bound of Theorem 69.1, and the coordinate-wise descent lemma of
`LyapSteps`, proved from a pointwise Hessian bound on a convex set.

* `quadratic_lower_of_second_deriv_ge` — the one-dimensional engine, lower bound
  (`φ'' ≥ c ⟹ φ 0 + φ' 0 + c / 2 ≤ φ 1`);
* `quadratic_upper_of_second_deriv_le` — the same with `φ'' ≤ c`;
* `HessianSetup` — the data (`F`, the gradient field `f`, the convex set `C`, `lam`, `Λe`,
  `ContDiff ℝ 2 F`, the coordinate form of `∇F = f`, and the segment second-derivative bound);
* `HessianSetup.profile`, `profileDeriv` — `φ t = F (x + t • (y - x))` and its derivative
  `∑ i, f (x + t • (y - x)) i * (y - x) i`;
* `HessianSetup.profile_mem` — the segment point lies in `C`;
* `HessianSetup.profile_shift` — translation of the segment parameter;
* `HessianSetup.profile_hasDerivAt` — the chain rule along the segment;
* `HessianSetup.deriv_profile` — `deriv φ t = profileDeriv t`;
* `HessianSetup.strong_convex_lb` — (SL), `HessianSetup.descent_lemma` — (DL),
  `HessianSetup.coord_descent` — (CD);
* `HessianSetup.strong_convex_lb_of_univ`, `descent_lemma_of_univ`, `coord_descent_of_univ` — the
  same three without the membership hypotheses when `C = univ`, at the literal types of the
  `LyapBoundsSetup` / `LyapStepsSetup` fields.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.HessianBoundsRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example (φ φ' φ'' : ℝ → ℝ) (c : ℝ)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (h2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c ≤ φ'' t) :
    φ 0 + φ' 0 + c / 2 ≤ φ 1 :=
  quadratic_lower_of_second_deriv_ge hφ hφ' h2

example (φ φ' φ'' : ℝ → ℝ) (c : ℝ)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (h2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ'' t ≤ c) :
    φ 1 ≤ φ 0 + φ' 0 + c / 2 :=
  quadratic_upper_of_second_deriv_le hφ hφ' h2

example (m : ℕ) (F : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (C : Set (Fin m → ℝ)) (hC : Convex ℝ C) (lam Λe : ℝ) (hlam : 0 < lam) (hΛe : 0 < Λe)
    (hF : ContDiff ℝ 2 F)
    (hgrad : ∀ x ∈ C, ∀ v : Fin m → ℝ,
      HasDerivAt (fun s : ℝ => F (x + s • v)) (∑ i, f x i * v i) 0)
    (hseg : ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      lam * (∑ i, (y i - x i) ^ 2) ≤ deriv (deriv (fun s : ℝ => F (x + s • (y - x)))) t ∧
      deriv (deriv (fun s : ℝ => F (x + s • (y - x)))) t ≤ Λe * (∑ i, (y i - x i) ^ 2))
    (hsegsmooth : ∀ x ∈ C, ∀ y ∈ C,
      DifferentiableOn ℝ (deriv (fun s : ℝ => F (x + s • (y - x)))) (Set.Ioo (0 : ℝ) 1)) :
    HessianSetup m :=
  { F, f, C, hC, lam, Λe, hlam, hΛe, hF, hgrad, hseg, hsegsmooth }

example {m : ℕ} (h : HessianSetup m) (x y : Fin m → ℝ) :
    h.profile x y = fun t => h.F (x + t • (y - x)) := rfl

example {m : ℕ} (h : HessianSetup m) (x y : Fin m → ℝ) (t : ℝ) :
    h.profileDeriv x y t = ∑ i, h.f (x + t • (y - x)) i * (y i - x i) := rfl

example {m : ℕ} (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (y - x) ∈ h.C :=
  h.profile_mem hx hy ht

example {m : ℕ} (x y : Fin m → ℝ) (t s : ℝ) :
    x + t • (y - x) + (s - t) • (y - x) = x + s • (y - x) :=
  HessianSetup.profile_shift x y t s

example {m : ℕ} (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (h.profile x y) (h.profileDeriv x y t) t :=
  h.profile_hasDerivAt hx hy ht

example {m : ℕ} (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deriv (h.profile x y) t = h.profileDeriv x y t :=
  h.deriv_profile hx hy ht

example {m : ℕ} (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y :=
  h.strong_convex_lb hx hy

example {m : ℕ} (h : HessianSetup m) {x y : Fin m → ℝ} (hx : x ∈ h.C) (hy : y ∈ h.C) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) :=
  h.descent_lemma hx hy

example {m : ℕ} (h : HessianSetup m) {x : Fin m → ℝ} (hx : x ∈ h.C) (j : Fin m) (Δ : ℝ)
    (hy : Function.update x j (x j + Δ) ∈ h.C) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 :=
  h.coord_descent hx j Δ hy

example {m : ℕ} (h : HessianSetup m) (hC : h.C = Set.univ) (x y : Fin m → ℝ) :
    h.F x + ∑ i, h.f x i * (y i - x i) + (h.lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ h.F y :=
  h.strong_convex_lb_of_univ hC x y

example {m : ℕ} (h : HessianSetup m) (hC : h.C = Set.univ) (x y : Fin m → ℝ) :
    h.F y ≤ h.F x + ∑ i, h.f x i * (y i - x i) + (h.Λe / 2) * (∑ i, (y i - x i) ^ 2) :=
  h.descent_lemma_of_univ hC x y

example {m : ℕ} (h : HessianSetup m) (hC : h.C = Set.univ) (x : Fin m → ℝ) (j : Fin m) (Δ : ℝ) :
    h.F (Function.update x j (x j + Δ)) ≤ h.F x + Δ * h.f x j + (h.Λe / 2) * Δ ^ 2 :=
  h.coord_descent_of_univ hC x j Δ

end QuantumMachineLearningTests.QuantumBoltzmannTraining.HessianBoundsRegression
