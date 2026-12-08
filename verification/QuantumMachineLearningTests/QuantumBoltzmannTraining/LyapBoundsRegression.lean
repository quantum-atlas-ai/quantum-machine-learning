import QuantumMachineLearning.QuantumBoltzmannTraining.LyapBounds

/-! Strict consumer for `LyapBounds` (the research draft): the two
potential-versus-excess bounds of Theorem 69.1, proved from the descent lemma of smoothness and the
lower bound of strong convexity.

* `LyapBoundsSetup` — the data (`F`, `f`, `xstar`, `lam = λ_min`, `Λe = Λ_eig`, `R`, `m ≥ 1`) and
  the three textbook fields `descent_lemma`, `strong_convex_lb`, `hmin`;
* `V` — the potential `F x - F xstar`, and `excess` — the `R`-excess `max_j (|f_j x| - R)_+`;
* `V_nonneg`, `sub_le_excess`, `excess_nonneg`, `excess_le` — the elementary bounds;
* `grad_sq_le` — `‖f x‖^2 ≤ 2 Λe V x`, the descent-lemma step of the `upper` direction;
* `inner_sub_half_sq_le` — the completing-the-square bound
  `⟨f, u⟩ - (lam / 2) ‖u‖^2 ≤ ‖f‖^2 / (2 lam)`;
* `grad_sq_ge` — `2 lam V x ≤ ‖f x‖^2`, the strong-convexity step of the `lower_cond` direction;
* `upper` — `E x ^ 2 ≤ 2 Λe V x` (Lemma 68.1f / (3.7), unconditional);
* `abs_le_two_excess`, `excess_max` — above the bandwidth `R ≤ E x`, `‖f x‖^2 ≤ 4 m E x ^ 2`;
* `lower_cond` — `lam V x / (2 m) ≤ E x ^ 2` under `R ≤ E x` (Lemma 68.1e / (3.8)).

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapBoundsRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example (m : ℕ) (F : (Fin m → ℝ) → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ)) (xstar : Fin m → ℝ)
    (lam Λe R : ℝ) (hm : 1 ≤ m) (hlam : 0 < lam) (hΛe : 0 < Λe) (hR : 0 < R)
    (descent_lemma :
      ∀ x y, F y ≤ F x + ∑ i, f x i * (y i - x i) + (Λe / 2) * (∑ i, (y i - x i) ^ 2))
    (strong_convex_lb :
      ∀ x y, F x + ∑ i, f x i * (y i - x i) + (lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ F y)
    (hmin : ∀ y, F xstar ≤ F y) : LyapBoundsSetup m :=
  { F, f, xstar, lam, Λe, R, hm, hlam, hΛe, hR, descent_lemma, strong_convex_lb, hmin }

example {m : ℕ} (h : LyapBoundsSetup m) : (Finset.univ : Finset (Fin m)).Nonempty :=
  h.univNonempty

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) : h.V x = h.F x - h.F h.xstar := rfl

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    h.excess x = Finset.univ.sup' h.univNonempty (fun j => max (|h.f x j| - h.R) 0) := rfl

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) : 0 ≤ h.V x := h.V_nonneg x

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) (j : Fin m) :
    |h.f x j| - h.R ≤ h.excess x := h.sub_le_excess x j

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) : 0 ≤ h.excess x := h.excess_nonneg x

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    h.excess x ^ 2 ≤ ∑ i, (h.f x i) ^ 2 := h.excess_le x

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    ∑ i, (h.f x i) ^ 2 ≤ 2 * h.Λe * h.V x := h.grad_sq_le x

example {m : ℕ} (h : LyapBoundsSetup m) (x y : Fin m → ℝ) :
    ∑ i, h.f x i * y i - (h.lam / 2) * ∑ i, (y i) ^ 2
      ≤ (∑ i, (h.f x i) ^ 2) / (2 * h.lam) := h.inner_sub_half_sq_le x y

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    2 * h.lam * h.V x ≤ ∑ i, (h.f x i) ^ 2 := h.grad_sq_ge x

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    h.excess x ^ 2 ≤ 2 * h.Λe * h.V x := h.upper x

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) (hE : h.R ≤ h.excess x) (i : Fin m) :
    |h.f x i| ≤ 2 * h.excess x := h.abs_le_two_excess x hE i

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) (hE : h.R ≤ h.excess x) :
    ∑ i, (h.f x i) ^ 2 ≤ 4 * (m : ℝ) * h.excess x ^ 2 := h.excess_max x hE

example {m : ℕ} (h : LyapBoundsSetup m) (x : Fin m → ℝ) (hE : h.R ≤ h.excess x) :
    h.lam * h.V x / (2 * (m : ℝ)) ≤ h.excess x ^ 2 := h.lower_cond x hE

end QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapBoundsRegression
