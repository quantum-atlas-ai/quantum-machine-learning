module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# The potential-versus-excess bounds of Theorem 69.1, from strong convexity and smoothness

`LyapSetup69` in `PotentialLyapunov` records the two inequalities of Lemma 68.1 as fields:
`upper : E k ^ 2 ≤ 2 Λe V k` and the conditional `lower_cond : R ≤ E k → lam V k / (2 m) ≤ E k ^ 2`.
This module *proves* both, for the objective-level excess they are stated for, so that the two
fields become lemmas about the data rather than assumptions.

The setting is a function `F` on `Fin m → ℝ` (written `ℝ^m` below), a map `f` playing the role of
its gradient, a point `xstar`, the constants `lam = λ_min > 0` and `Λe = Λ_eig > 0`, a bandwidth
`R > 0`, and

`V x = F x - F xstar`,   `E x = max_j (|f_j x| - R)_+`.

The two textbook facts of convex analysis that link `F` and `f` are carried as fields:

* the descent lemma of `Λe`-smoothness, `F y ≤ F x + ⟨f x, y - x⟩ + (Λe / 2) ‖y - x‖^2`;
* the lower bound of `lam`-strong convexity,
  `F x + ⟨f x, y - x⟩ + (lam / 2) ‖y - x‖^2 ≤ F y`;

together with minimality of `xstar`. (Mathlib's `ConvexOn` API is at the level of normed spaces and
does not give these quadratic bounds with the explicit coordinate constants used by the paper, so
they stay hypotheses; the statements are the standard ones.)

## The two directions

`upper` (Lemma 68.1f / (3.7), unconditional): `E x ^ 2 ≤ 2 Λe V x`.

* `grad_sq_le`: the descent lemma at `y = x - f x / Λe` gives
  `F xstar ≤ F y ≤ F x - ‖f x‖^2 / (2 Λe)`, i.e. `‖f x‖^2 ≤ 2 Λe V x`. The two sums that appear are
  `∑ f_i (y_i - x_i) = -‖f x‖^2 / Λe` and `∑ (y_i - x_i)^2 = ‖f x‖^2 / Λe ^ 2`.
* `excess_le`: `E x ^ 2 ≤ ‖f x‖^2`. The maximum defining `E x` is attained at some index
  (`Finset.exists_mem_eq_sup'`), where `max (|f_j| - R) 0 ≤ |f_j|`; a single term of the sum is at
  most the sum (`Finset.single_le_sum`).
* `upper` is the two composed.

`lower_cond` (Lemma 68.1e / (3.8), under `R ≤ E x`): `lam V x / (2 m) ≤ E x ^ 2`.

* `grad_sq_ge`: strong convexity at `y = xstar` gives
  `V x ≤ ⟨f x, x - xstar⟩ - (lam / 2) ‖x - xstar‖^2`. Completing the square
  (`inner_sub_half_sq_le`: `∑ (f_i - lam u_i)^2 ≥ 0` expanded) bounds the right-hand side by
  `‖f x‖^2 / (2 lam)`, so `2 lam V x ≤ ‖f x‖^2`.
* `abs_le_two_excess`: `|f_i x| - R ≤ E x` and `R ≤ E x` give `|f_i x| ≤ 2 E x`.
* `excess_max`: each `f_i x ^ 2 ≤ 4 E x ^ 2`, and there are `m` coordinates, so
  `‖f x‖^2 ≤ 4 m E x ^ 2`.
* `lower_cond` is `2 lam V x ≤ 4 m E x ^ 2` divided by `2 m`.

## Proved here

* `V_nonneg`, `excess_nonneg` — the potential and the excess are nonnegative;
* `sub_le_excess` — each `|f_j x| - R ≤ E x`;
* `excess_le` — `E x ^ 2 ≤ ‖f x‖^2`;
* `grad_sq_le` — `‖f x‖^2 ≤ 2 Λe V x` (the descent-lemma step);
* `inner_sub_half_sq_le` — `⟨f, u⟩ - (lam / 2) ‖u‖^2 ≤ ‖f‖^2 / (2 lam)` (completing the square);
* `grad_sq_ge` — `2 lam V x ≤ ‖f x‖^2` (the strong-convexity step);
* `upper` — `E x ^ 2 ≤ 2 Λe V x`;
* `abs_le_two_excess` — `R ≤ E x → |f_i x| ≤ 2 E x`;
* `excess_max` — `R ≤ E x → ‖f x‖^2 ≤ 4 m E x ^ 2`;
* `lower_cond` — `R ≤ E x → lam V x / (2 m) ≤ E x ^ 2`.

## Not covered

The derivation of the descent lemma and of the strong-convexity lower bound from bounds on `∇² F`
(they are the two textbook fields of the structure), the identification of `f` with the gradient of
`F`, and the sweep analysis that produces `f` and the bandwidth `R` for the clipped Gauss-Seidel
iteration. Nothing here is stochastic: `F`, `f` and `xstar` are deterministic.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- Data for the two potential-versus-excess bounds of Theorem 69.1: an objective `F` on
`Fin m → ℝ`, a map `f` playing the role of its gradient, a minimiser `xstar`, the constants
`lam = λ_min`, `Λe = Λ_eig` and the bandwidth `R`, plus the two textbook hypotheses of convex
analysis — the descent lemma of `Λe`-smoothness and the lower bound of `lam`-strong convexity —
and minimality of `xstar`.

The minimum eigenvalue is called `lam` and not `λ`: `λ` is Lean's lambda token and cannot occur in
an identifier. For the same reason the minimiser is `xstar` and not `x*` (`*` is the multiplication
operator, not an identifier character). -/
structure LyapBoundsSetup (m : ℕ) where
  /-- The objective `F`. -/
  F : (Fin m → ℝ) → ℝ
  /-- The gradient `f = ∇F`. -/
  f : (Fin m → ℝ) → (Fin m → ℝ)
  /-- A global minimiser `x*` of `F`. -/
  xstar : Fin m → ℝ
  /-- `λ_min`, the strong-convexity constant. -/
  lam : ℝ
  /-- `Λ_eig`, the smoothness constant: the gradient is `Λe`-Lipschitz. -/
  Λe : ℝ
  /-- The bandwidth `R > 0` of the excess. -/
  R : ℝ
  /-- The coordinate count is at least one, so that the maximum in `excess` is attained. -/
  hm : 1 ≤ m
  hlam : 0 < lam
  hΛe : 0 < Λe
  hR : 0 < R
  /-- The descent lemma of `Λe`-smoothness (textbook convex analysis, kept as a hypothesis). -/
  descent_lemma : ∀ x y, F y ≤ F x + ∑ i, f x i * (y i - x i) + (Λe / 2) * (∑ i, (y i - x i) ^ 2)
  /-- The lower bound of `lam`-strong convexity (textbook convex analysis, kept as a hypothesis). -/
  strong_convex_lb :
    ∀ x y, F x + ∑ i, f x i * (y i - x i) + (lam / 2) * (∑ i, (y i - x i) ^ 2) ≤ F y
  /-- `xstar` is a global minimiser of `F`. -/
  hmin : ∀ y, F xstar ≤ F y

namespace LyapBoundsSetup

variable {m : ℕ}

/-- The canonical proof that `univ : Finset (Fin m)` is nonempty, from `hm : 1 ≤ m`. -/
theorem univNonempty (h : LyapBoundsSetup m) : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm⟩, Finset.mem_univ _⟩

/-- The potential `V x = F x - F x*`, the objective's gap to its minimum. -/
def V (h : LyapBoundsSetup m) (x : Fin m → ℝ) : ℝ := h.F x - h.F h.xstar

/-- The `R`-excess `E x = max_j (|f_j x| - R)_+` of the gradient: the largest amount by which a
coordinate of `f x` exceeds the bandwidth `R`, floored at zero. -/
noncomputable def excess (h : LyapBoundsSetup m) (x : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' h.univNonempty fun j => max (|h.f x j| - h.R) 0

/-- The potential is nonnegative: `xstar` is a global minimiser of `F`. -/
lemma V_nonneg (h : LyapBoundsSetup m) (x : Fin m → ℝ) : 0 ≤ h.V x := by
  have hmin := h.hmin x
  show 0 ≤ h.F x - h.F h.xstar
  linarith

/-- Each coordinate of the gradient exceeds the bandwidth by at most the excess:
`|f_j x| - R ≤ E x`. -/
lemma sub_le_excess (h : LyapBoundsSetup m) (x : Fin m → ℝ) (j : Fin m) :
    |h.f x j| - h.R ≤ h.excess x := by
  have hle : max (|h.f x j| - h.R) 0 ≤ h.excess x :=
    Finset.le_sup' (fun j => max (|h.f x j| - h.R) 0) (Finset.mem_univ j)
  exact (le_max_left _ _).trans hle

/-- The excess is nonnegative. -/
lemma excess_nonneg (h : LyapBoundsSetup m) (x : Fin m → ℝ) : 0 ≤ h.excess x := by
  have hle : max (|h.f x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm⟩| - h.R) 0 ≤ h.excess x :=
    Finset.le_sup' (fun j => max (|h.f x j| - h.R) 0) (Finset.mem_univ _)
  exact (le_max_right _ _).trans hle

/-- The excess is dominated by the Euclidean norm of the gradient: `E x ^ 2 ≤ ∑ (f_i x) ^ 2`.

The maximum defining `E x` is attained at some index `j0` (`Finset.exists_mem_eq_sup'`), and there
`max (|f_j0| - R) 0 ≤ |f_j0| ≤ √(∑ f_i ^ 2)`; a single term of a sum of squares is at most the sum
(`Finset.single_le_sum`). -/
lemma excess_le (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    h.excess x ^ 2 ≤ ∑ i, (h.f x i) ^ 2 := by
  obtain ⟨j0, -, hj0⟩ :=
    Finset.exists_mem_eq_sup' h.univNonempty (fun j => max (|h.f x j| - h.R) 0)
  have hex : h.excess x = max (|h.f x j0| - h.R) 0 := hj0
  rw [hex]
  have hbound : max (|h.f x j0| - h.R) 0 ≤ |h.f x j0| := by
    apply max_le
    · linarith [h.hR]
    · exact abs_nonneg _
  have hnn : 0 ≤ max (|h.f x j0| - h.R) 0 := le_max_right _ _
  have hsq : (max (|h.f x j0| - h.R) 0) ^ 2 ≤ (|h.f x j0|) ^ 2 :=
    pow_le_pow_left₀ hnn hbound 2
  rw [sq_abs] at hsq
  exact hsq.trans (Finset.single_le_sum (fun i _ => sq_nonneg (h.f x i)) (Finset.mem_univ j0))

/-- **The descent-lemma step of the smoothness direction**: `∑ (f_i x) ^ 2 ≤ 2 Λe V x`.

The descent lemma at `y = x - f x / Λe` reads
`F y ≤ F x - ‖f x‖^2 / (2 Λe)` (the linear term is `-‖f x‖^2 / Λe` and the quadratic term
`‖f x‖^2 / (2 Λe)`), and `F xstar ≤ F y` by minimality. -/
lemma grad_sq_le (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    ∑ i, (h.f x i) ^ 2 ≤ 2 * h.Λe * h.V x := by
  set y : Fin m → ℝ := fun i => x i - h.f x i / h.Λe with hy
  have hyx : ∀ i, y i - x i = -(h.f x i / h.Λe) := by
    intro i
    simp only [hy]
    ring
  have hsum1 : ∑ i, h.f x i * (y i - x i) = -(∑ i, (h.f x i) ^ 2) / h.Λe := by
    have hterm : ∀ i, h.f x i * (y i - x i) = -((h.f x i) ^ 2) / h.Λe := by
      intro i
      rw [hyx i]
      ring
    calc ∑ i, h.f x i * (y i - x i) = ∑ i, -((h.f x i) ^ 2) / h.Λe :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i, -((h.f x i) ^ 2)) / h.Λe := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = -(∑ i, (h.f x i) ^ 2) / h.Λe := by rw [Finset.sum_neg_distrib]
  have hsum2 : ∑ i, (y i - x i) ^ 2 = (∑ i, (h.f x i) ^ 2) / h.Λe ^ 2 := by
    have hterm : ∀ i, (y i - x i) ^ 2 = (h.f x i) ^ 2 / h.Λe ^ 2 := by
      intro i
      rw [hyx i, neg_sq, div_pow]
    calc ∑ i, (y i - x i) ^ 2 = ∑ i, (h.f x i) ^ 2 / h.Λe ^ 2 :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i, (h.f x i) ^ 2) / h.Λe ^ 2 := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
  have hmain : h.F y ≤ h.F x - (∑ i, (h.f x i) ^ 2) / (2 * h.Λe) := by
    have hd := h.descent_lemma x y
    rw [hsum1, hsum2] at hd
    have hid : h.F x + -(∑ i, (h.f x i) ^ 2) / h.Λe
          + (h.Λe / 2) * ((∑ i, (h.f x i) ^ 2) / h.Λe ^ 2)
        = h.F x - (∑ i, (h.f x i) ^ 2) / (2 * h.Λe) := by
      have hΛ : h.Λe ≠ 0 := ne_of_gt h.hΛe
      field_simp
      ring
    linarith [hd, hid]
  have hle : h.F h.xstar ≤ h.F x - (∑ i, (h.f x i) ^ 2) / (2 * h.Λe) :=
    (h.hmin y).trans hmain
  have hpos : 0 < 2 * h.Λe := by linarith [h.hΛe]
  have hlt : (∑ i, (h.f x i) ^ 2) / (2 * h.Λe) ≤ h.F x - h.F h.xstar := by linarith
  have hfin := (div_le_iff₀ hpos).mp hlt
  show ∑ i, (h.f x i) ^ 2 ≤ 2 * h.Λe * (h.F x - h.F h.xstar)
  linarith [hfin]

/-- **Completing the square**: `⟨f, u⟩ - (lam / 2) ‖u‖^2 ≤ ‖f‖^2 / (2 lam)` for `lam > 0`.

The proof is `∑ (f_i - lam u_i) ^ 2 ≥ 0`, which expands to
`‖f‖^2 - 2 lam ⟨f, u⟩ + lam ^ 2 ‖u‖^2 ≥ 0`. -/
lemma inner_sub_half_sq_le (h : LyapBoundsSetup m) (x y : Fin m → ℝ) :
    ∑ i, h.f x i * y i - (h.lam / 2) * ∑ i, (y i) ^ 2
      ≤ (∑ i, (h.f x i) ^ 2) / (2 * h.lam) := by
  have hsq : 0 ≤ ∑ i, (h.f x i - h.lam * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∑ i, (h.f x i - h.lam * y i) ^ 2
      = (∑ i, (h.f x i) ^ 2) - 2 * h.lam * (∑ i, h.f x i * y i)
        + h.lam ^ 2 * (∑ i, (y i) ^ 2) := by
    have hC : ∑ i, (h.f x i - h.lam * y i) ^ 2
        = (∑ i, (h.f x i) ^ 2) - ∑ i, (2 * h.lam) * (h.f x i * y i)
          + ∑ i, h.lam ^ 2 * (y i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hA : ∑ i, (2 * h.lam) * (h.f x i * y i) = 2 * h.lam * ∑ i, h.f x i * y i := by
      rw [Finset.mul_sum]
    have hB : ∑ i, h.lam ^ 2 * (y i) ^ 2 = h.lam ^ 2 * ∑ i, (y i) ^ 2 := by
      rw [Finset.mul_sum]
    rw [hC, hA, hB]
  have hnonneg : 0 ≤ (∑ i, (h.f x i) ^ 2) - 2 * h.lam * (∑ i, h.f x i * y i)
      + h.lam ^ 2 * (∑ i, (y i) ^ 2) := by
    rw [← hexp]
    exact hsq
  have hpos : 0 < 2 * h.lam := by linarith [h.hlam]
  rw [le_div_iff₀ hpos]
  nlinarith [hnonneg]

/-- **The strong-convexity step of the lower bound**: `2 lam V x ≤ ∑ (f_i x) ^ 2`.

Strong convexity at `y = xstar` gives `V x ≤ ⟨f x, x - xstar⟩ - (lam / 2) ‖x - xstar‖^2`, and
`inner_sub_half_sq_le` bounds the right-hand side by `‖f x‖^2 / (2 lam)`. -/
lemma grad_sq_ge (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    2 * h.lam * h.V x ≤ ∑ i, (h.f x i) ^ 2 := by
  set u : Fin m → ℝ := fun i => x i - h.xstar i with hu
  have hsc := h.strong_convex_lb x h.xstar
  have hsu : ∑ i, h.f x i * (h.xstar i - x i) = -(∑ i, h.f x i * u i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [hu]
      ring
  have hsq : ∑ i, (h.xstar i - x i) ^ 2 = ∑ i, (u i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      simp only [hu]
      ring
  rw [hsu, hsq] at hsc
  have hVle : h.F x - h.F h.xstar ≤ ∑ i, h.f x i * u i - (h.lam / 2) * ∑ i, (u i) ^ 2 := by
    linarith [hsc]
  have hkey := h.inner_sub_half_sq_le x u
  have hVS : h.F x - h.F h.xstar ≤ (∑ i, (h.f x i) ^ 2) / (2 * h.lam) := hVle.trans hkey
  have hpos : 0 < 2 * h.lam := by linarith [h.hlam]
  have hfin := (le_div_iff₀ hpos).mp hVS
  show 2 * h.lam * (h.F x - h.F h.xstar) ≤ ∑ i, (h.f x i) ^ 2
  linarith [hfin]

/-- Above the bandwidth, the gradient is controlled by the excess: `R ≤ E x` gives
`|f_i x| ≤ 2 E x`. -/
lemma abs_le_two_excess (h : LyapBoundsSetup m) (x : Fin m → ℝ) (hE : h.R ≤ h.excess x)
    (i : Fin m) : |h.f x i| ≤ 2 * h.excess x := by
  have h1 := h.sub_le_excess x i
  linarith

/-- **The lower-bound step that needs `E x ≥ R`**: `‖f x‖^2 ≤ 4 m E x ^ 2`.

Each `|f_i x| ≤ 2 E x` by `abs_le_two_excess`, so each `f_i x ^ 2 ≤ 4 E x ^ 2`, and the sum over
the `m` coordinates is `m · 4 E x ^ 2`. -/
lemma excess_max (h : LyapBoundsSetup m) (x : Fin m → ℝ) (hE : h.R ≤ h.excess x) :
    ∑ i, (h.f x i) ^ 2 ≤ 4 * (m : ℝ) * h.excess x ^ 2 := by
  have h2E : 0 ≤ 2 * h.excess x := by
    have h1 := h.excess_nonneg x
    have h2 := h.hR
    linarith
  calc ∑ i, (h.f x i) ^ 2 ≤ ∑ _i : Fin m, (2 * h.excess x) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := h.abs_le_two_excess x hE i
        calc (h.f x i) ^ 2 = |h.f x i| ^ 2 := by rw [sq_abs]
          _ ≤ (2 * h.excess x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (m : ℝ) * (2 * h.excess x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp
    _ = 4 * (m : ℝ) * h.excess x ^ 2 := by ring

/-- **Lemma 68.1f / (3.7)**: the small-potential-to-small-excess direction,
`E x ^ 2 ≤ 2 Λe V x`, proved from smoothness (`grad_sq_le`). -/
lemma upper (h : LyapBoundsSetup m) (x : Fin m → ℝ) :
    h.excess x ^ 2 ≤ 2 * h.Λe * h.V x :=
  (h.excess_le x).trans (h.grad_sq_le x)

/-- **Lemma 68.1e / (3.8)**: the large-excess-to-large-potential direction,
`lam V x / (2 m) ≤ E x ^ 2`, proved from strong convexity (`grad_sq_ge`) and valid under the
bandwidth condition `R ≤ E x` (below it, `E` carries no information: the `(·)_+` clips it to zero
while the gradient can still be large). -/
lemma lower_cond (h : LyapBoundsSetup m) (x : Fin m → ℝ) (hE : h.R ≤ h.excess x) :
    h.lam * h.V x / (2 * (m : ℝ)) ≤ h.excess x ^ 2 := by
  have h1 : 2 * h.lam * (h.F x - h.F h.xstar) ≤ ∑ i, (h.f x i) ^ 2 := h.grad_sq_ge x
  have h2 : ∑ i, (h.f x i) ^ 2 ≤ 4 * (m : ℝ) * h.excess x ^ 2 := h.excess_max x hE
  have hscale : 2 * h.lam * (h.F x - h.F h.xstar) ≤ 4 * (m : ℝ) * h.excess x ^ 2 :=
    h1.trans h2
  have hm : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2m : 0 < 2 * (m : ℝ) := by linarith
  rw [div_le_iff₀ h2m]
  show h.lam * (h.F x - h.F h.xstar) ≤ h.excess x ^ 2 * (2 * (m : ℝ))
  nlinarith [hscale]

end LyapBoundsSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
