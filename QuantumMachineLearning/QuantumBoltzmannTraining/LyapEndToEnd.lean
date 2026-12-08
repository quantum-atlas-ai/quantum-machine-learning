module

public import QuantumMachineLearning.QuantumBoltzmannTraining.LyapBounds
public import QuantumMachineLearning.QuantumBoltzmannTraining.LyapSteps
public import QuantumMachineLearning.QuantumBoltzmannTraining.PotentialLyapunov
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# Theorem 69.1 end to end (round 72): `LyapBounds` + `LyapSteps` → `LyapSetup69`

The three Lean files of rounds 71-72 split Theorem 69.1 into three layers:

* `LyapBounds` proves the two potential-versus-excess bounds (`upper`, `lower_cond`) from the
  descent lemma and strong convexity;
* `LyapSteps` proves the one-step decrease of a clipped conservative step (`step_decrease`) and the
  backward accounting of a whole sweep (`sweep_start_excess`);
* `PotentialLyapunov` carries the abstract core `LyapSetup69`, whose four fields `decrease`,
  `control`, `lower_cond`, `upper` and whose side condition `hc` are hypotheses there, and whose
  `existence` is the conclusion of Theorem 69.1.

This file closes the last gap: from the model data plus the **trace of one Gauss-Seidel sweep** it
*constructs* the `LyapSetup69` instance, so that all five inputs of `existence` become theorems
about the data. Nothing in the statement of `theorem_69_1` below is a field of `LyapSetup69`.

## The data: `SweepTrace`

`SweepTrace m` merges the fields of `LyapBoundsSetup m` — the objective `F`, the gradient `f`, the
minimiser `xstar`, `lam = λ_min`, `Λe = Λ_eig`, the bandwidth `R = R′`, the descent lemma
`descent_lemma`, the strong-convexity lower bound `strong_convex_lb`, minimality `hmin` and
`hm : 1 ≤ m` — with the fields of `LyapStepsSetup m` — `Λ`, `Λ_off`, `binf = b∞`, `noise = g`, the
coordinate-wise descent lemma `coord_descent`, the reported residual `Φhat` and the bias-and-noise
bound `bias_le`. The two structures share `F` and the gradient, so they cannot both be parents of
one structure (both would own `F`); the merge is written out field by field here, and
`toSteps : LyapStepsSetup m` recovers the `LyapSteps` view with `g := f` and `R' := R`.

On top of the model data, a `SweepTrace` carries the sweep heads `x : ℕ → ℝ^m`, the query points
`query k n` (`n = 0, …, m`) and the moves `xi_seq`, subject to the three **trace hypotheses** of
the paper:

* `hstart`, `hnext` — the trace of sweep `k` starts at `x k` and ends at `x (k+1)`;
* `step` — **(T1)**: `z_{j+1} = update z_j j (z_j j - ξ_j / Λ)`, the clipped conservative step;
* `xi_rule` — **(T2)**: `ξ_j = sign (Φ̂ z_j j) * max (|Φ̂ z_j j| - R′) 0`, the learner's rule —
  this is exactly `LyapStepsSetup.xi` (`xi_seq_eq_xi`);
* `lip` — **(T3)**: the off-diagonal Lipschitz bound along the trace,
  `|f (z_j) j - f (x k) j| ≤ Λ_off * (∑_{l < j} |ξ_l|) / Λ`. Before the `j`-th update only the
  coordinates `l < j` have moved, by `|ξ_l| / Λ` each.

The trace is **data**: this file does not construct a learner or prove that a sweep sequence
exists. It assumes one and derives the theorem for it. Everything is deterministic.

## Proved here

* `toSteps` — the `LyapStepsSetup` view of a `SweepTrace` (`g := f`, `R' := R`);
* `xi_seq_eq_xi` — the trace's move is literally `LyapStepsSetup.xi` at the query point;
* `sweep_decrease` — **(D), first form**: telescoping `step_decrease` over the `m` coordinates of
  one sweep gives `F (x (k+1)) ≤ F (x k) - (∑_j ξ_j ^ 2) / (2 Λ)`;
* `sum_abs_sq_le` — Cauchy–Schwarz: `(∑_j |ξ_j|) ^ 2 ≤ m * ∑_j ξ_j ^ 2`;
* `sweep_decrease_abs` — **(D), second form**: `F (x (k+1)) ≤ F (x k) - S k ^ 2 / (2 m Λ)` with
  `S k = ∑_j |ξ_j|` — this is `decrease` of `LyapSetup69` with `A = 2 m Λ`;
* `control_per` — the per-coordinate backward accounting
  `|f (x k) j| ≤ (R′ + b∞ + g) + |ξ_j| + (Λ_off / Λ) * S k`, from `query_residual` and (T3);
* `sweep_start_excess_bound` — the `(R′ + b∞ + g)`-excess form: `LyapSteps`'
  `sweep_start_excess` instantiated at the sweep-start gradient;
* `sweep_control` — **(Ctl)**: `E (x k) ≤ (b∞ + g) + (1 + Λ_off / Λ) * S k` for the `R′`-excess
  `E` of `LyapBounds`, by taking the maximum over the coordinates of `control_per`;
* `lyapSetup` — the `LyapSetup69` instance, with `V k = V (x k)`, `S k = ∑_j |ξ k j|`,
  `E k = excess (x k)`, `A = 2 m Λ`, `γ = 1 + Λ_off / Λ`, `β₀ = b∞ + g`, and the fields
  `decrease` (`sweep_decrease_abs`), `control` (`sweep_control`), `lower_cond`
  (`LyapBounds.lower_cond` at `R′ ≤ E k`) and `upper` (`LyapBounds.upper`), plus `hc` (`hκ`);
* `theorem_69_1` — Theorem 69.1 read off `LyapSetup69.existence`:
  `∃ k ≤ ⌈(8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ ^ 2)⌉ + 1, E (x k) < τ`;
* `residual_le_of_excess_lt` — the remaining half of (3.3): `E x < τ` gives every coordinate
  `|f x j| < R′ + τ`, because `|f x j| - R′ ≤ E x` (`LyapBounds.sub_le_excess`);
* `theorem_69_1_residual` — Theorem 69.1 with that half appended, in the paper's `ε` form: for
  `τ ≤ ε - R′` some sweep head among the first `⌈·⌉ + 1` has `∀ j, |f (x k) j| < ε` (i.e.
  `max_j |f_j| < ε`).

## Assumed (fields), not proved here

* the descent lemma and the strong-convexity lower bound (textbook convex analysis; Mathlib's
  `ConvexOn` API does not give the coordinate constants used by the paper);
* the coordinate-wise descent lemma `coord_descent` and the bias-and-noise bound `bias_le`
  (`LyapSteps` fields);
* **(T3)** the off-diagonal Lipschitz bound along the trace: a consequence of `Λ_off`-Lipschitz
  continuity of `f` in the other coordinates, carried as a hypothesis because `f` is an abstract
  map;
* `hκ : λ_min ≤ 8 · (2 m Λ) · γ ^ 2`, the side condition `hc` of `LyapSetup69`. In the application
  it is guaranteed by `λ_min ≤ Λ ≤ 8 A γ ^ 2` with `A = 2 m Λ` and `γ = 1 + Λ_off / Λ ≥ 1` (so
  `Λ ≤ 2 m Λ ≤ 8 A γ ^ 2`, and the paper's `λ_min ≤ Λ` is its §1.1 relation), but it is **not
  derivable from the other fields** of the structure: `λ_min` and `Λ` are independent constants
  here, and nothing in `LyapBoundsSetup` or `LyapStepsSetup` links them;
* `hgap : 0 ≤ R′ - b∞ - g`, the nonnegative gap: it is implied in the application by
  `b∞ + g ≤ ε/4 = R′/2`, and only its nonnegativity is used here and in `LyapSteps` (the sign of
  the clipped move needs `b∞ + g ≤ R′`, the one-step decrease needs `ρ_g ≥ 0`);
* the trace itself (the sequences `x`, `query`, `xi_seq` and (T1)-(T3)).

## Not covered

The construction of the learner that produces the trace (the linearisation, the reported residual
`Φ̂`, the clipping map), the identification of `f` with `∇F`, the stochastic part (the noise enters
only through `binf` and `noise`), and the concrete values of `m`, `Λ`, `Λ_off`, `Λ_eig`, `λ_min`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- One run of the clipped Gauss-Seidel learner: the model data of `LyapBoundsSetup` and
`LyapStepsSetup` merged, plus a sequence of sweep traces.

The two parent structures cannot both be parents of one structure (both own `F`), so their fields
are written out here; `toSteps` recovers the `LyapSteps` view. The extra field `hκ` is the side
condition `hc` of `LyapSetup69`, see the module docstring. -/
structure SweepTrace (m : ℕ) extends LyapBoundsSetup m where
  /-- `Λ`: the curvature upper bound of the coordinate-wise descent lemma. -/
  Λ : ℝ
  /-- `Λ_off`: the off-diagonal Lipschitz constant of the gradient. -/
  Λ_off : ℝ
  /-- `b∞`: the bias bound on the reported residual. -/
  binf : ℝ
  /-- `g`: the noise bound on the reported residual. -/
  noise : ℝ
  hΛ : 0 < Λ
  hΛoff : 0 ≤ Λ_off
  hb : 0 ≤ binf
  hnoise : 0 ≤ noise
  /-- The gap `ρ_g = R′ - b∞ - g` is nonnegative, so `b∞ + g ≤ R′` and the clipped move is
  conservative. -/
  hgap : 0 ≤ R - binf - noise
  /-- The coordinate-wise descent lemma with curvature `Λ`. -/
  coord_descent : ∀ (x : Fin m → ℝ) (j : Fin m) (Δ : ℝ),
      F (Function.update x j (x j + Δ)) ≤ F x + Δ * f x j + (Λ / 2) * Δ ^ 2
  /-- The learner's reported estimate of the residual. -/
  Φhat : (Fin m → ℝ) → Fin m → ℝ
  /-- Bias and noise: the report is within `b∞ + g` of the true residual. -/
  bias_le : ∀ z j, |Φhat z j - f z j| ≤ binf + noise
  /-- The side condition `λ_min ≤ 8 · (2 m Λ) · γ ^ 2` of `LyapSetup69` (its `hc`), free in the
  application. -/
  hκ : lam ≤ 8 * (2 * (m : ℝ) * Λ) * (1 + Λ_off / Λ) ^ 2
  /-- The sweep heads `x k`. -/
  x : ℕ → Fin m → ℝ
  /-- The query points `query k n` of sweep `k`, for `n = 0, …, m`. -/
  query : ℕ → ℕ → Fin m → ℝ
  /-- The moves `ξ` of sweep `k`. -/
  xi_seq : ℕ → Fin m → ℝ
  /-- The trace starts at the sweep head: `z_0 = x k`. -/
  hstart : ∀ k, query k 0 = x k
  /-- The trace ends at the next sweep head: `x (k + 1) = z_m`. -/
  hnext : ∀ k, x (k + 1) = query k m
  /-- **(T1)** each step updates one coordinate with the move `-ξ_j / Λ`. -/
  step : ∀ (k : ℕ) (j : Fin m),
      query k ((j : ℕ) + 1) =
        Function.update (query k (j : ℕ)) j (query k (j : ℕ) j - xi_seq k j / Λ)
  /-- **(T2)** the learner's clipped rule: the trace's move is `LyapStepsSetup.xi`. -/
  xi_rule : ∀ (k : ℕ) (j : Fin m),
      xi_seq k j = Real.sign (Φhat (query k (j : ℕ)) j) * max (|Φhat (query k (j : ℕ)) j| - R) 0
  /-- **(T3)** the off-diagonal Lipschitz bound along the trace: before the `j`-th update only the
  coordinates `l < j` have moved, by `|ξ_l| / Λ` each. -/
  lip : ∀ (k : ℕ) (j : Fin m),
      |f (query k (j : ℕ)) j - f (x k) j| ≤
        Λ_off * (Finset.sum (Finset.univ.filter (fun l : Fin m => l < j))
          fun l => |xi_seq k l|) / Λ

namespace SweepTrace

variable {m : ℕ}

/-- The `LyapStepsSetup` view of a `SweepTrace`: the gradient is `f`, and the bandwidth `R'` is the
same `R` as in `LyapBoundsSetup`. -/
def toSteps (h : SweepTrace m) : LyapStepsSetup m where
  F := h.F
  g := h.f
  Λ := h.Λ
  Λ_off := h.Λ_off
  binf := h.binf
  noise := h.noise
  R' := h.R
  hΛ := h.hΛ
  hΛoff := h.hΛoff
  hb := h.hb
  hnoise := h.hnoise
  hR' := h.hR
  hgap := h.hgap
  coord_descent := h.coord_descent
  Φhat := h.Φhat
  bias_le := h.bias_le

/-- **(T2) unfolded**: the trace's move `ξ` is the learner's clipped step `LyapStepsSetup.xi` at the
query point. -/
lemma xi_seq_eq_xi (h : SweepTrace m) (k : ℕ) (j : Fin m) :
    h.xi_seq k j = h.toSteps.xi (h.query k (j : ℕ)) j := by
  rw [h.xi_rule k j]
  rfl

/-- **(D), first form**: one sweep decreases the objective by the squared moves divided by
`2 Λ`.

The proof is a telescoping sum of `LyapStepsSetup.step_decrease` over the `m` coordinates: the
trace visits `z_0 = x k, …, z_m = x (k + 1)`, and the `j`-th visit costs at least `ξ_j ^ 2 / (2 Λ)`
(and moves nothing when `ξ_j = 0`). The partial sums are taken over
`Finset.univ.filter (fun l => l < n)`, so that the induction runs on the natural number of updates;
this is also why `query` is indexed by `ℕ` rather than by `Fin (m + 1)`. -/
theorem sweep_decrease (h : SweepTrace m) (k : ℕ) :
    h.F (h.x (k + 1)) ≤ h.F (h.x k) - (∑ j, h.xi_seq k j ^ 2) / (2 * h.Λ) := by
  -- one coordinate step, at the `n`-th update
  have hstep : ∀ (n : ℕ) (hn : n < m),
      h.F (h.query k (n + 1)) ≤ h.F (h.query k n) - (h.xi_seq k ⟨n, hn⟩ ^ 2 / 2) / h.Λ := by
    intro n hn
    have hs := h.toSteps.step_decrease (h.query k n) ⟨n, hn⟩
    have hxi : h.toSteps.xi (h.query k n) ⟨n, hn⟩ = h.xi_seq k ⟨n, hn⟩ :=
      (h.xi_seq_eq_xi k ⟨n, hn⟩).symm
    have hupd : Function.update (h.query k n) ⟨n, hn⟩
          (h.query k n ⟨n, hn⟩ - h.xi_seq k ⟨n, hn⟩ / h.Λ) = h.query k (n + 1) := by
      have hst := h.step k ⟨n, hn⟩
      simpa using hst.symm
    have hΛeq : h.toSteps.Λ = h.Λ := rfl
    rw [hxi, hΛeq, hupd] at hs
    exact hs
  -- the partial sums
  have key : ∀ (n : ℕ), n ≤ m →
      h.F (h.query k n) ≤ h.F (h.query k 0) -
        Finset.sum (Finset.univ.filter (fun j : Fin m => (j : ℕ) < n))
          fun j => (h.xi_seq k j ^ 2 / 2) / h.Λ := by
    intro n
    induction n with
    | zero =>
        intro _
        simp
    | succ n ih =>
        intro hn
        have hnm : n < m := hn
        have hih := ih (Nat.le_of_lt hnm)
        have hst := hstep n hnm
        have hfilt : Finset.univ.filter (fun j : Fin m => (j : ℕ) < n + 1)
            = insert ⟨n, hnm⟩ (Finset.univ.filter (fun j : Fin m => (j : ℕ) < n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            rcases Nat.lt_or_ge (j : ℕ) n with hlt | hge
            · exact Or.inr hlt
            · have heq : (j : ℕ) = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
              exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self n
            · exact Nat.lt_succ_of_lt hlt
        have hnot : (⟨n, hnm⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m => (j : ℕ) < n) := by
          simp
        rw [hfilt, Finset.sum_insert hnot]
        linarith
  -- the whole sweep
  have hmain := key m le_rfl
  have hfilt_all : Finset.univ.filter (fun j : Fin m => (j : ℕ) < m) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro j _
    exact j.isLt
  rw [hfilt_all] at hmain
  have hsum : ∑ j, (h.xi_seq k j ^ 2 / 2) / h.Λ = (∑ j, h.xi_seq k j ^ 2) / (2 * h.Λ) := by
    simp only [div_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum] at hmain
  calc h.F (h.x (k + 1)) = h.F (h.query k m) := by rw [h.hnext k]
    _ ≤ h.F (h.query k 0) - (∑ j, h.xi_seq k j ^ 2) / (2 * h.Λ) := hmain
    _ = h.F (h.x k) - (∑ j, h.xi_seq k j ^ 2) / (2 * h.Λ) := by rw [h.hstart k]

/-- **Cauchy–Schwarz** for the moves of one sweep: `(∑_j |ξ_j|) ^ 2 ≤ m * ∑_j ξ_j ^ 2`. This is
`Finset.sum_mul_sq_le_sq_mul_sq` at `f = 1` and `g = |ξ|`, with `∑_j 1 = m` and `|ξ| ^ 2 = ξ ^ 2`. -/
lemma sum_abs_sq_le (h : SweepTrace m) (k : ℕ) :
    (∑ j, |h.xi_seq k j|) ^ 2 ≤ (m : ℝ) * ∑ j, h.xi_seq k j ^ 2 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ : Fin m => (1 : ℝ)) (fun j => |h.xi_seq k j|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hCS
  simpa using hCS

/-- **(D), second form**: `F (x (k+1)) ≤ F (x k) - S k ^ 2 / (2 m Λ)` with `S k = ∑_j |ξ_j|`.

This is the `decrease` field of `LyapSetup69` with `A = 2 m Λ`: `sweep_decrease` gives the bound
with `∑ ξ_j ^ 2` in place of `S k ^ 2`, and Cauchy–Schwarz (`sum_abs_sq_le`) costs exactly the
factor `m`. -/
theorem sweep_decrease_abs (h : SweepTrace m) (k : ℕ) :
    h.F (h.x (k + 1)) ≤
      h.F (h.x k) - (∑ j, |h.xi_seq k j|) ^ 2 / (2 * (m : ℝ) * h.Λ) := by
  have h1 := h.sweep_decrease k
  have h2 := h.sum_abs_sq_le k
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm)
  have hpos : 0 < 2 * (m : ℝ) * h.Λ := by
    have h2m : 0 < 2 * (m : ℝ) := by linarith
    exact mul_pos h2m h.hΛ
  have hstep : (∑ j, |h.xi_seq k j|) ^ 2 / (2 * (m : ℝ) * h.Λ) ≤
      ((m : ℝ) * ∑ j, h.xi_seq k j ^ 2) / (2 * (m : ℝ) * h.Λ) :=
    div_le_div_of_nonneg_right h2 hpos.le
  have heq : ((m : ℝ) * ∑ j, h.xi_seq k j ^ 2) / (2 * (m : ℝ) * h.Λ) =
      (∑ j, h.xi_seq k j ^ 2) / (2 * h.Λ) := by
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    have hΛne : h.Λ ≠ 0 := ne_of_gt h.hΛ
    field_simp
  linarith [h1, hstep, heq]

/-- **The per-coordinate backward accounting**: at the start of sweep `k`,
`|f (x k) j| ≤ (R′ + b∞ + g) + |ξ_j| + (Λ_off / Λ) * S k`.

The true residual at the query point is at most the bandwidth plus the move plus `b∞ + g`
(`LyapStepsSetup.query_residual`, with `xi_seq_eq_xi`), and the residual at the sweep head differs
from it by at most `Λ_off * (∑_{l < j} |ξ_l|) / Λ` by (T3), which the sum over `l < j` bounds by
`(Λ_off / Λ) * S k`. -/
lemma control_per (h : SweepTrace m) (k : ℕ) :
    ∀ j : Fin m,
      |h.f (h.x k) j| ≤ (h.R + h.binf + h.noise) + |h.xi_seq k j| +
        (h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| := by
  intro j
  -- the residual at the query point
  have hq : |h.f (h.query k (j : ℕ)) j| ≤ h.R + |h.xi_seq k j| + h.binf + h.noise := by
    have hqr := h.toSteps.query_residual (h.query k (j : ℕ)) j
    rwa [← h.xi_seq_eq_xi k j] at hqr
  -- the Lipschitz step, with the prefix sum bounded by the whole sum
  have hlip := h.lip k j
  have hsub : Finset.sum (Finset.univ.filter (fun l : Fin m => l < j))
        (fun l => |h.xi_seq k l|) ≤ ∑ l, |h.xi_seq k l| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => abs_nonneg _)
  have hb2 : |h.f (h.query k (j : ℕ)) j - h.f (h.x k) j| ≤
      (h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| := by
    have h1 : h.Λ_off * (Finset.sum (Finset.univ.filter (fun l : Fin m => l < j))
          (fun l => |h.xi_seq k l|)) / h.Λ ≤ h.Λ_off * (∑ l, |h.xi_seq k l|) / h.Λ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub h.hΛoff) h.hΛ.le
    have h2 : h.Λ_off * (∑ l, |h.xi_seq k l|) / h.Λ =
        (h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    linarith [hlip, h1, h2]
  -- the triangle inequality
  have htri : |h.f (h.x k) j| ≤
      |h.f (h.query k (j : ℕ)) j| + |h.f (h.query k (j : ℕ)) j - h.f (h.x k) j| := by
    have habs := abs_add_le (h.f (h.x k) j - h.f (h.query k (j : ℕ)) j)
      (h.f (h.query k (j : ℕ)) j)
    have hsum : h.f (h.x k) j - h.f (h.query k (j : ℕ)) j + h.f (h.query k (j : ℕ)) j =
        h.f (h.x k) j := by ring
    rw [hsum, abs_sub_comm] at habs
    linarith
  linarith [htri, hq, hb2]

/-- **`LyapSteps`' `sweep_start_excess` at the sweep-start gradient**: the excess of `f (x k)`
over the floor `R′ + b∞ + g` is at most `(1 + Λ_off / Λ) * S k`.

This is `LyapStepsSetup.sweep_start_excess` applied to the per-coordinate bound `control_per`; it
is the form in which round 71 proved the control, before the floor `b∞ + g` is separated off (that
separation is `sweep_control`). -/
lemma sweep_start_excess_bound (h : SweepTrace m) (k : ℕ) :
    (Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm⟩, Finset.mem_univ _⟩
        fun j => max (|h.f (h.x k) j| - (h.R + h.binf + h.noise)) 0) ≤
      (1 + h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| :=
  h.toSteps.sweep_start_excess (Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm) (h.control_per k)

/-- **(Ctl)**: the `R′`-excess at the start of sweep `k` is at most the floor `b∞ + g` plus
`γ = 1 + Λ_off / Λ` times the movement `S k = ∑_j |ξ_j|`.

By `control_per`, `|f (x k) j| - R′ ≤ (b∞ + g) + |ξ_j| + (Λ_off / Λ) S k`, and `|ξ_j| ≤ S k`; the
maximum over the `m` coordinates of `max (|f (x k) j| - R′) 0` is the `excess` of `LyapBounds`. -/
theorem sweep_control (h : SweepTrace m) (k : ℕ) :
    h.excess (h.x k) ≤ (h.binf + h.noise) + (1 + h.Λ_off / h.Λ) * ∑ j, |h.xi_seq k j| := by
  have hper := h.control_per k
  have hS : 0 ≤ ∑ l, |h.xi_seq k l| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hβ : 0 ≤ h.binf + h.noise := by linarith [h.hb, h.hnoise]
  have hcoef : 0 ≤ h.Λ_off / h.Λ := div_nonneg h.hΛoff h.hΛ.le
  have hone : 0 ≤ 1 + h.Λ_off / h.Λ := by linarith
  have hC0 : 0 ≤ (h.binf + h.noise) + (1 + h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| := by
    have := mul_nonneg hone hS
    linarith
  refine Finset.sup'_le h.univNonempty
    (fun j => max (|h.f (h.x k) j| - h.R) 0) ?_
  intro j _
  refine max_le ?_ hC0
  have hp := hper j
  have hsingle : |h.xi_seq k j| ≤ ∑ l, |h.xi_seq k l| :=
    Finset.single_le_sum (f := fun l => |h.xi_seq k l|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hexp : (1 + h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| =
      ∑ l, |h.xi_seq k l| + (h.Λ_off / h.Λ) * ∑ l, |h.xi_seq k l| := by ring
  nlinarith [hp, hsingle, hcoef, hβ]

/-- **The excess controls every coordinate**: if the `R′`-excess `E x` is below `τ`, then every
residual obeys `|f x j| < R′ + τ` — the second half of the paper's (3.3), which reads
`max_j |f_j| ≤ R′ + τ ≤ ε`.

Immediate from `LyapBounds.sub_le_excess` (`|f x j| - R′ ≤ E x`) and `E x < τ`. -/
lemma residual_le_of_excess_lt (h : SweepTrace m) (x : Fin m → ℝ) {τ : ℝ}
    (hτ : h.excess x < τ) : ∀ j, |h.f x j| < h.R + τ := by
  intro j
  have h1 := h.sub_le_excess x j
  linarith

/-- **The `LyapSetup69` instance of a `SweepTrace`.**

Every field of the abstract core is now a theorem about the data:

* `V k = V (x k)`, `S k = ∑_j |ξ k j|`, `E k = excess (x k)` are the sequences of `LyapBounds`;
* `A = 2 m Λ`, `γ = 1 + Λ_off / Λ`, `β₀ = b∞ + g`, `lam = λ_min`, `Λe = Λ_eig`, `R = R′`;
* `decrease` is `sweep_decrease_abs` (D);
* `control` is `sweep_control` (Ctl);
* `lower_cond` is `LyapBounds.lower_cond`, under the hypothesis `R′ ≤ E k`;
* `upper` is `LyapBounds.upper`;
* `hc : lam ≤ 8 A γ ^ 2` is the field `hκ`. -/
noncomputable def lyapSetup (h : SweepTrace m) : LyapSetup69 where
  m := (m : ℝ)
  A := 2 * (m : ℝ) * h.Λ
  γ := 1 + h.Λ_off / h.Λ
  lam := h.lam
  Λe := h.Λe
  β₀ := h.binf + h.noise
  R := h.R
  hm := by exact_mod_cast h.hm
  hA := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h.hm)
    have h2m : 0 < 2 * (m : ℝ) := by linarith
    exact mul_pos h2m h.hΛ
  hγ := by
    have hcoef : 0 ≤ h.Λ_off / h.Λ := div_nonneg h.hΛoff h.hΛ.le
    linarith
  hlam := h.hlam
  hΛe := h.hΛe
  hβ := by linarith [h.hb, h.hnoise]
  hR := h.hR
  V := fun k => h.V (h.x k)
  S := fun k => ∑ j, |h.xi_seq k j|
  E := fun k => h.excess (h.x k)
  hV := fun k => h.V_nonneg (h.x k)
  hS := fun k => Finset.sum_nonneg fun j _ => abs_nonneg _
  hE := fun k => h.excess_nonneg (h.x k)
  decrease := by
    intro k
    have h1 := h.sweep_decrease_abs k
    show h.F (h.x (k + 1)) - h.F h.xstar ≤
      h.F (h.x k) - h.F h.xstar - (∑ j, |h.xi_seq k j|) ^ 2 / (2 * (m : ℝ) * h.Λ)
    linarith [h1]
  control := by
    intro k
    exact h.sweep_control k
  lower_cond := by
    intro k hE
    exact h.lower_cond (h.x k) hE
  upper := by
    intro k
    exact h.upper (h.x k)
  hc := h.hκ

/-- **Theorem 69.1, end to end**: for every `τ > 0` with `2 (b∞ + g) ≤ τ` and `R′ ≤ τ` (in the
paper `τ = max(2 (b∞ + g), R′)`), some sweep head among the first
`⌈(8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ ^ 2)⌉ + 1` has `R′`-excess below `τ`.

This is `LyapSetup69.existence` applied to the constructed instance `lyapSetup`: the count is
`8 m A γ ^ 2 / lam` with `A = 2 m Λ`, i.e. `16 m ^ 2 Λ γ ^ 2 / λ_min`, and `V 0 = V (x 0)`. -/
theorem theorem_69_1 (h : SweepTrace m) {τ : ℝ} (hτ : 0 < τ)
    (hβ : 2 * (h.binf + h.noise) ≤ τ) (hR : h.R ≤ τ) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / τ ^ 2)) + 1,
      h.excess (h.x k) < τ := by
  simpa only [lyapSetup] using h.lyapSetup.existence hτ hβ hR

/-- **Theorem 69.1 with the pointwise residual bound** (the paper's (3.3), both halves): for every
`τ > 0` with `2 (b∞ + g) ≤ τ`, `R′ ≤ τ` and `R′ + τ ≤ ε`, some sweep head among the first
`⌈(8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ ^ 2)⌉ + 1` has **every** coordinate below `ε`:
`∀ j, |f (x k) j| < ε`, i.e. `max_j |f_j| < ε`.

This is `theorem_69_1` (`excess (x k) < τ`) followed by `residual_le_of_excess_lt`
(`|f (x k) j| < R′ + τ`) and `R′ + τ ≤ ε`. In the paper's calibration `τ = max(2 (b∞ + g), R′)`
and `ε` is the target, so the hypothesis is `max(2 (b∞ + g), R′) ≤ ε - R′`. The `ε = R′ + τ` case
is exactly the `max_j |f_j| ≤ R′ + τ` bound of the paper. -/
theorem theorem_69_1_residual (h : SweepTrace m) {τ ε : ℝ} (hτ : 0 < τ)
    (hβ : 2 * (h.binf + h.noise) ≤ τ) (hRt : h.R ≤ τ) (hε : h.R + τ ≤ ε) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / τ ^ 2)) + 1,
      ∀ j, |h.f (h.x k) j| < ε := by
  obtain ⟨k, hk, hex⟩ := h.theorem_69_1 hτ hβ hRt
  exact ⟨k, hk, fun j => lt_of_lt_of_le (h.residual_le_of_excess_lt (h.x k) hex j) hε⟩

end SweepTrace

end QuantumMachineLearning.QuantumBoltzmannTraining
