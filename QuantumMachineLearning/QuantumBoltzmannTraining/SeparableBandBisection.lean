module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The separable band bisection (round 51): scalar core

The round-51 learner bisects an interval `[A, B]` that is known to contain the root `θ*` of a moment
function `t` against a target `a` (`t θ* = a`). The device reports a field `Φ` within `2η` of `t`; at
the midpoint `c` the learner estimates the reported residual `Φ c - a`, with error at most `g` in the
field and at most `d₀` in the target, and either accepts `c` or discards one half.

`BisSetup` collects the analytic hypotheses on `t` and `Φ`:

* `t_anti` — `t` is strictly decreasing (a moment falls as the parameter grows);
* `t_lip` — `t` is `L`-Lipschitz;
* `bias` — the reported field is within `2η` of the true one;
* `root` — `t θ* = a`.

**Sign convention.** Since `t` is strictly decreasing and `t θ* = a`, the true residual `r x = t x - a`
is *positive* to the left of the root and *negative* to its right. So a *negative* estimate
(`m - â < -R'`) puts the root to the left of the midpoint: `invariant_neg` concludes `θ* < x`, and the
step keeps the left half `[A, c]`. A *positive* estimate (`R' < m - â`) puts the root to the right:
`invariant_pos` concludes `x < θ*`, and the step keeps the right half `[c, B]`. `KeepsRoot` records
exactly this, and `keepsRoot_of_estimate` derives it from the two invariants for a decision that
reads an estimate above `R'` as "root to the right" (the hypothesis `hband` excludes the acceptance
band `|m c - â c| ≤ R'`, where the learner stops instead of stepping).

Proved here:

* `BisSetup.rep_sub_r` — the reported residual is within `2η` of the true residual;
* `BisSetup.accept_good` — (Lemma 51.1) an accepted point has true residual at most
  `R' + g + d₀ + 2η`;
* `BisSetup.invariant_neg` — (Lemma 51.2, negative residual) `m - â < -R'` gives `θ* < x`;
* `BisSetup.invariant_pos` — (Lemma 51.2, positive residual) `R' < m - â` gives `x < θ*`;
* `BisSetup.terminate_near_root` — (Lemma 51.3) a midpoint within `δθ = (R' - 2η - g - d₀)/L` of the
  root is accepted;
* `BisSetup.step`, `BisSetup.bis` — the halving recursion (`dec` is the decision at the midpoint,
  `true` keeping the right half `[c, b]`, `false` the left half `[a, c]`), with `BisSetup.step_length`,
  `BisSetup.interval_length_halves` (the length after `k` steps is `2B/2^k`, whatever the decisions),
  `BisSetup.KeepsRoot` (the decision keeps the half that contains the root),
  `BisSetup.keepsRoot_of_estimate` (the two invariants make that decision correct outside the
  acceptance band), `BisSetup.root_mem_after_k` (with correct decisions the root stays in the
  interval) and `BisSetup.midpoint_near_root` (the midpoint is within `B/2^k` of the root).

The root is spelled `θstar` because `θ*` is not a Lean identifier.

Not covered: the acceptance band as a stopping rule (the decision `dec` is an arbitrary parameter
here), the device model behind `bias`, the choice of `R'`, `g`, `d₀`, and the probabilistic part of
the learner (the error bounds are hypotheses, not estimates).
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- Scalar core of the round-51 band bisection: a strictly decreasing, `L`-Lipschitz moment function
`t`, a target `a`, a root `θ*` with `t θ* = a`, and a reported field `Φ` within `2η` of `t`. The root
is spelled `θstar` because `θ*` is not a Lean identifier. -/
structure BisSetup where
  t : ℝ → ℝ
  Φ : ℝ → ℝ
  a : ℝ
  θstar : ℝ
  L : ℝ
  η : ℝ
  t_anti : ∀ x y, x < y → t y < t x
  t_lip : ∀ x y, |t x - t y| ≤ L * |x - y|
  bias : ∀ x, |Φ x - t x| ≤ 2 * η
  root : t θstar = a

namespace BisSetup

/-- True residual at `x`. -/
def r (h : BisSetup) (x : ℝ) : ℝ := h.t x - h.a

/-- Reported residual at `x`. -/
def rep (h : BisSetup) (x : ℝ) : ℝ := h.Φ x - h.a

/-- The reported residual is within `2η` of the true residual. -/
lemma rep_sub_r (h : BisSetup) (x : ℝ) : |h.rep x - h.r x| ≤ 2 * h.η := by
  have hsub : h.rep x - h.r x = h.Φ x - h.t x := by
    simp only [rep, r]
    ring
  rw [hsub]
  exact h.bias x

/-- (Lemma 51.1) An accepted point — estimated residual within `R'`, estimate error ≤ `g`, target
error ≤ `d₀` — has true residual at most `R' + g + d₀ + 2η`. -/
lemma accept_good (h : BisSetup) {x m â R' g d₀ : ℝ}
    (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀) (hacc : |m - â| ≤ R') :
    |h.r x| ≤ R' + g + d₀ + 2 * h.η := by
  have hm' : |h.Φ x - m| ≤ g := by
    rw [abs_sub_comm]
    exact hm
  have hsplit : h.r x = (h.t x - h.Φ x) + (h.Φ x - m) + (m - â) + (â - h.a) := by
    simp only [r]
    ring
  rw [hsplit]
  have h1 := abs_add_le ((h.t x - h.Φ x) + (h.Φ x - m) + (m - â)) (â - h.a)
  have h2 := abs_add_le ((h.t x - h.Φ x) + (h.Φ x - m)) (m - â)
  have h3 := abs_add_le (h.t x - h.Φ x) (h.Φ x - m)
  have h4 : |h.t x - h.Φ x| ≤ 2 * h.η := by
    rw [abs_sub_comm]
    exact h.bias x
  linarith

/-- (Lemma 51.2, positive residual) `R' < m - â` proves the root is to the right of `x`: the
estimated residual exceeds `R'` by more than the total error `g + d₀ + 2η`, so the true residual is
positive, and `t` is strictly decreasing with `t θ* = a`. -/
lemma invariant_pos (h : BisSetup) {x m â R' g d₀ : ℝ}
    (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀)
    (hstep : R' < m - â) (hpos : 0 < R' - g - d₀ - 2 * h.η) :
    x < h.θstar := by
  have h1 : h.a - â ≤ d₀ := by
    have h' := (abs_le.mp hâ).1
    linarith
  have h2 : m - h.Φ x ≤ g := (abs_le.mp hm).2
  have h3 : R' - g - d₀ - 2 * h.η < h.t x - h.a := by
    have hb : h.Φ x - h.t x ≤ 2 * h.η := (abs_le.mp (h.bias x)).2
    have hsplit : h.t x - h.a = (h.t x - h.Φ x) + (h.Φ x - m) + (m - â) + (â - h.a) := by
      ring
    rw [hsplit]
    linarith
  have h4 : h.t x > h.a := by linarith
  rw [← h.root] at h4
  by_contra hcon
  have hle : h.θstar ≤ x := not_lt.mp hcon
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h5 := h.t_anti h.θstar x hlt
    linarith
  · rw [heq] at h4
    linarith

/-- (Lemma 51.2, negative residual) `m - â < -R'` proves the root is to the left of `x`: the
estimated residual is below `-R'` by more than the total error, so the true residual is negative, and
`t` is strictly decreasing with `t θ* = a`. -/
lemma invariant_neg (h : BisSetup) {x m â R' g d₀ : ℝ}
    (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀)
    (hstep : m - â < -R') (hpos : 0 < R' - g - d₀ - 2 * h.η) :
    h.θstar < x := by
  have h1 : â - h.a ≤ d₀ := (abs_le.mp hâ).2
  have h2 : h.Φ x - m ≤ g := by
    have h' := (abs_le.mp hm).1
    linarith
  have h3 : h.t x - h.a < -R' + g + d₀ + 2 * h.η := by
    have hb : -(2 * h.η) ≤ h.Φ x - h.t x := (abs_le.mp (h.bias x)).1
    have hsplit : h.t x - h.a = (h.t x - h.Φ x) + (h.Φ x - m) + (m - â) + (â - h.a) := by
      ring
    rw [hsplit]
    linarith
  have h4 : h.t x < h.a := by linarith
  rw [← h.root] at h4
  by_contra hcon
  have hle : x ≤ h.θstar := not_lt.mp hcon
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h5 := h.t_anti x h.θstar hlt
    linarith
  · rw [heq] at h4
    linarith

/-- (Lemma 51.3) A midpoint within `δθ = (R' − 2η − g − d₀)/L` of the root is accepted, provided the
estimates are within `g` and `d₀`. The hypothesis `0 < L` belongs to the interface (`δθ` is a
distance) and is not used by the proof. -/
lemma terminate_near_root (h : BisSetup) {x m â R' g d₀ : ℝ} (_hL : 0 < h.L)
    (hdθ : h.L * |x - h.θstar| ≤ R' - 2 * h.η - g - d₀)
    (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀) :
    |m - â| ≤ R' := by
  have hΦa : |h.Φ x - h.a| ≤ 2 * h.η + h.L * |x - h.θstar| := by
    have hsplit : h.Φ x - h.a = (h.Φ x - h.t x) + (h.t x - h.t h.θstar) := by
      rw [← h.root]
      ring
    rw [hsplit]
    have h1 := abs_add_le (h.Φ x - h.t x) (h.t x - h.t h.θstar)
    have h2 : |h.Φ x - h.t x| ≤ 2 * h.η := h.bias x
    have h3 : |h.t x - h.t h.θstar| ≤ h.L * |x - h.θstar| := h.t_lip x h.θstar
    linarith
  have h2 : |h.Φ x - h.a| ≤ R' - g - d₀ := by linarith
  have hsplit : m - â = (m - h.Φ x) + (h.Φ x - h.a) + (h.a - â) := by ring
  rw [hsplit]
  have h3 := abs_add_le ((m - h.Φ x) + (h.Φ x - h.a)) (h.a - â)
  have h4 := abs_add_le (m - h.Φ x) (h.Φ x - h.a)
  have h5 : |h.a - â| ≤ d₀ := by
    rw [abs_sub_comm]
    exact hâ
  linarith

/-- One halving step on an interval `p = (a, b)`, driven by the decision at the midpoint: `true`
keeps the right half `[c, b]`, `false` the left half `[a, c]`. -/
noncomputable def step (dec : ℝ → Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if dec ((p.1 + p.2) / 2) then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)

/-- `k` halving steps starting from `[-B, B]`; the decision `dec` is evaluated at the midpoint of the
current interval. -/
noncomputable def bis (B : ℝ) (dec : ℝ → Bool) : ℕ → ℝ × ℝ
  | 0 => (-B, B)
  | k + 1 => step dec (bis B dec k)

/-- The recursion at a successor. -/
lemma bis_succ (B : ℝ) (dec : ℝ → Bool) (k : ℕ) :
    bis B dec (k + 1) = step dec (bis B dec k) := rfl

/-- Every halving step halves the length. -/
lemma step_length (dec : ℝ → Bool) (p : ℝ × ℝ) :
    (step dec p).2 - (step dec p).1 = (p.2 - p.1) / 2 := by
  obtain ⟨lo, hi⟩ := p
  simp only [step]
  split
  · show hi - (lo + hi) / 2 = (hi - lo) / 2
    ring
  · show (lo + hi) / 2 - lo = (hi - lo) / 2
    ring

/-- (Lemma 51.4, length) After `k` halving steps from `[-B, B]` the interval has length `2B/2^k`,
whatever the decisions. -/
lemma interval_length_halves (B : ℝ) (dec : ℝ → Bool) (k : ℕ) :
    (bis B dec k).2 - (bis B dec k).1 = 2 * B / 2 ^ k := by
  induction k with
  | zero =>
      show B - (-B) = 2 * B / 2 ^ 0
      rw [pow_zero, div_one]
      ring
  | succ k ih =>
      rw [bis_succ, step_length, ih, pow_succ, div_div]

/-- A decision at the midpoint `c` is correct when the half it keeps still contains the root.
`dec c = true` keeps the right half `[c, B]` and needs `c < θ*`; `dec c = false` keeps the left half
`[A, c]` and needs `θ* < c`. The two implications are the conclusions of `invariant_pos` and
`invariant_neg`. -/
def KeepsRoot (h : BisSetup) (dec : ℝ → Bool) (c : ℝ) : Prop :=
  (dec c = true → c < h.θstar) ∧ (dec c = false → h.θstar < c)

/-- The two invariants make the decision correct outside the acceptance band. If the decision takes
the positive branch exactly when the estimated residual exceeds `R'` (`hdec`), and the estimate is
outside the band `|m c - â c| ≤ R'` (`hband`), the root lies on the side the decision keeps: the
positive case is `invariant_pos`, the negative case `invariant_neg`. -/
lemma keepsRoot_of_estimate (h : BisSetup) {R' g d₀ : ℝ} (hpos : 0 < R' - g - d₀ - 2 * h.η)
    {m â : ℝ → ℝ} (hm : ∀ x, |m x - h.Φ x| ≤ g) (hâ : ∀ x, |â x - h.a| ≤ d₀)
    {dec : ℝ → Bool} {c : ℝ} (hdec : dec c = true ↔ R' < m c - â c)
    (hband : m c - â c < -R' ∨ R' < m c - â c) :
    h.KeepsRoot dec c := by
  constructor
  · intro hd
    exact h.invariant_pos (hm c) (hâ c) (hdec.mp hd) hpos
  · intro hd
    have hnot : ¬ (R' < m c - â c) := by
      intro hlt
      have htrue : dec c = true := hdec.mpr hlt
      rw [hd] at htrue
      cases htrue
    have hstepped : m c - â c < -R' := by
      rcases hband with hlt | hgt
      · exact hlt
      · exact absurd hgt hnot
    exact h.invariant_neg (hm c) (hâ c) hstepped hpos

/-- (Lemma 51.4, membership) With correct decisions the root stays in the interval after `k` steps.
The hypothesis `0 < B` belongs to the interface (the starting interval is nondegenerate) and is not
used by the proof. -/
lemma root_mem_after_k (h : BisSetup) (B : ℝ) (dec : ℝ → Bool) (_hB : 0 < B)
    (hroot : -B ≤ h.θstar ∧ h.θstar ≤ B) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → h.KeepsRoot dec (((bis B dec j).1 + (bis B dec j).2) / 2)) →
      (bis B dec k).1 ≤ h.θstar ∧ h.θstar ≤ (bis B dec k).2 := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [bis] using hroot
  | succ k ih =>
      intro hcorr
      have hcorr' : ∀ j : ℕ, j < k →
          h.KeepsRoot dec (((bis B dec j).1 + (bis B dec j).2) / 2) :=
        fun j hj => hcorr j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hmem := ih hcorr'
      have hc := hcorr k (Nat.lt_succ_self k)
      generalize hdef : bis B dec k = p at *
      obtain ⟨lo, hi⟩ := p
      rw [bis_succ, hdef]
      simp only [step]
      split
      · rename_i hd
        exact ⟨le_of_lt (hc.1 hd), hmem.2⟩
      · rename_i hd
        have hdf : dec ((lo + hi) / 2) = false := by
          cases hb : dec ((lo + hi) / 2) with
          | false => rfl
          | true => exact absurd hb hd
        exact ⟨hmem.1, le_of_lt (hc.2 hdf)⟩

/-- (Lemma 51.4, midpoint) With correct decisions the midpoint after `k` steps is within `B/2^k` of
the root. -/
lemma midpoint_near_root (h : BisSetup) (B : ℝ) (dec : ℝ → Bool) (hB : 0 < B)
    (hroot : -B ≤ h.θstar ∧ h.θstar ≤ B) (k : ℕ)
    (hcorr : ∀ j : ℕ, j < k → h.KeepsRoot dec (((bis B dec j).1 + (bis B dec j).2) / 2)) :
    |((bis B dec k).1 + (bis B dec k).2) / 2 - h.θstar| ≤ B / 2 ^ k := by
  have hmem := h.root_mem_after_k B dec hB hroot k hcorr
  have hlen : (bis B dec k).2 - (bis B dec k).1 = 2 * (B / 2 ^ k) := by
    rw [interval_length_halves, mul_div_assoc]
  generalize hdef : bis B dec k = p at *
  obtain ⟨lo, hi⟩ := p
  rw [abs_le]
  constructor
  · linarith
  · linarith

end BisSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
