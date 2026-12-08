module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The sweep fuel bound (round 57): abstract core

Research draft `round57-explicit-sweep-bounds`,
Lemma 57.1 (the two fuel bounds), Lemma 57.2 (the end-of-sweep decomposition) and Theorem 57.3 (i)-(ii)
(best-sweep selection with an explicit `K`), in an abstract form.

Round 57 analyses a clipped Gauss-Seidel sweep. Every coordinate update in sweep `k` moves coordinate
`j` by some `ξ_j^{(k)}`, and every such move lowers a nonnegative potential `V` by at least
`|ξ_j^{(k)}| * (R' - binf) / Λ`; the potential starts at `V₀` and never goes below zero. Summing over
all the moves of a run therefore gives the *fuel* bound: the total movement of the whole run is at
most `T := Λ V₀ / (R' - binf)`, whatever the run does.

**The fuel price counted here is `ρ_b`, half of the paper's `2ρ_b`, so the formal `K` is twice the paper's `K`.**
Lemma 57.1 of the draft gives the per-step decrease `≥ [(2 - G_jj/Λ)|ξ|² + 2ρ_b|ξ|]/Λ ≥ 2ρ_b|ξ|/Λ`, i.e. each unit of
movement is paid at the price `2ρ_b/Λ`. The field `hfuel` below charges only `(R' - binf)/Λ = ρ_b/Λ`, half of that price.
The weakening is deliberate — an easier hypothesis, so every statement below is implied by the draft's Lemma 57.1 — but it
has a price in the constants: the fuel cap here is `Λ V₀/(R' - binf)`, which is **twice** the draft's
`T = Λ V₀/(2(R' - binf))`, and the `K` of `fuel_bound` is accordingly **twice** the `K` of the draft's Theorem 57.3 (ii)
(`K ≥ (1 + Λ_off/Λ) T/margin` with this `T`). No numerical claim is made in this file, so the factor `2` costs nothing
here; it is written down so that the formal `K` is not read as the paper's `K`. Writing `s_k := Σ_j |ξ_j^{(k)}|` for the total
movement of sweep `k` and picking, among the first `K` sweeps, one with the smallest `s_k`, one gets
`s_{k*} ≤ T / K`; and since a sweep that ends with residual `f` obeys
`|f_j| ≤ B + (1 + Λ_off / Λ) * s_k`, the best sweep ends with every residual at most `B + margin` as
soon as `K ≥ (1 + Λ_off / Λ) * T / margin`.

A `FuelMachine m` records exactly the data this argument uses and nothing else: the curvature
`Λ > 0`, the band `R' - binf > 0`, the potential budget `V₀ ≥ 0`, and the magnitudes
`mag k j = |ξ_j^{(k)}|` of the moves, which are nonnegative and whose total potential cost
`Σ_k Σ_j mag k j * (R' - binf) / Λ` cannot exceed `V₀`.

Proved here:

* `FuelMachine.sweepMag` — the per-sweep total movement `s_k`;
* `FuelMachine.total_fuel` — `Σ_{k<K} s_k ≤ T`, i.e. all the fuel there is;
* `FuelMachine.exists_small_sweep` — among `K ≥ 1` sweeps one has `s_k ≤ T / K` (pigeonhole);
* `FuelMachine.residual_at_best_sweep` — the end-of-sweep residual bound `|f_j| ≤ B + (1 + Λ_off/Λ) s_k`
  in the form the selection step needs;
* `FuelMachine.fuel_bound` — the abstract Theorem 57.3 (i)-(ii): if `K ≥ (1 + Λ_off/Λ) T / margin`,
  then some sweep among the first `K` ends with every residual at most `B + margin`.

The residual hypothesis `hf` of `residual_at_best_sweep` and `fuel_bound` charges the move at `j`
itself and *all* the moves of the same sweep as drift. Lemma 57.2 charges only the moves after `j`,
those being the ones that move the point after `j`'s own update. The replacement is deliberate and
conservative: `Σ_{l>j} |ξ_l| ≤ Σ_l |ξ_l| = s_k` uses nothing but nonnegativity, so the round-57 bound
implies the one proved here, and the weaker hypothesis keeps the abstract statement free of any
ordering of the coordinates.

Not covered: the quadratic energy identity behind the per-step decrease, the clipping map
`ξ_j = sign(Φ̂_j) (|Φ̂_j| - R')₊` and the sign argument `sign ξ_j = sign f_j`, the concrete values of
`Λ_off`, `B` and `margin` (hence the `ε⁻⁴` count of device preparations), and the certificate rule R1.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- Abstract core of the round-57 fuel bound: a learner that makes moves of magnitudes `|ξ|`, each
paid for by a decrease of a nonnegative potential.

`m` is the number of coordinates, `Λ` the curvature (`G_jj ≤ Λ`), `R'` the band edge, `binf` the bias
bound (the band `R' - binf > 0` lies above the bias), `V₀` the initial potential, and
`mag k j = |ξ_j^{(k)}|` the magnitude of the move at coordinate `j` in sweep `k`.

The bias bound is called `binf` and not `b∞`: `∞` is a notation token in Lean and cannot occur
inside an identifier, so the mathematically natural name is not available.

`hfuel` is the fuel bookkeeping: each move of magnitude `mag k j` costs at least
`mag k j * (R' - binf) / Λ` of potential, and the potential is nonnegative and starts at `V₀`, so the
total cost over any prefix of sweeps cannot exceed `V₀`. The price charged here is `ρ_b = R' - binf`, half of the paper's
`2ρ_b` (see the module note on the factor `2`: the formal `K` is twice the paper's `K`). -/
structure FuelMachine (m : ℕ) where
  Λ : ℝ
  R' : ℝ
  binf : ℝ
  V₀ : ℝ
  hΛ : 0 < Λ
  hgap : 0 < R' - binf          -- the band lies above the bias
  hV : 0 ≤ V₀
  -- moves indexed by sweep `k` and position `j < m`; magnitude only
  mag : ℕ → ℕ → ℝ
  hmagnonneg : ∀ k j, 0 ≤ mag k j
  -- each move costs at least `mag · (R' − binf) / Λ` of potential, and the total potential spent
  -- cannot exceed V₀ (the potential is nonnegative and starts at V₀)
  hfuel : ∀ K : ℕ,
    (∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m, mag k j * (R' - binf) / Λ) ≤ V₀

namespace FuelMachine

variable {m : ℕ} (h : FuelMachine m)

/-- Per-sweep total movement `s_k = Σ_j |ξ_j^{(k)}|`. -/
def sweepMag (k : ℕ) : ℝ := ∑ j ∈ Finset.range m, h.mag k j

/-- Total fuel: the movements summed over the first `K` sweeps are at most
`T := Λ V₀ / (R' - binf)`.

`hfuel` prices each move `mag k j` at `mag k j * (R' - binf) / Λ`, so dividing the whole bookkeeping by
the positive factor `(R' - binf) / Λ` bounds the movements themselves. -/
lemma total_fuel (K : ℕ) :
    (∑ k ∈ Finset.range K, h.sweepMag k) ≤ h.Λ * h.V₀ / (h.R' - h.binf) := by
  have hΛ : 0 < h.Λ := h.hΛ
  have hρ : 0 < h.R' - h.binf := h.hgap
  have hscale : 0 ≤ h.Λ / (h.R' - h.binf) := div_nonneg hΛ.le hρ.le
  have hkey : (∑ k ∈ Finset.range K, h.sweepMag k)
      = (∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m, h.mag k j * (h.R' - h.binf) / h.Λ)
        * (h.Λ / (h.R' - h.binf)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_mul]
    unfold sweepMag
    refine Finset.sum_congr rfl ?_
    intro j _
    field_simp
  rw [hkey]
  calc (∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m, h.mag k j * (h.R' - h.binf) / h.Λ)
        * (h.Λ / (h.R' - h.binf))
      ≤ h.V₀ * (h.Λ / (h.R' - h.binf)) := mul_le_mul_of_nonneg_right (h.hfuel K) hscale
    _ = h.Λ * h.V₀ / (h.R' - h.binf) := by
        field_simp

/-- Among the first `K ≥ 1` sweeps some sweep has total movement at most `T / K` (pigeonhole). -/
lemma exists_small_sweep {K : ℕ} (hK : 0 < K) :
    ∃ k < K, h.sweepMag k ≤ h.Λ * h.V₀ / ((h.R' - h.binf) * K) := by
  by_contra hcon
  push Not at hcon
  have hρ : 0 < h.R' - h.binf := h.hgap
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hcK : (K : ℝ) * (h.Λ * h.V₀ / ((h.R' - h.binf) * K)) = h.Λ * h.V₀ / (h.R' - h.binf) := by
    field_simp
  have hlt : (∑ k ∈ Finset.range K, h.Λ * h.V₀ / ((h.R' - h.binf) * K))
      < ∑ k ∈ Finset.range K, h.sweepMag k := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro k hk
      exact le_of_lt (hcon k (Finset.mem_range.mp hk))
    · exact ⟨0, Finset.mem_range.mpr hK, hcon 0 hK⟩
  have hconst : (∑ k ∈ Finset.range K, h.Λ * h.V₀ / ((h.R' - h.binf) * K))
      = h.Λ * h.V₀ / (h.R' - h.binf) := by
    rw [Finset.sum_const, Finset.card_range]
    simpa using hcK
  have hle := h.total_fuel K
  linarith

set_option linter.unusedVariables false in
/-- Sweep-end residual: coordinate `j` after its own update is within `B` plus its own movement, and
the later movements of the sweep drift it by at most `(Λ_off/Λ) · (sum of later movements)`.

The hypothesis `hf` charges *all* the movements of the sweep as drift, not only the ones after `j`;
see the module docstring. This is a deliberate, conservative simplification, valid because the
magnitudes are nonnegative.

The hypothesis `0 ≤ Λ_off` is part of the interface — it is the sign of the coupling in the intended
application — but the proof below does not use it. -/
@[nolint unusedArguments]
lemma residual_at_best_sweep {Λ_off B : ℝ} (hΛoff : 0 ≤ Λ_off)
    {k : ℕ} {f : ℕ → ℝ}   -- f j = true residual of coordinate j at the end of sweep k
    (hf : ∀ j < m, |f j| ≤ B + h.mag k j + (Λ_off / h.Λ) * ∑ l ∈ Finset.range m, h.mag k l) :
    ∀ j < m, |f j| ≤ B + (1 + Λ_off / h.Λ) * h.sweepMag k := by
  intro j hj
  have hle : h.mag k j ≤ ∑ l ∈ Finset.range m, h.mag k l :=
    Finset.single_le_sum (fun l (_ : l ∈ Finset.range m) => h.hmagnonneg k l)
      (Finset.mem_range.mpr hj)
  have h1 := hf j hj
  have h2 : B + h.mag k j + (Λ_off / h.Λ) * ∑ l ∈ Finset.range m, h.mag k l
      ≤ B + (1 + Λ_off / h.Λ) * h.sweepMag k := by
    unfold sweepMag
    have hS : (1 + Λ_off / h.Λ) * (∑ l ∈ Finset.range m, h.mag k l)
        = (∑ l ∈ Finset.range m, h.mag k l)
          + (Λ_off / h.Λ) * (∑ l ∈ Finset.range m, h.mag k l) := by ring
    linarith
  linarith

/-- Main abstract statement (Theorem 57.3 (i)-(ii)): after
`K ≥ (1 + Λ_off/Λ) T / margin` sweeps, the best of the first `K` sweeps ends with every residual at
most `B + margin`. -/
lemma fuel_bound {Λ_off B margin : ℝ} (hΛoff : 0 ≤ Λ_off) (hmargin : 0 < margin)
    {K : ℕ} (hK : 0 < K)
    (hKe : (1 + Λ_off / h.Λ) * (h.Λ * h.V₀ / (h.R' - h.binf)) / margin ≤ K)
    {f : ℕ → ℕ → ℝ}   -- f k j
    (hf : ∀ k < K, ∀ j < m, |f k j| ≤ B + h.mag k j + (Λ_off / h.Λ) * h.sweepMag k) :
    ∃ k < K, ∀ j < m, |f k j| ≤ B + margin := by
  obtain ⟨k, hkK, hk⟩ := h.exists_small_sweep hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hfac : 0 ≤ 1 + Λ_off / h.Λ := by
    have h0 : 0 ≤ Λ_off / h.Λ := div_nonneg hΛoff h.hΛ.le
    linarith
  have hTK : h.sweepMag k ≤ (h.Λ * h.V₀ / (h.R' - h.binf)) / (K : ℝ) := by
    have heq : (h.Λ * h.V₀ / (h.R' - h.binf)) / (K : ℝ)
        = h.Λ * h.V₀ / ((h.R' - h.binf) * (K : ℝ)) := by
      field_simp
    rw [heq]
    exact hk
  have hmain : (1 + Λ_off / h.Λ) * h.sweepMag k ≤ margin := by
    have h1 : (1 + Λ_off / h.Λ) * h.sweepMag k
        ≤ (1 + Λ_off / h.Λ) * ((h.Λ * h.V₀ / (h.R' - h.binf)) / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hTK hfac
    have h2 : (1 + Λ_off / h.Λ) * ((h.Λ * h.V₀ / (h.R' - h.binf)) / (K : ℝ)) ≤ margin := by
      have hKe' := hKe
      rw [div_le_iff₀ hmargin] at hKe'
      rw [← mul_div_assoc, div_le_iff₀ hKpos]
      linarith
    linarith
  refine ⟨k, hkK, ?_⟩
  have hres := h.residual_at_best_sweep hΛoff (k := k) (f := f k) (fun j hj => hf k hkK j hj)
  intro j hj
  have := hres j hj
  linarith

end FuelMachine

end QuantumMachineLearning.QuantumBoltzmannTraining
