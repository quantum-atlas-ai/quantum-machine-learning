module

public import QuantumMachineLearning.QuantumParameterGeneration.ShotComplexity
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
/-! G5: the empirical-frequency estimator and the per-output write model.

Round 1 counted records (`ShotComplexity`) without any estimator, law or
error. This module adds the missing pieces for the uniform law, as a
deterministic statement about every realized record — no probability is
taken over records here:

* `empFreq shots` is the empirical-frequency estimate of the uniform law
  on `Fin M` from the record `shots : Fin T → Fin M` (`T > 0`).
* `l1_error_unobserved_lower`: every unobserved coordinate contributes its
  full mass `1/M` to the ℓ₁ error, so the error is at least
  `#unobserved / M`.
* `l1_error_ge_sub_div`: combining with `card_unobserved_ge`, the error is
  at least `(M - T)/M` — at `T ≪ M` the uniform estimate errs by nearly
  the whole mass.
* `l1_error_zero_shots`: the `T = 0` convention of the G5 contract — the
  estimate is the zero vector and the error is exactly `1`.
* `write_cost_lower_bound`: in the explicit per-output write model, a write
  sequence materializing all `M` coordinates has length at least `M` — an
  `Ω(M)` materialization cost for `M` emitted parameters.

Scope caveats (per G5): the lower bounds hold for the empirical-frequency
estimator under the uniform law; they are not claimed for estimators with
priors or structure, full coverage is not asserted necessary for every
estimator, and per-shot circuit preparation, mapper evaluation and output
precision costs are counted outside this module. The source's
`Õ(M/ε)` sampling budget concerns a different error scale and estimator
mechanism and is not presumed to be a universal lower bound here. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

/-- Empirical-frequency estimate of the uniform law on `Fin M` from a
record of length `T` (requires `T > 0` to normalize). -/
noncomputable def empFreq {M : ℕ} [DecidableEq (Fin M)] {T : ℕ}
    (shots : Fin T → Fin M) : Fin M → ℝ :=
  fun i => ((Finset.univ.filter fun t => shots t = i).card : ℝ) / T

/-- Every unobserved coordinate contributes its full mass `1/M` to the ℓ₁
error of the empirical-frequency estimate against the uniform law.
The hypothesis `_hT : 0 < T` keeps the estimator interpretation of
`empFreq` (normalization by a positive record length); the inequality as
stated also holds under Lean's division convention when `T = 0`. -/
theorem l1_error_unobserved_lower {M T : ℕ} [DecidableEq (Fin M)]
    (hM : 0 < M) (_hT : 0 < T) (shots : Fin T → Fin M) :
    ((Finset.univ.image shots)ᶜ.card : ℝ) / M ≤
      ∑ i, |empFreq shots i - 1 / M| := by
  have hzero : ∀ i ∈ (Finset.univ.image shots)ᶜ, empFreq shots i = 0 := by
    intro i hi
    have hinot : i ∉ Finset.univ.image shots := Finset.mem_compl.mp hi
    unfold empFreq
    have hfilter : (Finset.univ.filter fun t => shots t = i) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun t ht => ?_
      exact fun h => hinot (Finset.mem_image.mpr ⟨t, ht, h⟩)
    rw [hfilter, Finset.card_empty]
    simp
  have hcomplsum : ∑ i ∈ (Finset.univ.image shots)ᶜ,
      |empFreq shots i - 1 / M| =
      ((Finset.univ.image shots)ᶜ.card : ℝ) / M := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [hzero i hi, zero_sub, abs_neg, abs_of_nonneg (by positivity)]]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hsplit : (Finset.univ.image shots) ∪ (Finset.univ.image shots)ᶜ =
      (Finset.univ : Finset (Fin M)) := Finset.union_compl _
  have hdisj : Disjoint ((Finset.univ.image shots))
      ((Finset.univ.image shots)ᶜ) :=
    Finset.disjoint_left.mpr fun _ ha hb => Finset.mem_compl.mp hb ha
  calc ((Finset.univ.image shots)ᶜ.card : ℝ) / M =
        ∑ i ∈ (Finset.univ.image shots)ᶜ, |empFreq shots i - 1 / M| :=
      hcomplsum.symm
    _ ≤ ∑ i ∈ (Finset.univ.image shots), |empFreq shots i - 1 / M| +
        ∑ i ∈ (Finset.univ.image shots)ᶜ, |empFreq shots i - 1 / M| :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ i, |empFreq shots i - 1 / M| := by
        rw [← hsplit, Finset.sum_union hdisj]

/-- Uniform-law ℓ₁ error lower bound in terms of the record length: the
empirical-frequency estimate errs by at least `(M - T)/M` (deterministically
for every record). -/
theorem l1_error_ge_sub_div {M T : ℕ} [DecidableEq (Fin M)]
    (hM : 0 < M) (hT : 0 < T) (shots : Fin T → Fin M) :
    ((M - T : ℕ) : ℝ) / M ≤ ∑ i, |empFreq shots i - 1 / M| := by
  have h1 : (M - T : ℕ) ≤ (Finset.univ.image shots)ᶜ.card := by
    have hc := card_unobserved_ge M T shots
    have hob := observed_le_shots T shots
    omega
  calc ((M - T : ℕ) : ℝ) / M ≤ ((Finset.univ.image shots)ᶜ.card : ℝ) / M := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    _ ≤ ∑ i, |empFreq shots i - 1 / M| := l1_error_unobserved_lower hM hT shots

/-- G5 `T = 0` convention: with no records the estimate is the zero vector
and the ℓ₁ error against the uniform law is exactly `1` (maximal). -/
theorem l1_error_zero_shots (M : ℕ) (hM : 0 < M) :
    ∑ _i : Fin M, |(0 : ℝ) - 1 / M| = 1 := by
  have h : ∀ _i : Fin M, |(0 : ℝ) - 1 / M| = 1 / M := fun _ => by
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Explicit per-output write model: a write sequence `w` materializing
every coordinate of `Fin M` (each written at least once) has length at
least `M`. Materializing `M` parameters therefore costs `Ω(M)` writes. -/
theorem write_cost_lower_bound {M k : ℕ} (w : Fin k → Fin M)
    (hcover : ∀ i : Fin M, ∃ t : Fin k, w t = i) : M ≤ k := by
  by_cases hM : M = 0
  · omega
  · have hpos : 0 < M := Nat.pos_of_ne_zero hM
    haveI : NeZero M := ⟨ne_of_gt hpos⟩
    by_contra hcon
    have hlt : k < M := by omega
    obtain ⟨i, hi⟩ := exists_unobserved k w (by simpa using hlt)
    obtain ⟨t, ht⟩ := hcover i
    exact hi t ht

end Qatlib.QuantumParameterGeneration
