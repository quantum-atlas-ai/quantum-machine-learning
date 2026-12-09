module

public import QuantumMachineLearning.QuantumParameterGeneration.Sampling
/-! Round 3, Theorem A (G5 statistical risk layer): the ℓ₁ risk of the
empirical-frequency estimator under the uniform law.

The frontier review of the round-2 absorb noted that the coupon events
(unobserved coordinates) are not the estimation risk. This module bounds
the actual risk of the declared estimator class:

* `countAt` / `expRecord`: the count of an outcome in a record, and
  expectation as a finite sum over the uniform record space (the same
  law `Sampling.recordProb` anchors to `PMF.uniformOfFintype`).
* `card_eq_at` / `card_eq_at_two`: pointwise cardinalities — the records
  fixing one (two) outcome(s) at given positions number `M^(T-1)`
  (`M^(T-2)`).
* `sum_countAt` / `sum_countAt_sq`: first and second moments by double
  counting.
* `exp_sq_dev_eq`: the per-coordinate squared deviation
  `E[(p̂_i - 1/M)^2] = (M-1)/(M^2 T)`.
* `exp_l1_le`: **the expected ℓ₁ error is at most `√((M-1) / T)`**
  (Cauchy–Schwarz `E|X| ≤ √E[X²]` per coordinate, then the triangle
  inequality), so constant ℓ₁ accuracy needs only `T = Θ(M)` — separated
  from the coupon scale `Θ(M log M)` of round 2.
* `recordProb_le_of_exp`: Markov's inequality for the finite record law.
* `prob_l1_gt_le`: the high-probability form
  `P[ℓ₁ > ε] ≤ √((M-1)/T) / ε`.

Not claimed: the matching `Ω(M/ε²)` lower bound (anti-concentration),
and any concentration sharper than Markov. The source's `Õ(M/ε)` budget
is per-coordinate error and is not conflated with the ℓ₁ scale. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section Moments

variable (M T : ℕ)

/-- Count of outcome `i` in record `f`. -/
def countAt (f : Fin T → Fin M) (i : Fin M) : ℕ :=
  (Finset.univ.filter fun t => f t = i).card

/-- Expectation over the uniform record space — the finite-sum form of
the law carried by `recordProb` (`PMF.uniformOfFintype` on
`Fin T → Fin M`). -/
noncomputable def expRecord (X : (Fin T → Fin M) → ℝ) : ℝ :=
  (∑ f, X f) / (M : ℝ) ^ T

/-- Pointwise cardinality: records with a fixed value at one position. -/
theorem card_eq_at (i : Fin M) (t₀ : Fin T) :
    Fintype.card {f : Fin T → Fin M // f t₀ = i} = M ^ (T - 1) := by
  classical
  have h1 : ∀ f : Fin T → Fin M,
      (f t₀ = i) ↔ ∀ j : Fin T, (if j = t₀ then f j = i else True) := by
    intro f
    constructor
    · intro h j
      by_cases hj : j = t₀
      · rw [← hj] at h
        rw [if_pos hj]
        exact h
      · rw [if_neg hj]
        exact trivial
    · intro h
      have h2 := h t₀
      rw [if_pos rfl] at h2
      exact h2
  have hcard : ∀ j : Fin T,
      Fintype.card {x : Fin M // (if j = t₀ then x = i else True)}
        = if j = t₀ then 1 else M := by
    intro j
    by_cases hj : j = t₀
    · rw [if_pos hj]
      have e : {x : Fin M // (if j = t₀ then x = i else True)} ≃ {x : Fin M // x = i} :=
        Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e, Fintype.card_subtype_eq]
    · rw [if_neg hj]
      have e : {x : Fin M // (if j = t₀ then x = i else True)} ≃ {x : Fin M // True} :=
        Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e,
        Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
      simp
  have hne_mem : ∀ j ∈ Finset.univ.erase t₀, (if j = t₀ then (1 : ℕ) else M) = M := by
    intro j hj
    have hne : j ≠ t₀ := (Finset.mem_erase.mp hj).1
    rw [if_neg hne]
  calc Fintype.card {f : Fin T → Fin M // f t₀ = i}
      = Fintype.card {f : Fin T → Fin M // ∀ j, (if j = t₀ then f j = i else True)} :=
        Fintype.card_congr
          (Equiv.subtypeEquivProp (funext fun f => propext (h1 f)))
    _ = Fintype.card (∀ j, {x : Fin M // (if j = t₀ then x = i else True)}) :=
        Fintype.card_congr
          (Equiv.subtypePiEquivPi (β := fun _ => Fin M)
            (p := fun (_ : Fin T) (x : Fin M) => if _ = t₀ then x = i else True))
    _ = ∏ j, Fintype.card {x : Fin M // (if j = t₀ then x = i else True)} :=
        Fintype.card_pi
    _ = ∏ j, (if j = t₀ then (1 : ℕ) else M) := Finset.prod_congr rfl fun j _ => hcard j
    _ = M ^ (T - 1) := by
        rw [show (Finset.univ : Finset (Fin T)) = insert t₀ (Finset.univ.erase t₀) by
            rw [Finset.insert_erase (Finset.mem_univ t₀)],
            Finset.prod_insert (Finset.notMem_erase t₀ Finset.univ), if_pos rfl,
            Finset.prod_congr rfl hne_mem, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin]
        exact one_mul _

/-- Pointwise cardinality: records with fixed values at two distinct
positions. -/
theorem card_eq_at_two (i : Fin M) {t₀ t₁ : Fin T} (hne : t₀ ≠ t₁) :
    Fintype.card {f : Fin T → Fin M // f t₀ = i ∧ f t₁ = i} = M ^ (T - 2) := by
  classical
  have h1 : ∀ f : Fin T → Fin M,
      (f t₀ = i ∧ f t₁ = i) ↔ ∀ j : Fin T,
        (if j = t₀ ∨ j = t₁ then f j = i else True) := by
    intro f
    constructor
    · rintro ⟨h0, h1'⟩ j
      by_cases hj : j = t₀ ∨ j = t₁
      · rw [if_pos hj]
        rcases hj with h | h
        · rw [h, h0]
        · rw [h, h1']
      · rw [if_neg hj]
        exact trivial
    · intro h
      have e0 := h t₀
      have e1 := h t₁
      simp only [reduceIte, or_true] at e0 e1
      exact ⟨e0, e1⟩
  have hcard : ∀ j : Fin T,
      Fintype.card {x : Fin M // (if j = t₀ ∨ j = t₁ then x = i else True)}
        = if j = t₀ ∨ j = t₁ then 1 else M := by
    intro j
    by_cases hj : j = t₀ ∨ j = t₁
    · rw [if_pos hj]
      have e : {x : Fin M // (if j = t₀ ∨ j = t₁ then x = i else True)} ≃ {x : Fin M // x = i} :=
        Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e, Fintype.card_subtype_eq]
    · rw [if_neg hj]
      have e : {x : Fin M // (if j = t₀ ∨ j = t₁ then x = i else True)} ≃ {x : Fin M // True} :=
        Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e,
        Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
      simp
  have h2T : 2 ≤ T := by
    have hv : t₀.val ≠ t₁.val := fun h => hne (Fin.ext h)
    have h0 := t₀.isLt
    have h1' := t₁.isLt
    omega
  have hmem : t₁ ∈ Finset.univ.erase t₀ := by
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hne, Finset.mem_univ t₁⟩
  have hne_mem : ∀ j ∈ (Finset.univ.erase t₀).erase t₁,
      (if j = t₀ ∨ j = t₁ then (1 : ℕ) else M) = M := by
    intro j hj
    have hj₂ : j ≠ t₁ := (Finset.mem_erase.mp hj).1
    have hj₁ : j ∈ Finset.univ.erase t₀ := Finset.mem_of_mem_erase hj
    have hne1 : j ≠ t₀ := (Finset.mem_erase.mp hj₁).1
    have hnot : ¬(j = t₀ ∨ j = t₁) := by
      rintro (h | h)
      · exact hne1 h
      · exact hj₂ h
    rw [if_neg hnot]
  calc Fintype.card {f : Fin T → Fin M // f t₀ = i ∧ f t₁ = i}
      = Fintype.card {f : Fin T → Fin M //
          ∀ j, (if j = t₀ ∨ j = t₁ then f j = i else True)} :=
        Fintype.card_congr
          (Equiv.subtypeEquivProp (funext fun f => propext (h1 f)))
    _ = Fintype.card (∀ j, {x : Fin M // (if j = t₀ ∨ j = t₁ then x = i else True)}) :=
        Fintype.card_congr
          (Equiv.subtypePiEquivPi (β := fun _ => Fin M)
            (p := fun (_ : Fin T) (x : Fin M) => if _ = t₀ ∨ _ = t₁ then x = i else True))
    _ = ∏ j, Fintype.card {x : Fin M // (if j = t₀ ∨ j = t₁ then x = i else True)} :=
        Fintype.card_pi
    _ = ∏ j, (if j = t₀ ∨ j = t₁ then (1 : ℕ) else M) :=
        Finset.prod_congr rfl fun j _ => hcard j
    _ = M ^ (T - 2) := by
        have hpart : (Finset.univ : Finset (Fin T))
            = insert t₀ (insert t₁ ((Finset.univ.erase t₀).erase t₁)) := by
          rw [Finset.insert_erase hmem, Finset.insert_erase (Finset.mem_univ t₀)]
        have hnt0 : t₀ ∉ insert t₁ ((Finset.univ.erase t₀).erase t₁) := by
          intro hc
          rcases Finset.mem_insert.mp hc with h | h
          · exact hne h
          · exact absurd rfl ((Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1)
        have hnt1 : t₁ ∉ (Finset.univ.erase t₀).erase t₁ :=
          Finset.notMem_erase t₁ _
        rw [hpart, Finset.prod_insert hnt0, Finset.prod_insert hnt1,
          if_pos (Or.inl rfl), if_pos (Or.inr rfl), one_mul, one_mul,
          Finset.prod_congr rfl hne_mem, Finset.prod_const,
          Finset.card_erase_of_mem hmem,
          Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin,
          show T - 1 - 1 = T - 2 by omega]

/-- The count is an indicator sum. -/
theorem countAt_eq_sum (f : Fin T → Fin M) (i : Fin M) :
    (countAt M T f i : ℝ) = ∑ t, (if f t = i then (1 : ℝ) else 0) := by
  classical
  unfold countAt
  rw [show ((Finset.univ.filter fun t => f t = i).card : ℝ)
        = ∑ t ∈ Finset.univ.filter (fun t => f t = i), (1 : ℝ) from by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one],
    Finset.sum_filter]


/-- Filter-cardinality to subtype-cardinality bridge (same idiom as the
round-2 module). -/
theorem card_filter_eq_subtype {p : (Fin T → Fin M) → Prop} [DecidablePred p] :
    (Finset.univ.filter p).card = Fintype.card {f : Fin T → Fin M // p f} :=
  (Fintype.card_of_subtype _ (fun f => by simp [Finset.mem_filter, Finset.mem_univ])).symm

/-- First moment by double counting. -/
theorem sum_countAt (i : Fin M) :
    ∑ f, (countAt M T f i : ℝ) = (T : ℝ) * (M : ℝ) ^ (T - 1) := by
  classical
  rw [Finset.sum_congr rfl (fun f _ => countAt_eq_sum M T f i), Finset.sum_comm]
  have hInner : ∀ t : Fin T, ∑ f : Fin T → Fin M,
      (if f t = i then (1 : ℝ) else 0) = (M : ℝ) ^ (T - 1) := by
    intro t
    rw [show (∑ f : Fin T → Fin M, (if f t = i then (1 : ℝ) else 0))
          = ((Finset.univ.filter (fun f : Fin T → Fin M => f t = i)).card : ℝ) from by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one],
      card_filter_eq_subtype, card_eq_at M T i t, Nat.cast_pow]
  rw [Finset.sum_congr rfl (fun t _ => hInner t), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

/-- Second moment by double counting. -/
theorem sum_countAt_sq (i : Fin M) :
    ∑ f, (countAt M T f i : ℝ) ^ 2
      = (T : ℝ) * (M : ℝ) ^ (T - 1) + (T : ℝ) * ((T - 1) : ℝ) * (M : ℝ) ^ (T - 2) := by
  classical
  have hstep : ∀ f : Fin T → Fin M,
      (countAt M T f i : ℝ) ^ 2
        = ∑ t, ∑ s, (if f t = i then (1 : ℝ) else 0) * (if f s = i then (1 : ℝ) else 0) := by
    intro f
    rw [countAt_eq_sum M T f i, pow_two, Finset.sum_mul_sum]
  have hprod : ∀ (f : Fin T → Fin M) (t : Fin T) (s : Fin T),
      (if f t = i then (1 : ℝ) else 0) * (if f s = i then (1 : ℝ) else 0)
        = if f t = i ∧ f s = i then (1 : ℝ) else 0 := by
    intro f t s
    by_cases h1 : f t = i <;> by_cases h2 : f s = i <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun f _ => hstep f),
    Finset.sum_congr rfl (fun f _ =>
      Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => hprod f t s))),
    Finset.sum_comm, Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
  have hInner : ∀ t s : Fin T, ∑ f : Fin T → Fin M,
      (if f t = i ∧ f s = i then (1 : ℝ) else 0)
        = if t = s then (M : ℝ) ^ (T - 1) else (M : ℝ) ^ (T - 2) := by
    intro t s
    rw [show (∑ f : Fin T → Fin M, (if f t = i ∧ f s = i then (1 : ℝ) else 0))
          = ((Finset.univ.filter (fun f : Fin T → Fin M => f t = i ∧ f s = i)).card : ℝ) from by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
    by_cases hts : t = s
    · subst hts
      simp only [and_self, if_true]
      rw [card_filter_eq_subtype, card_eq_at M T i t, Nat.cast_pow]
    · rw [card_filter_eq_subtype, card_eq_at_two M T i hts, if_neg hts, Nat.cast_pow]
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => hInner t s))]
  have hrow : ∀ t : Fin T,
      ∑ s, (if t = s then (M : ℝ) ^ (T - 1) else (M : ℝ) ^ (T - 2))
        = (M : ℝ) ^ (T - 1) + ((T - 1) : ℕ) * (M : ℝ) ^ (T - 2) := by
    intro t
    have hne_mem : ∀ s ∈ Finset.univ.erase t, (if t = s then (M : ℝ) ^ (T - 1) else (M : ℝ) ^ (T - 2))
        = (M : ℝ) ^ (T - 2) := by
      intro s hs
      rw [if_neg (Ne.symm (Finset.mem_erase.mp hs).1)]
    rw [show (Finset.univ : Finset (Fin T)) = insert t (Finset.univ.erase t) from
        (Finset.insert_erase (Finset.mem_univ t)).symm,
      Finset.sum_insert (Finset.notMem_erase t Finset.univ), if_pos rfl,
      Finset.sum_congr rfl hne_mem, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun t _ => hrow t), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos T with h0 | h1
  · subst h0
    norm_num
  · have hc : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by simpa using Nat.cast_sub h1
    rw [hc]
    ring

/-- Cauchy–Schwarz for the uniform record space, self-contained form:
`(∑ X)² ≤ N · ∑ X²`. -/
theorem sum_sq_card_le (X : (Fin T → Fin M) → ℝ) :
    (∑ f, X f) ^ 2
      ≤ ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * ∑ f, X f * X f := by
  have h2 : ∀ f g : Fin T → Fin M,
      X f * X g ≤ (X f * X f + X g * X g) / 2 := by
    intro f g
    have hsq : 0 ≤ (X f - X g) ^ 2 := sq_nonneg _
    nlinarith [hsq]
  have hsplit : ∑ f, ∑ g, (X f * X f + X g * X g) / 2
      = ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * ∑ f, X f * X f := by
    have e1 : ∀ f : Fin T → Fin M, ∑ g, (X f * X f + X g * X g) / 2
        = (((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * (X f * X f)
            + ∑ g, X g * X g) / 2 := by
      intro f
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        show ∑ g, X f * X f = ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * (X f * X f) from by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
    rw [Finset.sum_congr rfl (fun f _ => e1 f), ← Finset.sum_div, Finset.sum_add_distrib,
      show ∑ f, ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * (X f * X f)
          = ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * ∑ f, X f * X f from by
        rw [Finset.mul_sum],
      show ∑ f, ∑ g, X g * X g
          = ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * ∑ f, X f * X f from by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
    ring
  calc (∑ f, X f) ^ 2 = (∑ f, X f) * (∑ f, X f) := by ring
    _ = ∑ f, ∑ g, X f * X g := Finset.sum_mul_sum _ _ _ _
    _ ≤ ∑ f, ∑ g, (X f * X f + X g * X g) / 2 :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => h2 f g
    _ = ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * ∑ f, X f * X f := hsplit
    _ = ((Fintype.card (Fin T → Fin M) : ℕ) : ℝ) * ∑ f, X f * X f := rfl

/-- Linearity helper for a factor of two (the `∑` binder needs the type
ascription in this Mathlib snapshot). -/
theorem sum_two_mul (g : (Fin T → Fin M) → ℝ) :
    ∑ f, 2 * g f = 2 * ∑ f, g f := by
  rw [Finset.sum_congr rfl (fun f _ => two_mul (g f)), Finset.sum_add_distrib, two_mul]

/-- Per-coordinate squared deviation: `E[(p̂_i - 1/M)^2] = (M-1)/(M^2 T)`. -/
theorem exp_sq_dev_eq [NeZero M] [NeZero T] (i : Fin M) :
    expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)
      = ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) := by
  classical
  have hMn : (0 : ℕ) < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hTn : (0 : ℕ) < T := Nat.pos_of_ne_zero (NeZero.ne T)
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMn
  have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTn
  have hp1 : (M : ℝ) ^ T = (M : ℝ) ^ (T - 1) * (M : ℝ) := by
    have hT1 : T = (T - 1) + 1 := (Nat.sub_add_cancel hTn).symm
    conv_lhs => rw [hT1]
    rw [pow_add, pow_one]
  have hpt : ∀ f : Fin T → Fin M,
      (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = (countAt M T f i : ℝ) ^ 2 / (T : ℝ) ^ 2
          - 2 * ((countAt M T f i : ℝ) / ((T : ℝ) * (M : ℝ)))
          + 1 / (M : ℝ) ^ 2 := by
    intro f
    field_simp
    ring
  have hsum : ∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
      = (∑ f, (countAt M T f i : ℝ) ^ 2) / (T : ℝ) ^ 2
        - 2 * ((∑ f, (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ)))
        + ((M : ℝ) ^ T) * (1 / (M : ℝ) ^ 2) := by
    have e2 : ∑ f, 2 * ((countAt M T f i : ℝ) / ((T : ℝ) * (M : ℝ)))
        = 2 * ((∑ f, (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ))) := by
      have hA : ∑ f, 2 * ((countAt M T f i : ℝ) / ((T : ℝ) * (M : ℝ)))
          = ∑ f, (2 * (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ)) :=
        Finset.sum_congr rfl fun f _ => by ring
      have hB : ∑ f, (2 * (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ))
          = (∑ f, 2 * (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ)) :=
        (Finset.sum_div (Finset.univ : Finset (Fin T → Fin M))
          (fun f => 2 * (countAt M T f i : ℝ)) ((T : ℝ) * (M : ℝ))).symm
      have hC : ∑ f, 2 * (countAt M T f i : ℝ)
          = 2 * ∑ f, (countAt M T f i : ℝ) :=
        sum_two_mul M T (fun f => (countAt M T f i : ℝ))
      have hD : (2 * ∑ f, (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ))
          = 2 * ((∑ f, (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ))) := by
        rw [mul_div_assoc']
      rw [hA, hB, hC, hD]
    have e3 : ∑ f : Fin T → Fin M, (1 : ℝ) / (M : ℝ) ^ 2
        = ((M : ℝ) ^ T) * (1 / (M : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_recordSpace, Nat.cast_pow]
    calc ∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = (∑ f, (countAt M T f i : ℝ) ^ 2 / (T : ℝ) ^ 2)
          - ∑ f, 2 * ((countAt M T f i : ℝ) / ((T : ℝ) * (M : ℝ)))
          + ∑ f, (1 : ℝ) / (M : ℝ) ^ 2 := by
          rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_add_distrib,
            Finset.sum_sub_distrib]
      _ = (∑ f, (countAt M T f i : ℝ) ^ 2) / (T : ℝ) ^ 2
          - 2 * ((∑ f, (countAt M T f i : ℝ)) / ((T : ℝ) * (M : ℝ)))
          + ((M : ℝ) ^ T) * (1 / (M : ℝ) ^ 2) := by
          rw [← Finset.sum_div, e2, e3]
  unfold expRecord
  rw [hsum, sum_countAt_sq M T i, sum_countAt M T i]
  rcases Nat.lt_or_ge 1 T with hlt | hge
  · have hp2 : (M : ℝ) ^ T = (M : ℝ) ^ (T - 2) * (M : ℝ) ^ 2 := by
      have hT2 : T = (T - 2) + 2 := by omega
      conv_lhs => rw [hT2]
      rw [pow_add, pow_two]
    have q1 : (M : ℝ) ^ (T - 1) = (M : ℝ) ^ T / (M : ℝ) := by
      rw [hp1]
      field_simp
    have q2 : (M : ℝ) ^ (T - 2) = (M : ℝ) ^ T / (M : ℝ) ^ 2 := by
      rw [hp2]
      field_simp
    have hcm : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : (1 : ℕ) ≤ M)
    rw [q1, q2, hcm]
    field_simp
    ring
  · have hT1 : T = 1 := by omega
    subst hT1
    have hcm : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : (1 : ℕ) ≤ M)
    rw [hcm]
    norm_num
    field_simp
    ring

/-- Expected ℓ₁ error of the empirical estimator: `≤ √((M-1) / T)`. -/
theorem exp_l1_le [NeZero M] [NeZero T] :
    expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
  have hlin : expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      = ∑ i, expRecord M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
    unfold expRecord
    rw [Finset.sum_comm, Finset.sum_div]
  have hv : 0 ≤ ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) := by positivity
  have hcs : ∀ i : Fin M,
      expRecord M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
        ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
    intro i
    have hnn : 0 ≤ expRecord M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
      unfold expRecord
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun f _ => abs_nonneg _
    have hkey : (expRecord M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)) ^ 2
        ≤ ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) := by
      rw [← exp_sq_dev_eq M T i]
      unfold expRecord
      have hCS := sum_sq_card_le M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      rw [card_recordSpace, Nat.cast_pow] at hCS
      have habs : ∑ f, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
            * |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
          = ∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun f _ => by
          rw [abs_mul_abs_self, pow_two]
      rw [habs] at hCS
      have hN : (0 : ℝ) < (M : ℝ) ^ T :=
        pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))) T
      have hN2 : (0 : ℝ) < ((M : ℝ) ^ T) ^ 2 := by nlinarith [hN]
      rw [div_pow, div_le_div_iff₀ hN2 hN]
      calc (∑ f, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) ^ 2 * (M : ℝ) ^ T
          ≤ ((M : ℝ) ^ T * ∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) * (M : ℝ) ^ T :=
            mul_le_mul_of_nonneg_right hCS (le_of_lt hN)
        _ = (∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) * ((M : ℝ) ^ T) ^ 2 := by ring
    have hsq : (0 : ℝ)
        ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := Real.sqrt_nonneg _
    nlinarith [hkey, Real.sq_sqrt hv, hnn, hsq]
  have hsplit : (M : ℝ) * Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)))
      = Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
    calc (M : ℝ) * Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)))
        = Real.sqrt ((M : ℝ) ^ 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
          rw [show Real.sqrt ((M : ℝ) ^ 2) = (M : ℝ) from
            Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (M : ℝ))]
      _ = Real.sqrt (((M : ℝ) ^ 2) * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)))) :=
          (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2) _).symm
      _ = Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
          rw [show ((M : ℝ) ^ 2) * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)))
              = ((M - 1 : ℕ) : ℝ) / (T : ℝ) from by
            have hMp : (M : ℝ) ≠ 0 := fun h =>
              (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))).ne' h
            field_simp]
  calc expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
        ) ≤ ∑ i, Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
        rw [hlin]
        exact Finset.sum_le_sum fun i _ => hcs i
    _ = (M : ℝ) * Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := hsplit

/-- Markov's inequality for the finite record law. -/
theorem recordProb_le_of_exp [NeZero M] {X : (Fin T → Fin M) → ℝ} (hX : ∀ f, 0 ≤ X f)
    {ε : ℝ} (hε : 0 < ε) :
    recordProb M T {f | ε < X f} ≤ expRecord M T X / ε := by
  classical
  have hPS : recordProb M T {f : Fin T → Fin M | ε < X f}
      = ((Finset.univ.filter (fun f => ε < X f)).card : ℕ) / (M : ℝ) ^ T := by
    letI : MeasurableSpace (Fin T → Fin M) := ⊤
    have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
        = (↑(Finset.univ.filter (fun f => ε < X f)) : Set (Fin T → Fin M)) := by
      ext f
      simp
    rw [hset]
    unfold recordProb
    have h1 :
        (PMF.uniformOfFintype' (Fin T → Fin M)).toMeasure
            (↑(Finset.univ.filter (fun f => ε < X f)) : Set (Fin T → Fin M)) =
          Fintype.card (Finset.univ.filter (fun f : Fin T → Fin M => ε < X f)) /
            Fintype.card (Fin T → Fin M) := by
      rw [PMF.toMeasure_apply_eq_toOuterMeasure,
        PMF.toOuterMeasure_uniformOfFintype'_apply]
      simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [h1, Fintype.card_coe, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      card_recordSpace, Nat.cast_pow]
  have hcount : ((Finset.univ.filter (fun f => ε < X f)).card : ℕ)
      ≤ (∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f) / ε := by
    have hcard : ((Finset.univ.filter (fun f => ε < X f)).card : ℕ)
        = ∑ f ∈ Finset.univ.filter (fun f => ε < X f), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    calc ∑ f ∈ Finset.univ.filter (fun f => ε < X f), (1 : ℝ)
        ≤ ∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f / ε := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hlt : ε < X f := by simpa using hf
          rw [le_div_iff₀ hε]
          linarith [hlt]
      _ = (∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f) / ε :=
          (Finset.sum_div (Finset.univ.filter (fun f => ε < X f)) X ε).symm
  have hexp : (∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f) / (M : ℝ) ^ T
      ≤ expRecord M T X := by
    have hsub : (∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f)
        ≤ (∑ f : Fin T → Fin M, X f) := by
      classical
      calc ∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f
          ≤ ∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f
            + ∑ f ∈ Finset.univ.filter (fun f => ¬(ε < X f)), X f := by
              have hnn : (0 : ℝ)
                  ≤ ∑ f ∈ Finset.univ.filter (fun f => ¬(ε < X f)), X f :=
                Finset.sum_nonneg fun f _ => hX f
              linarith
        _ = ∑ f : Fin T → Fin M, X f := by
              have hU : (Finset.univ.filter (fun f => ε < X f)
                  ∪ Finset.univ.filter (fun f => ¬(ε < X f))) = Finset.univ := by
                classical
                ext f
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                tauto
              rw [← Finset.sum_union
                (Finset.disjoint_filter_filter_not Finset.univ Finset.univ
                  (fun f => ε < X f)), hU]
    unfold expRecord
    exact div_le_div_of_nonneg_right hsub (by positivity)
  rw [hPS]
  calc ((Finset.univ.filter (fun f => ε < X f)).card : ℕ) / (M : ℝ) ^ T
      ≤ ((∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f) / ε) / (M : ℝ) ^ T :=
        div_le_div_of_nonneg_right hcount (by positivity)
    _ = ((∑ f ∈ Finset.univ.filter (fun f => ε < X f), X f) / (M : ℝ) ^ T) / ε := by ring
    _ ≤ expRecord M T X / ε :=
        div_le_div_of_nonneg_right hexp (le_of_lt hε)

/-- High-probability form: `P[ℓ₁ > ε] ≤ √((M-1)/T) / ε`. -/
theorem prob_l1_gt_le [NeZero M] [NeZero T] {ε : ℝ} (hε : 0 < ε) :
    recordProb M T {f | ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) / ε := by
  have hmono := recordProb_le_of_exp M T
    (X := fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
    (fun f => Finset.sum_nonneg fun i _ => abs_nonneg _) hε
  calc recordProb M T {f | ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) / ε :=
        hmono
    _ ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) / ε :=
        div_le_div_of_nonneg_right (exp_l1_le M T) (le_of_lt hε)

/-- Pointwise coupon lower bound (the G5 spec's estimator-class lower
bound, `T ≤ M` regime): every unobserved coordinate contributes exactly
`1/M`, and at most `T` of the `M` coordinates are observed by a record
of length `T`, so the ℓ₁ error of the empirical estimator is at least
`(M - T)/M` on *every* record. Complementary to the anti-concentration
lower bound `Anticoncentration.exp_l1_ge` (which needs `2 ≤ M ≤ T`):
together they pin `E[ℓ₁]` from below in both regimes. -/
theorem l1_unobserved_lower {M T : ℕ} [NeZero M] (hTM : T ≤ M)
    (f : Fin T → Fin M) :
    ((M - T : ℕ) : ℝ) / (M : ℝ)
      ≤ ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := by
  classical
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hterm : ∀ i : Fin M, countAt M T f i = 0 →
      |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| = 1 / (M : ℝ) := by
    intro i h0
    rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hM)]
  set U : Finset (Fin M) := Finset.univ.filter fun i => countAt M T f i = 0 with hU
  set O : Finset (Fin M) := Finset.univ.filter fun i => countAt M T f i ≠ 0 with hO
  have hsub : O ≤ Finset.univ.image f := by
    intro i hi
    simp only [hO, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnim
    simp only [Finset.mem_image, Finset.mem_univ, not_exists] at hnim
    have hz : countAt M T f i = 0 := by
      unfold countAt
      rw [Finset.card_eq_zero]
      apply Finset.ext
      intro t
      simp [hnim t]
    exact hi hz
  have hcardO : O.card ≤ T := by
    calc O.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = T := by simp
  have hUcard : ((M - T : ℕ) : ℝ) ≤ ((U.card : ℕ) : ℝ) := by
    have hdj : Disjoint U O := by
      apply Finset.disjoint_right.mpr
      intro i hiO hiU
      simp only [hU, hO, Finset.mem_filter, Finset.mem_univ, true_and] at hiO hiU
      exact hiO hiU
    have hunion : U ∪ O = Finset.univ := by
      ext i
      simp only [hU, hO, Finset.mem_union, Finset.mem_filter, Finset.mem_univ]
      by_cases h : countAt M T f i = 0 <;> simp [h]
    have hinter : U ∩ O = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdj
    have hsum := Finset.card_union_add_card_inter U O
    rw [hinter, Finset.card_empty, add_zero] at hsum
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    have hle : (M - T : ℕ) ≤ U.card := by omega
    exact_mod_cast hle
  have hsumU : ∑ i ∈ U, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
      = ((U.card : ℕ) : ℝ) * (1 / (M : ℝ)) := by
    rw [Finset.sum_congr rfl (fun i hi =>
        hterm i (by simpa [hU] using hi)), Finset.sum_const, nsmul_eq_mul]
  calc ((M - T : ℕ) : ℝ) / (M : ℝ)
      ≤ ((U.card : ℕ) : ℝ) * (1 / (M : ℝ)) := by
        have hcast : ((M - T : ℕ) : ℝ) ≤ ((U.card : ℕ) : ℝ) := by
          exact hUcard
        rw [mul_one_div, div_le_div_iff₀ hM hM]
        nlinarith [hcast, hM]
    _ = ∑ i ∈ U, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := hsumU.symm
    _ ≤ ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
          (fun i _ _ => abs_nonneg _)

/-- Expectation form of the coupon lower bound: for `T ≤ M`,
`E[ℓ₁] ≥ (M - T)/M` holds degenerately (the pointwise bound averaged
over the uniform record space). -/
theorem exp_l1_ge_unobserved {M T : ℕ} [NeZero M] (hTM : T ≤ M) :
    ((M - T : ℕ) : ℝ) / (M : ℝ)
      ≤ expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
  have hM : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have h1 : ∑ f : Fin T → Fin M, ((M - T : ℕ) : ℝ) / (M : ℝ)
      = (M : ℝ) ^ T * (((M - T : ℕ) : ℝ) / (M : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_recordSpace,
      Nat.cast_pow]
  have h2 : (M : ℝ) ^ T * (((M - T : ℕ) : ℝ) / (M : ℝ))
      ≤ ∑ f : Fin T → Fin M, ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := by
    rw [← h1]
    exact Finset.sum_le_sum fun f _ => l1_unobserved_lower hTM f
  have hZ : (0 : ℝ) < (M : ℝ) ^ T :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))) T
  unfold expRecord
  rw [div_le_div_iff₀ hM hZ]
  have hkey : ((M : ℝ) ^ T * (((M - T : ℕ) : ℝ) / (M : ℝ))) * (M : ℝ)
      ≤ (∑ f : Fin T → Fin M, ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) * (M : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (le_of_lt hM)
  have hlink : ((M - T : ℕ) : ℝ)
      = (((M - T : ℕ) : ℝ) / (M : ℝ)) * (M : ℝ) := by
    field_simp
  nlinarith [hkey, hlink]

end Moments

end Qatlib.QuantumParameterGeneration
