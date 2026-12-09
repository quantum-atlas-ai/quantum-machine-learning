module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite TV separation after cancelling common coordinates

The finite half-L1 formula for opposed binary-product weights groups atoms by
their Hamming weight. A normalized nonnegative common factor and a bijective
change of coordinates preserve that distance. The final result excludes one
emitted mass function from two closed TV balls when their radii sum to less
than the separation. It does not construct the record-coordinate bijection,
verify an implementation, or give a statistical testing or minimax theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

/-- Half the L1 distance between finite mass functions; normalization is
unnecessary for the algebraic identities below. -/
noncomputable def productTargetTV {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (∑ x, |P x - Q x|) / 2

private theorem sum_sign_subsets_by_card (d : ℕ) (V : ℕ → ℝ) :
    (∑ S : Finset (Fin d), V S.card) =
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * V k := by
  classical
  have hf (k : ℕ) :
      (Finset.univ.filter (fun S : Finset (Fin d) => S.card = k)) =
        (Finset.univ : Finset (Fin d)).powersetCard k := by
    ext S
    simp
  calc
    _ = ∑ S : Finset (Fin d), ∑ k ∈ Finset.range (d + 1),
        if S.card = k then V k else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      have hle : S.card ≤ d := by simpa using S.card_le_univ
      have hmem : S.card ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      simp [hmem]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter, hf k]
      simp [Finset.card_powersetCard]

/-- Subsets encode the coordinates with bit one. For 0 ≤ p ≤ 1 these are the
atom masses of d independent Bernoulli(p) coordinates. -/
noncomputable def productTargetSignMass (d : ℕ) (p : ℝ) (S : Finset (Fin d)) : ℝ :=
  p ^ S.card * (1 - p) ^ (d - S.card)

/-- Normalization follows from the finite binomial theorem, including d=0. -/
theorem productTargetSignMass_sum (d : ℕ) (p : ℝ) :
    (∑ S, productTargetSignMass d p S) = 1 := by
  unfold productTargetSignMass
  rw [sum_sign_subsets_by_card d (fun k => p ^ k * (1 - p) ^ (d-k))]
  have h := add_pow p (1 - p) d
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h.symm

/-- Explicit finite Hamming-shell sum; the opposite coordinate bias is 1-p. -/
noncomputable def opposedProductTV (d : ℕ) (p : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) *
    |p ^ k * (1 - p) ^ (d-k) - (1-p) ^ k * p ^ (d-k)|) / 2

theorem productTargetTV_opposed_signs (d : ℕ) (p : ℝ) :
    productTargetTV (productTargetSignMass d p) (productTargetSignMass d (1-p)) =
      opposedProductTV d p := by
  unfold productTargetTV opposedProductTV productTargetSignMass
  rw [show 1 - (1-p) = p by ring, sum_sign_subsets_by_card d
    (fun k => |p ^ k * (1-p) ^ (d-k) - (1-p) ^ k * p ^ (d-k)|)]

/-- A common normalized nuisance factor and a bijective recoding preserve TV.
Agreed signs, independent of opposed coordinates, can be part of this factor. -/
theorem productTargetTV_common_recode {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (decode : γ ≃ α × β)
    (P Q : α → ℝ) (R : β → ℝ) (hR : ∀ y, 0 ≤ R y) (hsum : ∑ y, R y = 1) :
    productTargetTV (fun x => P (decode x).1 * R (decode x).2)
        (fun x => Q (decode x).1 * R (decode x).2) = productTargetTV P Q := by
  unfold productTargetTV
  congr 1
  calc
    _ = ∑ z : α × β, |P z.1 * R z.2 - Q z.1 * R z.2| :=
      decode.sum_comp (fun z => |P z.1 * R z.2 - Q z.1 * R z.2|)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← sub_mul, abs_mul, fun y => abs_of_nonneg (hR y), ← Finset.mul_sum, hsum, mul_one]

/-- A single common output cannot be simultaneously within two closed balls
whose radii sum to strictly less than the exact opposed-product separation.
The abstract record law here is explicitly defined by its factors and decode. -/
theorem opposedProductTV_no_common_close {β γ : Type*} [Fintype β] [Fintype γ]
    (d : ℕ) (p : ℝ) (decode : γ ≃ Finset (Fin d) × β) (R : β → ℝ)
    (hR : ∀ y, 0 ≤ R y) (hsum : ∑ y, R y = 1)
    (W : γ → ℝ) (r s : ℝ) (hsep : r + s < opposedProductTV d p) :
    ¬ (productTargetTV (fun x => productTargetSignMass d p (decode x).1 * R (decode x).2) W ≤ r ∧
       productTargetTV (fun x => productTargetSignMass d (1-p) (decode x).1 * R (decode x).2) W ≤ s) := by
  let P := fun x : γ => productTargetSignMass d p (decode x).1 * R (decode x).2
  let Q := fun x : γ => productTargetSignMass d (1-p) (decode x).1 * R (decode x).2
  have heq : productTargetTV P Q = opposedProductTV d p :=
    (productTargetTV_common_recode decode _ _ R hR hsum).trans (productTargetTV_opposed_signs d p)
  have hpt (x : γ) : |P x - Q x| ≤ |P x - W x| + |Q x - W x| := by
    simpa only [abs_sub_comm (W x) (Q x)] using abs_sub_le (P x) (W x) (Q x)
  have htri : productTargetTV P Q ≤ productTargetTV P W + productTargetTV Q W := by
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
    rw [Finset.sum_add_distrib] at ht
    unfold productTargetTV
    linarith
  rintro ⟨(h₁ : productTargetTV P W ≤ r), (h₂ : productTargetTV Q W ≤ s)⟩
  linarith

end Qatlib.QuantumParameterGeneration
