import QuantumMachineLearning.QuantumParameterGeneration.ProductTargetTV

/-! Independent full-type consumers of the finite TV formulas. -/
set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

example (d : ℕ) (p : ℝ) :
    (∑ S : Finset (Fin d), p ^ S.card * (1-p) ^ (d - S.card)) = 1 :=
  productTargetSignMass_sum d p

example (d : ℕ) (p : ℝ) :
    (∑ S : Finset (Fin d),
      |p ^ S.card * (1-p) ^ (d-S.card) - (1-p) ^ S.card * p ^ (d-S.card)|) / 2 =
    (∑ k ∈ Finset.range (d+1), (d.choose k : ℝ) *
      |p ^ k * (1-p) ^ (d-k) - (1-p) ^ k * p ^ (d-k)|) / 2 := by
  simpa only [productTargetTV, productTargetSignMass, opposedProductTV, sub_sub_cancel] using
    productTargetTV_opposed_signs d p

example {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : γ ≃ α × β) (P Q : α → ℝ) (R : β → ℝ)
    (h0 : ∀ b, 0 ≤ R b) (h1 : ∑ b, R b = 1) :
    (∑ x : γ, |P (e x).1 * R (e x).2 - Q (e x).1 * R (e x).2|) / 2 =
      (∑ a : α, |P a - Q a|) / 2 :=
  productTargetTV_common_recode e P Q R h0 h1

example {β γ : Type*} [Fintype β] [Fintype γ] (d : ℕ) (p : ℝ)
    (e : γ ≃ Finset (Fin d) × β) (R : β → ℝ)
    (h0 : ∀ b, 0 ≤ R b) (h1 : ∑ b, R b = 1)
    (W : γ → ℝ) (r s : ℝ)
    (hsep : r + s < (∑ k ∈ Finset.range (d+1), (d.choose k : ℝ) *
      |p ^ k * (1-p) ^ (d-k) - (1-p) ^ k * p ^ (d-k)|) / 2) :
    ¬ ((∑ x : γ, |(p ^ (e x).1.card * (1-p) ^ (d-(e x).1.card)) * R (e x).2 - W x|) / 2 ≤ r ∧
      (∑ x : γ, |((1-p) ^ (e x).1.card * p ^ (d-(e x).1.card)) * R (e x).2 - W x|) / 2 ≤ s) := by
  simpa only [productTargetTV, productTargetSignMass, sub_sub_cancel] using
    opposedProductTV_no_common_close d p e R h0 h1 W r s hsep

-- Zero opposed coordinates carry no separation. On three opposed coordinates,
-- p=3/4 gives 11/16, already strictly larger than one-coordinate TV 1/2.
example (p : ℝ) : opposedProductTV 0 p = 0 := by simp [opposedProductTV]

example : opposedProductTV 3 (3/4) = 11/16 := by
  norm_num [opposedProductTV, Finset.sum_range_succ, Nat.choose]

#print axioms productTargetSignMass_sum
#print axioms productTargetTV_opposed_signs
#print axioms productTargetTV_common_recode
#print axioms opposedProductTV_no_common_close

end Qatlib.QuantumParameterGeneration
