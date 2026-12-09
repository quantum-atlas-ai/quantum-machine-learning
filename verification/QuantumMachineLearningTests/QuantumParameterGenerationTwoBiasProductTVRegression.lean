import QuantumMachineLearning.QuantumParameterGeneration.TwoBiasProductTV

/-! Full-type and exact-value consumers for the two-bias sign geometry. -/

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

-- State the atoms, the two binomial multiplicities, and the half normalization
-- independently of the new definitions.
example (a b : ℕ) (p q : ℝ) :
    (∑ x : Finset (Fin a) × Finset (Fin b),
      |(p^x.1.card * (1-p)^(a-x.1.card)) * (p^x.2.card * (1-p)^(b-x.2.card)) -
       (q^x.1.card * (1-q)^(a-x.1.card)) * ((1-q)^x.2.card * q^(b-x.2.card))|) / 2 =
    (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
      ((a.choose i : ℝ) * (b.choose j : ℝ)) *
      |(p^i * (1-p)^(a-i)) * (p^j * (1-p)^(b-j)) -
       (q^i * (1-q)^(a-i)) * ((1-q)^j * q^(b-j))|) / 2 := by
  simpa only [productTargetTV, twoGroupSignMass, productTargetSignMass,
    twoBiasProductTV, twoBiasAtom, sub_sub_cancel] using productTargetTV_two_bias_signs a b p q

-- The record deployment application uses a=L(m-h) and b=Lh once a suitable
-- bijection is supplied. Here a,b are unrestricted, including zero.
example {β γ : Type*} [Fintype β] [Fintype γ] (a b : ℕ) (p q : ℝ)
    (e : γ ≃ (Finset (Fin a) × Finset (Fin b)) × β) (R : β → ℝ)
    (h0 : ∀ y, 0 ≤ R y) (h1 : ∑ y, R y = 1) :
    (∑ x : γ, |((p^(e x).1.1.card * (1-p)^(a-(e x).1.1.card)) *
                (p^(e x).1.2.card * (1-p)^(b-(e x).1.2.card))) * R (e x).2 -
               ((q^(e x).1.1.card * (1-q)^(a-(e x).1.1.card)) *
                ((1-q)^(e x).1.2.card * q^(b-(e x).1.2.card))) * R (e x).2|) / 2 =
    (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
      ((a.choose i : ℝ) * (b.choose j : ℝ)) *
      |(p^i * (1-p)^(a-i)) * (p^j * (1-p)^(b-j)) -
       (q^i * (1-q)^(a-i)) * ((1-q)^j * q^(b-j))|) / 2 := by
  simpa only [productTargetTV, twoGroupSignMass, productTargetSignMass,
    twoBiasProductTV, twoBiasAtom, sub_sub_cancel] using
    productTargetTV_two_bias_recode a b p q e R h0 h1

example (a b : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
      ((a.choose i : ℝ) * (b.choose j : ℝ)) *
      |(p^i * (1-p)^(a-i)) * (p^j * (1-p)^(b-j)) -
       (p^i * (1-p)^(a-i)) * ((1-p)^j * p^(b-j))|) / 2 =
    (∑ j ∈ Finset.range (b+1), (b.choose j : ℝ) *
      |p^j * (1-p)^(b-j) - (1-p)^j * p^(b-j)|) / 2 := by
  simpa only [twoBiasProductTV, twoBiasAtom, opposedProductTV, sub_sub_cancel] using
    twoBiasProductTV_same_bias a b p h0 h1

-- Agreeing signs do not erase a bias mismatch.
example : twoBiasProductTV 1 0 (3/4) (5/8) = 1/8 := by
  norm_num [twoBiasProductTV, twoBiasAtom, Finset.sum_range_succ, Nat.choose]

-- Flipping a sign uses 1-q, not q.
example : twoBiasProductTV 0 1 (3/4) (5/8) = 3/8 := by
  norm_num [twoBiasProductTV, twoBiasAtom, Finset.sum_range_succ, Nat.choose]

-- Both groups have nontrivial binomial multiplicities.
example : twoBiasProductTV 2 2 (3/4) (5/8) = 921/2048 := by
  norm_num [twoBiasProductTV, twoBiasAtom, Finset.sum_range_succ, Nat.choose]

-- No coordinates ⇒ both put their sole unit mass on the empty pattern.
example (p q : ℝ) : twoBiasProductTV 0 0 p q = 0 := by
  simp [twoBiasProductTV, twoBiasAtom]

-- When both bias magnitudes vanish, flipping any number of signs has no effect.
example (a b : ℕ) : twoBiasProductTV a b (1/2) (1/2) = 0 := by
  rw [twoBiasProductTV_same_bias a b (1/2) (by norm_num) (by norm_num)]
  have h : (1 : ℝ) - 1/2 = 1/2 := by norm_num
  unfold opposedProductTV
  rw [h]
  simp

#print axioms productTargetTV_two_bias_signs
#print axioms productTargetTV_two_bias_recode
#print axioms twoBiasProductTV_same_bias

end Qatlib.QuantumParameterGeneration
