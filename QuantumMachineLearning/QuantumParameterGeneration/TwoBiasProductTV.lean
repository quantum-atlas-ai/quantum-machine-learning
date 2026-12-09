module

public import QuantumMachineLearning.QuantumParameterGeneration.ProductTargetTV

/-!
# Finite TV with two sign probabilities

After orienting the first law, let `a` coordinates agree in sign and `b`
disagree. The first law has Bernoulli parameter `p` in both groups, the
second has parameters `q` and `1-q`. Count subsets in each group separately.
For probability statements we take `p,q ∈ [0,1]`; the shell identity itself
is algebraic and needs no bounds. A supplied coordinate equivalence can
also include a common normalized nuisance factor. Neither that equivalence
for a particular sampler nor a bound on training error is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Qatlib.QuantumParameterGeneration

/-- Mass of one bit pattern with exactly k ones among n coordinates. -/
noncomputable def twoBiasAtom (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p^k * (1-p)^(n-k)

/-- Two independent coordinate groups. A subset records the locations of ones. -/
noncomputable def twoGroupSignMass (a b : ℕ) (p r : ℝ)
    (x : Finset (Fin a) × Finset (Fin b)) : ℝ :=
  productTargetSignMass a p x.1 * productTargetSignMass b r x.2

/-- Exact two-group shell formula. Both binomial factors count configurations,
whereas each `twoBiasAtom` is the mass of just one configuration. -/
noncomputable def twoBiasProductTV (a b : ℕ) (p q : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
    ((a.choose i : ℝ) * (b.choose j : ℝ)) *
    |twoBiasAtom a p i * twoBiasAtom b p j -
     twoBiasAtom a q i * twoBiasAtom b (1-q) j|) / 2

private theorem oneGroup_cardSum (n : ℕ) (V : ℕ → ℝ) :
    (∑ S : Finset (Fin n), V S.card) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * V k := by
  classical
  have hu : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext S
    simp
  simpa [hu, nsmul_eq_mul] using
    (Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n))) V)

private theorem twoGroup_cardSum (a b : ℕ) (V : ℕ → ℕ → ℝ) :
    (∑ x : Finset (Fin a) × Finset (Fin b), V x.1.card x.2.card) =
      ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
        ((a.choose i : ℝ) * (b.choose j : ℝ)) * V i j := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ S : Finset (Fin a), ∑ j ∈ Finset.range (b+1),
            (b.choose j : ℝ) * V S.card j :=
      Finset.sum_congr rfl fun S _ => oneGroup_cardSum b (V S.card)
    _ = ∑ i ∈ Finset.range (a+1), (a.choose i : ℝ) *
            (∑ j ∈ Finset.range (b+1), (b.choose j : ℝ) * V i j) :=
      oneGroup_cardSum a (fun i => ∑ j ∈ Finset.range (b+1), (b.choose j : ℝ) * V i j)
    _ = _ := by simp_rw [Finset.mul_sum, ← mul_assoc]

/-- Half-L1 on all subset pairs equals the weighted two-group shell sum,
including when one or both groups are empty. -/
theorem productTargetTV_two_bias_signs (a b : ℕ) (p q : ℝ) :
    productTargetTV (twoGroupSignMass a b p p) (twoGroupSignMass a b q (1-q)) =
      twoBiasProductTV a b p q := by
  exact congrArg (fun t : ℝ => t / 2)
    (twoGroup_cardSum a b (fun i j =>
      |twoBiasAtom a p i * twoBiasAtom b p j -
       twoBiasAtom a q i * twoBiasAtom b (1-q) j|))

/-- A normalized nonnegative common factor and a bijection supplied by the
caller preserve the distance, even when the two sign magnitudes differ. -/
theorem productTargetTV_two_bias_recode {β γ : Type*} [Fintype β] [Fintype γ]
    (a b : ℕ) (p q : ℝ) (e : γ ≃ (Finset (Fin a) × Finset (Fin b)) × β)
    (R : β → ℝ) (hR : ∀ y, 0 ≤ R y) (h1 : ∑ y, R y = 1) :
    productTargetTV (fun x => twoGroupSignMass a b p p (e x).1 * R (e x).2)
      (fun x => twoGroupSignMass a b q (1-q) (e x).1 * R (e x).2) =
        twoBiasProductTV a b p q :=
  (productTargetTV_common_recode e _ _ R hR h1).trans (productTargetTV_two_bias_signs a b p q)

/-- At the same sign probability, the agreeing coordinates form a common
factor, so the new formula specializes to the opposed-coordinate formula. -/
theorem twoBiasProductTV_same_bias (a b : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    twoBiasProductTV a b p p = opposedProductTV b p := by
  have hnonneg (S : Finset (Fin a)) : 0 ≤ productTargetSignMass a p S := by
    unfold productTargetSignMass
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hc := productTargetTV_common_recode
    (Equiv.prodComm (Finset (Fin a)) (Finset (Fin b)))
    (productTargetSignMass b p) (productTargetSignMass b (1-p))
    (productTargetSignMass a p) hnonneg (productTargetSignMass_sum a p)
  rw [← productTargetTV_two_bias_signs]
  apply Eq.trans _ (productTargetTV_opposed_signs b p)
  change productTargetTV
      (fun x : Finset (Fin a) × Finset (Fin b) =>
        productTargetSignMass a p x.1 * productTargetSignMass b p x.2)
      (fun x : Finset (Fin a) × Finset (Fin b) =>
        productTargetSignMass a p x.1 * productTargetSignMass b (1-p) x.2) = _
  convert hc using 1 <;>
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] <;>
    congr 1 <;>
    funext (x : Finset (Fin a) × Finset (Fin b)) <;>
    ring

end Qatlib.QuantumParameterGeneration
