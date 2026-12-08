module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedScoreComplexity
import Mathlib.Data.Fintype.Lattice
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An affine risk witness for an arbitrary finite joint class

The gate and both experts are evaluated with one common parameter setting.
On each fixed record, the actual best loss gain is an affine transform of
the best signed score. Averaging over fair labels yields the empirical
Rademacher complexity of those same fused predictions.

-/

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Predictions of two experts with one common setting and an input-dependent gate. -/
@[expose] public noncomputable def fused {X S : Type*} (gate : X → ℝ)
    (first second : S → X → ℝ) (s : S) (x : X) : ℝ :=
  gate x * first s x + (1 - gate x) * second s x

/-- The loss whose signed label-only component keeps baseline fluctuations visible. -/
@[expose] public noncomputable def affineLoss (t : ℝ) (y : Bool) : ℝ :=
  (3 - fairSign y * (2 + t)) / 6

/-- Conditional on any input the population risk averaged over fair labels is one half. -/
public theorem fair_risk (t : ℝ) :
    (affineLoss t false + affineLoss t true) / 2 = 1 / 2 := by
  simp [affineLoss, fairSign]
  ring

/-- A bounded score is mapped to a valid loss in the unit interval. -/
public theorem affineLoss_mem {t : ℝ} (ht : |t| ≤ 1) (y : Bool) :
    0 ≤ affineLoss t y ∧ affineLoss t y ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  cases y <;> simp only [affineLoss, fairSign, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> linarith

/-- Express the gain of the actual empirical loss of any prediction on a positive-size sample. -/
public theorem loss_gain {X : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (y : Fin n → Bool) (f : X → ℝ) :
    1/2 - (∑ i, affineLoss (f (x i)) (y i)) / (n:ℝ) =
      (2 * (∑ i, fairSign (y i)) + ∑ i, fairSign (y i) * f (x i)) / (6*n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [affineLoss, ← Finset.sum_div, Finset.sum_sub_distrib, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- For every sign word the fitted risk supremum uses the same actual settings as the score. -/
public theorem best_gain {X S : Type*} [Fintype S] [Nonempty S]
    {n : ℕ} (hn : 0 < n) (f : S → X → ℝ) (x : Fin n → X) (y : Fin n → Bool) :
    sSup (Set.range fun s => 1/2 - (∑ i, affineLoss (f s (x i)) (y i)) / (n:ℝ)) =
      (2 * (∑ i, fairSign (y i)) +
        sSup ((fun h => ∑ i, fairSign (y i) * h (x i)) '' Set.range f)) / (6*n) := by
  classical
  let v (s : S) := ∑ i, fairSign (y i) * f s (x i)
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hmax (j : S) : v j ≤ v s := hs j (Finset.mem_univ j)
  have hs₁ : IsGreatest ((fun h => ∑ i, fairSign (y i) * h (x i)) '' Set.range f) (v s) := by
    refine ⟨⟨f s, ⟨s,rfl⟩,rfl⟩, ?_⟩
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact hmax j
  rw [hs₁.csSup_eq]
  apply IsGreatest.csSup_eq
  refine ⟨⟨s,loss_gain hn x y (f s)⟩, ?_⟩
  rintro _ ⟨j,rfl⟩
  change 1/2 - (∑ i, affineLoss (f j (x i)) (y i)) / (n:ℝ) ≤ _
  rw [loss_gain hn x y (f j)]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (hmax j)) (by positivity)

/-- Averaging the genuine risk supremum of a fixed soft gate over fair labels gives one sixth
of the empirical complexity of its admissible fused predictions. -/
public theorem fused_mean_gap {X S : Type*} [Fintype S] [Nonempty S]
    (gate : X → ℝ) (first second : S → X → ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    (𝔼 y : Fin n → Bool, sSup (Set.range fun s =>
      1/2 - (∑ i, affineLoss (fused gate first second s (x i)) (y i)) / (n:ℝ))) =
    empiricalSignedComplexity (Set.range (fused gate first second)) x / 6 := by
  classical
  let f := fused gate first second
  let total (y : Fin n → Bool) := ∑ i, fairSign (y i)
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrRight fun _ => Equiv.boolNot
  have hflip (y : Fin n → Bool) : total (flip y) = - total y := by
    simp [total, flip, Equiv.piCongrRight, Equiv.boolNot, fairSign_not, Finset.sum_neg_distrib]
  have hmean := Fintype.expect_equiv flip total (fun y => -total y) (by
    intro y
    rw [hflip, neg_neg])
  have hzero : (𝔼 y, total y) = 0 := by
    simp only [Finset.expect, Finset.sum_neg_distrib, smul_neg] at hmean ⊢
    linarith
  simp_rw [best_gain hn]
  change (𝔼 y : Fin n → Bool, (2 * total y + _) / _) = _
  rw [← Finset.expect_div, Finset.expect_add_distrib, ← Finset.mul_expect, hzero]
  simp only [mul_zero, zero_add, empiricalSignedComplexity]
  ring

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
