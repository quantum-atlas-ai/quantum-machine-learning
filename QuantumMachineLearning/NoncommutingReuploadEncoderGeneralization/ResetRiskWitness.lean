module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetCapacity
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.FairSignTail

set_option autoImplicit false
set_option warningAsError true

/-!
# A finite-confidence loss gap for the two actual orders

The population is a fixed unit feature and a fair label. A single admissible
endpoint has relative population loss zero; the relative empirical loss
uses exactly the same labels as the one-sided probability event.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.SoftExpertFusionSharedCapacity
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Difference of the two bounded affine losses on one realized label. -/
@[expose] public noncomputable def orderLoss (gs : List (ResetGate E)) (x : E) (b : Bool) : ℝ :=
  (1 - fairSign b * resetScore false x gs)/2 - (1 - fairSign b * resetScore true x gs)/2

/-- The exact fair-label population and empirical loss use the same physical
predictors. Only random label sampling remains on this one-input law. -/
public theorem relative_gap_eq (gs : List (ResetGate E)) (x : E) {n : ℕ} (σ : Fin n → Bool) :
    (𝔼 b : Bool, orderLoss gs x b) - (∑ i, orderLoss gs x (σ i)) / n =
      (resetDifference gs x / 2) * signedCount σ / n := by
  have per (b : Bool) : orderLoss gs x b = -(resetDifference gs x / 2)*fairSign b := by
    unfold orderLoss resetDifference
    ring
  have pop : (𝔼 b : Bool, orderLoss gs x b) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.univ_bool]
    simp [per, fairSign]
  simp_rw [pop, per, ← Finset.mul_sum]
  rw [signedCount]
  ring

/-- At every positive width a fixed trained endpoint has a positive relative
population-minus-empirical loss gap with probability at least 1/24. -/
public theorem reset_loss_confidence (m : ℕ) {B : ℝ} (hB : 0 ≤ B) (x : E) (hx : ‖x‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    let gs := paddedBank m (min 1 B) ((Real.pi/2) • x)
    (1:ℝ)/24 ≤ 𝔼 σ : Fin n → Bool,
      if ((min 1 B/2)*Real.sqrt ((n:ℝ)/2))/n ≤
        (𝔼 b : Bool, orderLoss gs x b) - (∑ i, orderLoss gs x (σ i))/n then (1:ℝ) else 0 := by
  intro gs
  have hpos : 0 < ∑ _ : Fin n, (1:ℝ)^2 := by simpa using (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  have ht := weighted_sign_positive_tail (fun _ : Fin n => (1:ℝ)) hpos
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at ht
  have hp : resetDifference gs x = min 1 B := by
    have hphase : inner ℝ ((Real.pi/2) • x) x = Real.pi/2 := by simp [real_inner_smul_left, hx]
    rw [show gs = _ from rfl, paddedDifference, hphase, show 2*(Real.pi/2) = Real.pi by ring]
    simp
  refine ht.trans (Finset.expect_le_expect fun σ _ => ?_)
  rw [relative_gap_eq, hp]
  by_cases h : Real.sqrt ((n:ℝ)/2) ≤ ∑ i, fairSign (σ i)
  · have h' : ((min 1 B/2)*Real.sqrt ((n:ℝ)/2))/n ≤ ((min 1 B/2)*signedCount σ)/n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    simp only [ite_eq_left h, ite_eq_left h', le_refl]
  · rw [ite_eq_right h]
    split <;> norm_num

/-- On an arbitrary deterministic record the fair-label population relative
loss is zero for either encoder choice. The conditional loss gap of the
nonzero endpoint scales with the measured quadratic response on this record. -/
public theorem nonconstant_loss_confidence (gs : List (ResetGate E)) {n : ℕ}
    (xs : Fin n → E) (hV : 0 < ∑ i, (resetDifference gs (xs i))^2) :
    (1:ℝ)/24 ≤ 𝔼 σ : Fin n → Bool,
      if Real.sqrt ((∑ i, (resetDifference gs (xs i))^2)/2) / (2*(n:ℝ)) ≤
        -(∑ i, orderLoss gs (xs i) (σ i)) / n then (1:ℝ) else 0 := by
  have ht := weighted_sign_positive_tail (fun i => resetDifference gs (xs i)) hV
  refine ht.trans (Finset.expect_le_expect fun σ _ => ?_)
  have he : -(∑ i, orderLoss gs (xs i) (σ i)) / n =
      (∑ i, fairSign (σ i)*resetDifference gs (xs i))/(2*(n:ℝ)) := by
    have per (i : Fin n) : orderLoss gs (xs i) (σ i) =
        -(fairSign (σ i)*resetDifference gs (xs i))/2 := by
      unfold orderLoss resetDifference
      ring
    simp_rw [per]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    ring
  rw [he]
  split
  · rename_i h
    rw [ite_eq_left (div_le_div_of_nonneg_right h (by positivity))]
  · split <;> norm_num

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
