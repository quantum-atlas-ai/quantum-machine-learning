module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.LayerwiseClassicalCover

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- A forward evaluation with varying widths yields a directional encoder radius on the same output. -/
example {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (W W' : ∀ i, EuclideanSpace ℝ (I i) →L[ℝ] EuclideanSpace ℝ (I (i + 1)))
    (b b' : ∀ i, EuclideanSpace ℝ (I (i + 1)))
    (σ : ∀ i, EuclideanSpace ℝ (I (i + 1)) → EuclideanSpace ℝ (I (i + 1)))
    (hσ : ∀ i x y, ‖σ i x - σ i y‖ ≤ ‖x - y‖) (hz : ∀ i, σ i 0 = 0)
    (S B η ξ : ℕ → ℝ) (hW : ∀ i, ‖W i‖ ≤ S i) (hW' : ∀ i, ‖W' i‖ ≤ S i)
    (hb : ∀ i, ‖b i‖ ≤ B i) (hη : ∀ i, ‖W i - W' i‖ ≤ η i)
    (hξ : ∀ i, ‖b i - b' i‖ ≤ ξ i) (R : ℝ) (x : EuclideanSpace ℝ (I 0))
    (hx : ‖x‖ ≤ R) (n : ℕ) (covered : Finset (I n)) (s displacement : I n → ℝ)
    (hs : ∀ j ∈ covered, 0 ≤ s j)
    (htrace : ∀ j ∈ covered, displacement j ≤
      |(layerwiseForward W b σ x n) j - (layerwiseForward W' b' σ x n) j|) :
    (∑ j ∈ covered, s j * displacement j) ≤ Real.sqrt (∑ j ∈ covered, s j ^ 2) *
      (∑ i ∈ Finset.range n, (η i * layerRadius S B R i + ξ i) *
        ∏ j ∈ Finset.Ico (i + 1) n, S j) :=
  directionalAngleError_le_of_euclidean_cover covered s displacement _ _ hs htrace _
    (layerwiseForward_difference_le W W' b b' σ hσ hz S B η ξ hW hW' hb hη hξ R x hx n)

#print axioms layerwiseForward_difference_le
#print axioms directionalAngleError_le_of_euclidean_cover
