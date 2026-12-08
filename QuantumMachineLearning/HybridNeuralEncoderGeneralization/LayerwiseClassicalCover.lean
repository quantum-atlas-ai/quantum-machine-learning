module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Uniform perturbation of the classical layers in a hybrid predictor

Layer dimensions may vary. Both network evaluations use the same nonexpansive
activations; the spectral and bias errors are charged at the original activation.

-/

open scoped BigOperators

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- Evaluate a finite prefix of an affine-activation network with changing layer spaces. -/
@[expose] public noncomputable def layerwiseForward
    (W : ∀ i, V i →L[ℝ] V (i + 1)) (b : ∀ i, V (i + 1))
    (σ : ∀ i, V (i + 1) → V (i + 1)) (x : V 0) : (n : ℕ) → V n
  | 0 => x
  | n + 1 => σ n (W n (layerwiseForward W b σ x n) + b n)

/-- The uniform bound on the norm of the activation after a given number of layers. -/
@[expose] public noncomputable def layerRadius (S B : ℕ → ℝ) (R : ℝ) : ℕ → ℝ
  | 0 => R
  | n + 1 => S n * layerRadius S B R n + B n

/-- The accumulated output error from a sequence of per-layer perturbations. -/
@[expose] public noncomputable def accumulatedLayerError (S e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => S n * accumulatedLayerError S e n + e n

/-- Each perturbation is amplified exactly by the product of the later layer gains. -/
public theorem accumulatedLayerError_eq_sum (S e : ℕ → ℝ) (n : ℕ) :
    accumulatedLayerError S e n = ∑ i ∈ Finset.range n, e i * ∏ j ∈ Finset.Ico (i + 1) n, S j := by
  induction n with
  | zero => simp [accumulatedLayerError]
  | succ n ih =>
    rw [accumulatedLayerError, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    ring

/-- The activation radius propagates through all the actual network layers. -/
public theorem layerwiseForward_norm_le
    (W : ∀ i, V i →L[ℝ] V (i + 1)) (b : ∀ i, V (i + 1))
    (σ : ∀ i, V (i + 1) → V (i + 1))
    (hσ : ∀ i x y, ‖σ i x - σ i y‖ ≤ ‖x - y‖) (hz : ∀ i, σ i 0 = 0)
    (S B : ℕ → ℝ) (hW : ∀ i, ‖W i‖ ≤ S i) (hb : ∀ i, ‖b i‖ ≤ B i)
    (x : V 0) (R : ℝ) (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖layerwiseForward W b σ x n‖ ≤ layerRadius S B R n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    let u := layerwiseForward W b σ x n
    change ‖σ n (W n u + b n)‖ ≤ S n * layerRadius S B R n + B n
    have hS : 0 ≤ S n := (norm_nonneg (W n)).trans (hW n)
    calc
      _ ≤ ‖W n u + b n‖ := by simpa only [hz n, sub_zero] using hσ n (W n u + b n) 0
      _ ≤ ‖W n u‖ + ‖b n‖ := norm_add_le _ _
      _ ≤ S n * ‖u‖ + B n :=
        add_le_add ((W n).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right (hW n) (norm_nonneg _)))
          (hb n)
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ih hS) le_rfl

/-- The feasible center amplifies the previous error, while its parameter error is charged on the original input. -/
private theorem classicalLayer_difference_le {U F : Type} [NormedAddCommGroup U]
    [NormedAddCommGroup F] [NormedSpace ℝ U] [NormedSpace ℝ F]
    (W W' : U →L[ℝ] F) (b b' : F) (σ : F → F)
    (hσ : ∀ x y, ‖σ x - σ y‖ ≤ ‖x - y‖)
    (S η ξ : ℝ) (hW' : ‖W'‖ ≤ S) (hW : ‖W - W'‖ ≤ η) (hb : ‖b - b'‖ ≤ ξ) (x y : U) :
    ‖σ (W x + b) - σ (W' y + b')‖ ≤ S * ‖x - y‖ + (η * ‖x‖ + ξ) := by
  have heq : W x + b - (W' y + b') = W' (x - y) + ((W - W') x + (b - b')) := by
    simp only [map_sub, sub_apply]
    abel
  calc
    _ ≤ ‖W x + b - (W' y + b')‖ := hσ _ _
    _ ≤ ‖W' (x - y)‖ + ‖(W - W') x‖ + ‖b - b'‖ := by
      rw [heq]
      exact (norm_add_le _ _).trans (by
        rw [add_assoc]
        exact add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add
        ((W'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hW' (norm_nonneg _)))
        (add_le_add (((W - W').le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hW (norm_nonneg x))) hb)

/-- The uniform network perturbation bound holds for all inputs in the declared input ball. -/
public theorem layerwiseForward_difference_le
    (W W' : ∀ i, V i →L[ℝ] V (i + 1)) (b b' : ∀ i, V (i + 1))
    (σ : ∀ i, V (i + 1) → V (i + 1))
    (hσ : ∀ i x y, ‖σ i x - σ i y‖ ≤ ‖x - y‖) (hz : ∀ i, σ i 0 = 0)
    (S B η ξ : ℕ → ℝ) (hW : ∀ i, ‖W i‖ ≤ S i) (hW' : ∀ i, ‖W' i‖ ≤ S i)
    (hb : ∀ i, ‖b i‖ ≤ B i) (hη : ∀ i, ‖W i - W' i‖ ≤ η i)
    (hξ : ∀ i, ‖b i - b' i‖ ≤ ξ i) (R : ℝ) (x : V 0) (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖layerwiseForward W b σ x n - layerwiseForward W' b' σ x n‖ ≤
      ∑ i ∈ Finset.range n, (η i * layerRadius S B R i + ξ i) *
        ∏ j ∈ Finset.Ico (i + 1) n, S j := by
  rw [← accumulatedLayerError_eq_sum]
  induction n with
  | zero => simp [layerwiseForward, accumulatedLayerError]
  | succ n ih =>
    let x₁ := layerwiseForward W b σ x n
    let x₂ := layerwiseForward W' b' σ x n
    have hS : 0 ≤ S n := (norm_nonneg (W' n)).trans (hW' n)
    have hη₀ : 0 ≤ η n := (norm_nonneg (W n - W' n)).trans (hη n)
    have hx₁ : ‖x₁‖ ≤ layerRadius S B R n :=
      layerwiseForward_norm_le W b σ hσ hz S B hW hb x R hx n
    rw [accumulatedLayerError]
    exact (classicalLayer_difference_le (W n) (W' n) (b n) (b' n) (σ n) (hσ n)
      (S n) (η n) (ξ n) (hW' n) (hη n) (hξ n) x₁ x₂).trans
        (add_le_add (mul_le_mul_of_nonneg_left ih hS)
          (add_le_add (mul_le_mul_of_nonneg_left hx₁ hη₀) le_rfl))

/-- The directional loss on the covered coordinates is bounded by their Euclidean weight and angle error. -/
public theorem directionalAngleError_le {J : Type} [DecidableEq J] (covered : Finset J)
    (s a b displacement : J → ℝ) (hs : ∀ j ∈ covered, 0 ≤ s j)
    (htrace : ∀ j ∈ covered, displacement j ≤ |a j - b j|) :
    (∑ j ∈ covered, s j * displacement j) ≤
      Real.sqrt (∑ j ∈ covered, s j ^ 2) *
        Real.sqrt (∑ j ∈ covered, (a j - b j) ^ 2) := by
  calc
    _ ≤ ∑ j ∈ covered, s j * |a j - b j| :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (htrace j hj) (hs j hj)
    _ ≤ _ := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt covered s (fun j => |a j - b j|)

/-- Orthogonal coordinate restriction makes a network's Euclidean radius usable
directly in the directional angle certificate. -/
public theorem directionalAngleError_le_of_euclidean_cover {J : Type} [Fintype J] [DecidableEq J]
    (covered : Finset J) (s displacement : J → ℝ) (a b : EuclideanSpace ℝ J)
    (hs : ∀ j ∈ covered, 0 ≤ s j)
    (htrace : ∀ j ∈ covered, displacement j ≤ |a j - b j|)
    (E : ℝ) (hE : ‖a - b‖ ≤ E) :
    (∑ j ∈ covered, s j * displacement j) ≤
      Real.sqrt (∑ j ∈ covered, s j ^ 2) * E := by
  have hsub : (∑ j ∈ covered, (a j - b j) ^ 2) ≤ ∑ j : J, (a j - b j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ covered)
      (fun j _ _ => sq_nonneg (a j - b j))
  have hfull : (∑ j : J, (a j - b j) ^ 2) = ‖a - b‖ ^ 2 := by
    simpa only [PiLp.sub_apply] using (EuclideanSpace.real_norm_sq_eq (a - b)).symm
  have hproj := Real.sqrt_le_sqrt hsub
  rw [hfull, Real.sqrt_sq (norm_nonneg _)] at hproj
  exact (directionalAngleError_le covered s a b displacement hs htrace).trans
    (mul_le_mul_of_nonneg_left (hproj.trans hE) (Real.sqrt_nonneg _))

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
