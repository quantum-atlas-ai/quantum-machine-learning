module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.FiniteConfidence

set_option autoImplicit false
set_option warningAsError true

/-!
# Uniform bounded-loss guarantee on the same record as the fitted encoder

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

variable {Θ X : Type} [Nonempty Θ]

omit [Nonempty Θ] in
/-- The offset-free width, divided by the sample size, is exactly the
empirical complexity of the image class, including repeated parameterizations. -/
private theorem offsetWidth_zero {n : ℕ} (f : Θ → X → ℝ) (s : Fin n → X) :
    offsetWidth (fun _ => 0) (fun i θ => f θ (s i)) / n =
      empiricalSignedComplexity (Set.range f) s := by
  unfold empiricalSignedComplexity offsetWidth signTop
  simp only [zero_add, ← Set.range_comp]
  rfl

/-- On every labeled record, any one-Lipschitz loss on an arbitrary bounded
score class contracts its empirical signed complexity, with the same parameter
setting used everywhere. -/
public theorem empirical_loss_contraction {n : ℕ} (score loss : Θ → X → ℝ)
    (s : Fin n → X) {B : ℝ} (hs : ∀ θ x, |score θ x| ≤ B)
    (hl : ∀ θ x, loss θ x ∈ Set.Icc 0 1)
    (hc : ∀ x θ η, |loss θ x - loss η x| ≤ |score θ x - score η x|) :
    empiricalSignedComplexity (Set.range loss) s ≤ empiricalSignedComplexity (Set.range score) s := by
  rw [← offsetWidth_zero, ← offsetWidth_zero]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply offsetWidth_contraction (A := 0) (B := max 1 B) _ _ _ (by simp)
  · intro i θ
    exact (hs θ (s i)).trans (le_max_right ..)
  · intro i θ
    rw [abs_of_nonneg (hl θ (s i)).1]
    exact (hl θ (s i)).2.trans (le_max_left ..)
  · intro i
    exact hc (s i)

/-- A constant bound on the empirical complexity of every input record gives
a population loss confidence statement for all training-selected parameters.
The state space includes the label, while the score can ignore it. -/
public theorem finite_score_risk_tail [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0 < n)
    (p : FinDist X) (score loss : Θ → X → ℝ) {M K : ℝ}
    (hs : ∀ θ x, |score θ x| ≤ M) (hl : ∀ θ x, loss θ x ∈ Set.Icc 0 1)
    (hc : ∀ x θ η, |loss θ x - loss η x| ≤ |score θ x - score η x|)
    (hK : ∀ s : Fin n → X, empiricalSignedComplexity (Set.range score) s ≤ K)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ θ, 2*K+u < p.expect (loss θ)-FinDist.avg (loss θ) s) ≤
      Real.exp (-2*(n:ℝ)*u^2) := by
  apply le_trans _ (finite_uniform_risk_tail hn p loss hl u hu)
  have hm : sampleMean p (fun s : Fin n → X => empiricalSignedComplexity (Set.range loss) s) ≤ K := by
    calc
      _ ≤ ∑ s : Fin n → X, p.probOf s * K := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left ((empirical_loss_contraction score loss s hs hl hc).trans (hK s))
          (Finset.prod_nonneg fun i _ => p.nonneg (s i))
      _ = _ := by rw [← Finset.sum_mul, p.sum_probOf, one_mul]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s h
    obtain ⟨θ,t⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, by linarith⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
