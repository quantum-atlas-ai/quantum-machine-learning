module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihoodConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Directional covering for a scalar observation

A coordinate secant bound is composed along the product path. The statistical part
controls all predictors with predeclared finite loss comparators under the finite
independent training law. It permits joint fitting and arbitrary post-selection
inside that comparator class.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- A scalar readout has a sum bound over coordinate displacements whenever each
single-coordinate secant has its own sensitivity bound. -/
public theorem directional_secant_sum {I A : Type*} [Fintype I] (readout : (I → A) → ℝ)
    (price : I → A → A → ℝ)
    (secant : ∀ j x y, (∀ i, i ≠ j → x i = y i) →
      |readout x - readout y| ≤ price j (x j) (y j))
    (x y : I → A) :
    |readout x - readout y| ≤ ∑ i, price i (x i) (y i) := by
  classical
  let replace (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have h (s : Finset I) :
      |readout x - readout (replace s)| ≤ ∑ i ∈ s, price i (x i) (y i) := by
    induction s using Finset.induction_on with
    | empty => simp [replace]
    | @insert j s hj ih =>
      have heq : ∀ i, i ≠ j → replace s i = replace (insert j s) i := by
        intro i hi
        simp [replace, hi]
      have he := secant j (replace s) (replace (insert j s)) heq
      have he' : |readout (replace s) - readout (replace (insert j s))| ≤
          price j (x j) (y j) := by
        simpa [replace, hj] using he
      rw [Finset.sum_insert hj]
      have ht := abs_sub_le (readout x) (readout (replace s)) (readout (replace (insert j s)))
      linarith
  simpa [replace] using h Finset.univ

/-- The signed population-minus-empirical risk gap under the specified law. -/
@[expose] public noncomputable def riskGap {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : FinDist X) (loss : X → ℝ) (sample : Fin n → X) : ℝ :=
  p.expect loss - FinDist.avg loss sample

/-- A deterministic pointwise comparison perturbs the risk gap in both the
population and the actual training sequence. -/
public theorem riskGap_le_comparator {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : FinDist X) (f g : X → ℝ) (sample : Fin n → X) (cost : X → ℝ)
    (h : ∀ x, |f x - g x| ≤ cost x) :
    riskGap p f sample ≤ riskGap p g sample + p.expect cost + FinDist.avg cost sample := by
  have hpos : p.expect f - p.expect g ≤ p.expect cost := by
    unfold FinDist.expect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h x)) (p.nonneg x)
  have hneg : FinDist.avg g sample - FinDist.avg f sample ≤ FinDist.avg cost sample := by
    unfold FinDist.avg
    rw [← sub_div, ← Finset.sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact Finset.sum_le_sum fun i _ => (neg_sub (f (sample i)) (g (sample i)) ▸
      (neg_le_abs (f (sample i) - g (sample i))).trans (h (sample i)))
  unfold riskGap
  linarith

/-- Event inclusion preserves the order of product masses. -/
public theorem probability_mono {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : FinDist X) (E F : (Fin n → X) → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ sample, E sample → F sample) : p.probEvent E ≤ p.probEvent F := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro sample hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h _ (Finset.mem_filter.mp hs).2⟩
  · intro sample _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (sample i)

/-- The one-sided finite Hoeffding bound in population-minus-empirical orientation. -/
private theorem gap_tail {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : FinDist X) (loss : X → ℝ) (t : ℝ) (hn : 0 < n) (ht : 0 < t)
    (hloss : ∀ x, loss x ∈ Set.Icc 0 1) :
    p.probEvent (fun sample : Fin n → X => t ≤ riskGap p loss sample) ≤
      Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  let f (x : X) : ℝ := -loss x
  have hf (x : X) : f x ∈ Set.Icc (-1) 0 := ⟨neg_le_neg (hloss x).2, neg_nonpos.mpr (hloss x).1⟩
  have he : p.expect f = -p.expect loss := by
    simp [f, FinDist.expect, Finset.sum_neg_distrib]
  have ha (s : Fin n → X) : FinDist.avg f s = -FinDist.avg loss s := by
    simp [f, FinDist.avg, Finset.sum_neg_distrib, neg_div]
  calc
    _ ≤ p.probEvent (fun s : Fin n → X => p.expect f + t ≤ FinDist.avg f s) := by
      apply probability_mono
      intro s hs
      rw [he, ha]
      unfold riskGap at hs
      linarith
    _ ≤ _ := by
      simpa using FiniteLikelihoodConcentration.average_upper p f n (-1) 0 t hn (by norm_num) ht hf

/-- Any data-selected predictor in a class with a fixed finite uniform loss cover
has a one-sided bound under the actual independent sample law. -/
public theorem uniform_finite_cover_gap {X : Type} [Fintype X] [DecidableEq X] {H : Type*}
    {n C : ℕ} (p : FinDist X) (loss : H → X → ℝ) (center : Fin C → X → ℝ)
    (ε t : ℝ) (hn : 0 < n) (ht : 0 < t)
    (hcenter : ∀ c x, center c x ∈ Set.Icc 0 1)
    (hcover : ∀ h, ∃ c, ∀ x, |loss h x - center c x| ≤ ε) :
    p.probEvent (fun sample : Fin n → X => ∃ h, 2 * ε + t ≤ riskGap p (loss h) sample) ≤
      (C : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  classical
  have he : p.expect (fun _ : X => ε) = ε := by
    rw [FinDist.expect, ← Finset.sum_mul, p.sum_one, one_mul]
  have ha (s : Fin n → X) : FinDist.avg (fun _ : X => ε) s = ε := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp [FinDist.avg, nsmul_eq_mul, hnR, mul_comm]
  let E (c : Fin C) (sample : Fin n → X) : Prop := t ≤ riskGap p (center c) sample
  have hE (sample : Fin n → X) :
      (∃ h, 2 * ε + t ≤ riskGap p (loss h) sample) → ∃ c, E c sample := by
    rintro ⟨h, hh⟩
    obtain ⟨c, hc⟩ := hcover h
    refine ⟨c, ?_⟩
    have hl := riskGap_le_comparator p (loss h) (center c) sample (fun _ => ε) hc
    rw [he, ha] at hl
    dsimp [E]
    linarith
  calc
    _ ≤ p.probEvent (fun s : Fin n → X => ∃ c, E c s) := probability_mono p _ _ hE
    _ ≤ ∑ c, p.probEvent (E c) := FinDist.union_bound p E
    _ ≤ ∑ _c : Fin C, Real.exp (-2 * (n : ℝ) * t ^ 2) :=
      Finset.sum_le_sum fun c _ => gap_tail p (center c) t hn ht (hcenter c)
    _ = _ := by simp [nsmul_eq_mul]

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
