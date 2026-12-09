module

public import QuantumMachineLearning.Papers.MassiveData26.NoisyEncoding
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.Linarith

/-!

# Low discrepancy with independent, possibly nonuniform inputs

Lemmas E.9 and E.10 of arXiv:2604.07639v2 use the maximum point
probabilities of the two marginal laws. The finite proofs express the
box-constrained linear maxima by selecting their positive coordinates.
The rectangle bound is unnormalized, so its scale is the discrepancy
multiplied by the square of the alphabet size.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {U V : Type*} [Fintype U] [Fintype V]

private theorem box_sum_le (f p : U → ℝ) (P : ℝ) (h₀ : ∀ u, 0 ≤ p u)
    (h₁ : ∀ u, p u ≤ P) :
    ∑ u, p u * f u ≤ P * ∑ u ∈ Finset.univ.filter (fun u => 0 ≤ f u), f u := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun u _ => ?_
  split
  · rename_i hu
    exact mul_le_mul_of_nonneg_right (h₁ u) hu
  · rename_i hu
    exact mul_nonpos_of_nonneg_of_nonpos (h₀ u) (le_of_not_ge hu)

private theorem weightedSignedSum_le (k : U → V → ℝ) (K : ℝ)
    (hK : ∀ S : Finset U, ∀ T : Finset V, (∑ u ∈ S, ∑ v ∈ T, k u v) ≤ K)
    (p : U → ℝ) (q : V → ℝ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp₀ : ∀ u, 0 ≤ p u) (hp₁ : ∀ u, p u ≤ P)
    (hq₀ : ∀ v, 0 ≤ q v) (hq₁ : ∀ v, q v ≤ Q) :
    (∑ u, p u * ∑ v, q v * k u v) ≤ P * Q * K := by
  let row (u : U) := ∑ v, q v * k u v
  let S := Finset.univ.filter (fun u => 0 ≤ row u)
  let col (v : V) := ∑ u ∈ S, k u v
  let T := Finset.univ.filter (fun v => 0 ≤ col v)
  have hrow : (∑ u, p u * row u) ≤ P * ∑ u ∈ S, row u := box_sum_le row p P hp₀ hp₁
  have hcol : (∑ v, q v * col v) ≤ Q * ∑ v ∈ T, col v := box_sum_le col q Q hq₀ hq₁
  have hswap : (∑ u ∈ S, row u) = ∑ v, q v * col v := by
    simp only [row, col, Finset.mul_sum]
    exact Finset.sum_comm
  calc
    _ ≤ P * ∑ u ∈ S, row u := hrow
    _ ≤ P * (Q * ∑ v ∈ T, col v) := by
      rw [hswap]
      exact mul_le_mul_of_nonneg_left hcol hP
    _ ≤ P * (Q * K) := by
      apply mul_le_mul_of_nonneg_left _ hP
      apply mul_le_mul_of_nonneg_left _ hQ
      change (∑ v ∈ T, ∑ u ∈ S, k u v) ≤ K
      rw [Finset.sum_comm]
      exact hK S T
    _ = _ := (mul_assoc _ _ _).symm

/-- E.9 in point-probability form. An unnormalized bound on all signed
rectangles bounds the expectation under independent finite laws. -/
theorem weightedRectangle_bias_le (k : U → V → ℝ) (K : ℝ)
    (hK : ∀ S : Finset U, ∀ T : Finset V, |∑ u ∈ S, ∑ v ∈ T, k u v| ≤ K)
    (p : U → ℝ) (q : V → ℝ) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp₀ : ∀ u, 0 ≤ p u) (hp₁ : ∀ u, p u ≤ P)
    (hq₀ : ∀ v, 0 ≤ q v) (hq₁ : ∀ v, q v ≤ Q) :
    |∑ u, p u * ∑ v, q v * k u v| ≤ P * Q * K := by
  rw [abs_le]
  refine ⟨?_, weightedSignedSum_le k K (fun S T => (abs_le.mp (hK S T)).2)
    p q P Q hP hQ hp₀ hp₁ hq₀ hq₁⟩
  have hneg := weightedSignedSum_le (fun u v => -k u v) K (fun S T => by
    simp only [Finset.sum_neg_distrib]
    linarith [(abs_le.mp (hK S T)).1])
    p q P Q hP hQ hp₀ hp₁ hq₀ hq₁
  simp only [mul_neg, Finset.sum_neg_distrib] at hneg
  linarith

private theorem weightedRectangle_upper_row_mass_le (k : U → V → ℝ) (K : ℝ)
    (hK : ∀ S : Finset U, ∀ T : Finset V, (∑ u ∈ S, ∑ v ∈ T, k u v) ≤ K)
    (p : FinDist U) (q : FinDist V) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ u, p.prob u ≤ P) (hq : ∀ v, q.prob v ≤ Q)
    (ε : ℝ) (hε : 0 < ε) :
    (∑ u ∈ Finset.univ.filter (fun u => ε < ∑ v, q.prob v * k u v), p.prob u) ≤
      P * Q * K / ε := by
  let row (u : U) := ∑ v, q.prob v * k u v
  let masked (u : U) := if ε < row u then p.prob u else 0
  have h₀ (u : U) : 0 ≤ masked u := by
    unfold masked
    split
    · exact p.nonneg u
    · rfl
  have h₁ (u : U) : masked u ≤ P := by
    unfold masked
    split
    · exact hp u
    · exact hP
  rw [Finset.sum_filter]
  apply (le_div_iff₀ hε).mpr
  calc
    _ = ∑ u, masked u * ε := Finset.sum_mul _ _ _
    _ ≤ ∑ u, masked u * row u := by
      refine Finset.sum_le_sum fun u _ => ?_
      unfold masked
      split
      · rename_i hu
        exact mul_le_mul_of_nonneg_left hu.le (p.nonneg u)
      · simp
    _ ≤ _ := weightedSignedSum_le k K hK masked q.prob P Q hP hQ h₀ h₁ q.nonneg hq

/-- E.10 in point-probability form. The marginal mass of rows whose signed
conditional expectation exceeds ε in magnitude is at most 2 P Q K / ε. -/
theorem weightedRectangle_bad_row_mass_le (k : U → V → ℝ) (K : ℝ)
    (hK : ∀ S : Finset U, ∀ T : Finset V, |∑ u ∈ S, ∑ v ∈ T, k u v| ≤ K)
    (p : FinDist U) (q : FinDist V) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ u, p.prob u ≤ P) (hq : ∀ v, q.prob v ≤ Q)
    (ε : ℝ) (hε : 0 < ε) :
    (∑ u ∈ Finset.univ.filter (fun u => ε < |∑ v, q.prob v * k u v|), p.prob u) ≤
      2 * (P * Q * K) / ε := by
  let row (u : U) := ∑ v, q.prob v * k u v
  have hpos := weightedRectangle_upper_row_mass_le k K (fun S T => (abs_le.mp (hK S T)).2)
    p q P Q hP hQ hp hq ε hε
  have hneg := weightedRectangle_upper_row_mass_le (fun u v => -k u v) K
    (fun S T => by
      simp only [Finset.sum_neg_distrib]
      linarith [(abs_le.mp (hK S T)).1])
    p q P Q hP hQ hp hq ε hε
  simp only [mul_neg, Finset.sum_neg_distrib] at hneg
  have hsplit (u : U) : (if ε < |row u| then p.prob u else 0) =
      (if ε < row u then p.prob u else 0) + (if ε < -row u then p.prob u else 0) := by
    by_cases h : 0 ≤ row u
    · have h' : ¬ ε < -row u := by linarith
      simp [abs_of_nonneg h, h']
    · have h' : ¬ ε < row u := by linarith [le_of_not_ge h]
      simp [abs_of_nonpos (le_of_not_ge h), h']
  rw [Finset.sum_filter]
  change (∑ u, if ε < |row u| then p.prob u else 0) ≤ _
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
  have h := add_le_add hpos hneg
  rw [← add_div, ← two_mul] at h
  exact h

/-- The actual inner-product encoding yields E.9 for its finite independent inputs. -/
theorem innerProductNoise_weighted_bias_le {b : ℕ} (p q : FinDist (BitString b))
    (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : ∀ u, p.prob u ≤ P)
    (hq : ∀ v, q.prob v ≤ Q) :
    |∑ u, p.prob u * ∑ v, q.prob v * (if innerProductNoise u v then (-1 : ℝ) else 1)| ≤
      P * Q * ((1 / Real.sqrt ((2 : ℝ) ^ b)) * ((2 : ℝ) ^ b) ^ 2) := by
  refine weightedRectangle_bias_le _ _ (fun S T => ?_) p.prob q.prob P Q hP hQ
    p.nonneg hp q.nonneg hq
  exact (div_le_iff₀ (by positivity)).mp (innerProduct_discrepancyAtMost b S T)

end
end
end QuantumMachineLearning.Papers.MassiveData26
