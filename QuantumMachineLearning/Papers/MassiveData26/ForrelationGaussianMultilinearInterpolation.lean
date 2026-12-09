module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianCharacterInterpolation
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianVector
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Ring

/-!
# Interpolation on the two Forrelation blocks

The projections are the same two blocks as in Figure 1. Same-block
ordered pairs have zero inner product. Each cross-block pair occurs
in both orders, giving the coefficient in Lemma 4.1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- A multilinear character of two smoothed Forrelation blocks. -/
def forrelationSmoothedBlockCharacter {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) (x : Row (Fin N)) : ℝ :=
  (∏ i ∈ A, forrelationGaussianPhi (x i)) *
    ∏ j ∈ B, forrelationGaussianPhi (forrelationGaussianRight H x j)

/-- The mixed derivative of the character, with the two density
factors introduced by the Gaussian smoothing. -/
def forrelationSmoothedBlockMixed {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (x : Row (Fin N)) : ℝ :=
  gaussDensity (x i) * gaussDensity (forrelationGaussianRight H x j) *
    forrelationSmoothedBlockCharacter H (A.erase i) (B.erase j) x

private theorem erase_disjSum_left {N : ℕ} (A B : Finset (Fin N)) (i : Fin N) :
    (A.disjSum B).erase (Sum.inl i) = (A.erase i).disjSum B := by
  ext k
  cases k <;> simp [Finset.mem_erase]

private theorem erase_disjSum_right {N : ℕ} (A B : Finset (Fin N)) (j : Fin N) :
    (A.disjSum B).erase (Sum.inr j) = A.disjSum (B.erase j) := by
  ext k
  cases k <;> simp [Finset.mem_erase]

private theorem character_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (A B : Finset (Fin N))
    (x : Row (Fin N)) :
    forrelationSmoothedCharacter (forrelationGaussianPairDirection H) (A.disjSum B) x =
      forrelationSmoothedBlockCharacter H A B x := by
  simp only [forrelationSmoothedCharacter, forrelationSmoothedBlockCharacter, Finset.prod_disjSum,
    forrelation_pair_direction_inl, forrelation_pair_direction_inr]

private theorem mixed_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (A B : Finset (Fin N))
    (i j : Fin N) (x : Row (Fin N)) :
    forrelationSmoothedCharacterPair (forrelationGaussianPairDirection H) (A.disjSum B)
      (Sum.inl i) (Sum.inr j) x = forrelationSmoothedBlockMixed H A B i j x := by
  simp only [forrelationSmoothedCharacterPair, forrelationSmoothedBlockMixed, erase_disjSum_left,
    erase_disjSum_right, forrelation_pair_direction_inl, forrelation_pair_direction_inr, character_eq]

/-- Lemma 4.1 for a character on the actual orthogonal Gaussian blocks
of Figure 1. The proof applies to every positive interpolation time. -/
theorem forrelation_gaussian_block_character_interpolation {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (A B : Finset (Fin N)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x, forrelationSmoothedBlockCharacter H A B (Real.sqrt r • x)
      ∂(stdGaussian (Row (Fin N))))
      ((1 + t)⁻¹ * ∑ i ∈ A, ∑ j ∈ B, H i j *
        ∫ x, forrelationSmoothedBlockMixed H A B i j (Real.sqrt t • x)
          ∂(stdGaussian (Row (Fin N)))) t := by
  let u := forrelationGaussianPairDirection H
  let S := A.disjSum B
  let P := stdGaussian (Row (Fin N))
  let r := Real.sqrt t
  let F (i j : Fin N ⊕ Fin N) : ℝ := inner ℝ (u i) (u j) *
    ∫ x, forrelationSmoothedCharacterPair u S i j (r • x) ∂P
  let G (i j : Fin N) : ℝ := H i j * ∫ x, forrelationSmoothedBlockMixed H A B i j (r • x) ∂P
  have hcross (i j : Fin N) : F (Sum.inl i) (Sum.inr j) = G i j := by
    simp only [F, G, u, S, forrelation_pair_direction_cross, mixed_eq]
  have hsymm (i j : Fin N ⊕ Fin N) : F i j = F j i := by
    unfold F
    rw [real_inner_comm (u j) (u i)]
    simp_rw [forrelation_smoothedCharacterPair_comm u S i j]
  have hleft (i : Fin N) : (∑ j ∈ S.erase (Sum.inl i), F (Sum.inl i) j) = ∑ j ∈ B, G i j := by
    change (∑ j ∈ (A.disjSum B).erase (Sum.inl i), F (Sum.inl i) j) = _
    rw [erase_disjSum_left, Finset.sum_disjSum]
    have hz : ∑ j ∈ A.erase i, F (Sum.inl i) (Sum.inl j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [F, u, forrelation_pair_direction_orth_left H hne, zero_mul]
    simp only [hz, zero_add, hcross]
  have hright (j : Fin N) : (∑ i ∈ S.erase (Sum.inr j), F (Sum.inr j) i) = ∑ i ∈ A, G i j := by
    change (∑ i ∈ (A.disjSum B).erase (Sum.inr j), F (Sum.inr j) i) = _
    rw [erase_disjSum_right, Finset.sum_disjSum]
    have hz : ∑ i ∈ B.erase j, F (Sum.inr j) (Sum.inr i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
      simp only [F, u, forrelation_pair_direction_orth_right H horth hne, zero_mul]
    simp only [hz, add_zero]
    exact Finset.sum_congr rfl (fun i _ => (hsymm _ _).trans (hcross i j))
  have hsum : (∑ i ∈ S, ∑ j ∈ S.erase i, F i j) = 2 * ∑ i ∈ A, ∑ j ∈ B, G i j := by
    have hsplit := Finset.sum_disjSum A B (fun i => ∑ j ∈ S.erase i, F i j)
    change (∑ i ∈ S, ∑ j ∈ S.erase i, F i j) = _ at hsplit
    rw [hsplit]
    simp only [hleft, hright, two_mul]
    congr 1
    exact Finset.sum_comm
  have h := forrelation_gaussian_character_interpolation u (forrelation_pair_direction_unit H horth) S ht
  change HasDerivAt _ (((2 : ℝ) * (1 + t))⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, F i j) t at h
  rw [hsum, _root_.mul_inv_rev] at h
  have hcoef : (1 + t)⁻¹ * (2 : ℝ)⁻¹ * (2 * ∑ i ∈ A, ∑ j ∈ B, G i j) =
      (1 + t)⁻¹ * ∑ i ∈ A, ∑ j ∈ B, G i j := by ring
  rw [hcoef] at h
  simpa only [u, S, character_eq, G, P, r] using h


/-- A multilinear polynomial given by its finitely many character
coefficients, evaluated on the two smoothed blocks. -/
def forrelationSmoothedBlockPolynomial {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Finset (Fin N) × Finset (Fin N))) (w : Finset (Fin N) × Finset (Fin N) → ℝ)
    (x : Row (Fin N)) : ℝ :=
  ∑ p ∈ T, w p * forrelationSmoothedBlockCharacter H p.1 p.2 x

/-- The mixed partial of the multilinear polynomial evaluated on the
smoothed blocks, multiplied by the two normal densities. -/
def forrelationSmoothedBlockPolynomialMixed {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Finset (Fin N) × Finset (Fin N))) (w : Finset (Fin N) × Finset (Fin N) → ℝ)
    (i j : Fin N) (x : Row (Fin N)) : ℝ :=
  ∑ p ∈ T, if i ∈ p.1 ∧ j ∈ p.2 then w p * forrelationSmoothedBlockMixed H p.1 p.2 i j x else 0

/-- The smoothed two-block character is continuous. -/
theorem forrelation_smoothedBlockCharacter_continuous {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) : Continuous (forrelationSmoothedBlockCharacter H A B) := by
  rw [← funext (character_eq H A B)]
  exact forrelation_smoothedCharacter_continuous _ _

/-- The smoothed two-block character is bounded by one in absolute value. -/
theorem forrelation_smoothedBlockCharacter_abs_le_one {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) (x : Row (Fin N)) : |forrelationSmoothedBlockCharacter H A B x| ≤ 1 := by
  rw [← character_eq]
  exact forrelation_smoothedCharacter_abs_le_one _ _ _

/-- The smoothed mixed-coordinate factor is continuous. -/
theorem forrelation_smoothedBlockMixed_continuous {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) : Continuous (forrelationSmoothedBlockMixed H A B i j) := by
  rw [← funext (mixed_eq H A B i j)]
  exact forrelation_smoothedCharacterPair_continuous _ _ _ _

/-- The smoothed mixed-coordinate factor is bounded by one in absolute value. -/
theorem forrelation_smoothedBlockMixed_abs_le_one {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (x : Row (Fin N)) : |forrelationSmoothedBlockMixed H A B i j x| ≤ 1 := by
  rw [← mixed_eq]
  exact forrelation_smoothedCharacterPair_abs_le_one _ _ _ _ _

private theorem block_character_integrable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) (r : ℝ) :
    Integrable (fun x => forrelationSmoothedBlockCharacter H A B (r • x))
      (stdGaussian (Row (Fin N))) := by
  exact Integrable.of_bound
    ((forrelation_smoothedBlockCharacter_continuous H A B).comp
      (by fun_prop)).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x => forrelation_smoothedBlockCharacter_abs_le_one H A B (r • x))

private theorem block_mixed_integrable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (r : ℝ) :
    Integrable (fun x => forrelationSmoothedBlockMixed H A B i j (r • x))
      (stdGaussian (Row (Fin N))) := by
  exact Integrable.of_bound
    ((forrelation_smoothedBlockMixed_continuous H A B i j).comp
      (by fun_prop)).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x => forrelation_smoothedBlockMixed_abs_le_one H A B i j (r • x))

/-- Bansal–Sinha Lemma 4.1. Differentiate the expectation of a
multilinear polynomial on the two smoothed orthogonal Gaussian blocks. -/
theorem forrelation_gaussian_multilinear_interpolation {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (T : Finset (Finset (Fin N) × Finset (Fin N))) (w : Finset (Fin N) × Finset (Fin N) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x, forrelationSmoothedBlockPolynomial H T w (Real.sqrt r • x)
      ∂(stdGaussian (Row (Fin N))))
      ((1 + t)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, H i j *
        ∫ x, forrelationSmoothedBlockPolynomialMixed H T w i j (Real.sqrt t • x)
          ∂(stdGaussian (Row (Fin N)))) t := by
  let P := stdGaussian (Row (Fin N))
  let r := Real.sqrt t
  let α := (1 + t)⁻¹
  let m (p : Finset (Fin N) × Finset (Fin N)) (i j : Fin N) (x : Row (Fin N)) : ℝ :=
    if i ∈ p.1 ∧ j ∈ p.2 then w p * forrelationSmoothedBlockMixed H p.1 p.2 i j (r • x) else 0
  let R p i j := H i j * ∫ x, m p i j x ∂P
  have hm (p : Finset (Fin N) × Finset (Fin N)) (i j : Fin N) : Integrable (m p i j) P := by
    by_cases hp : i ∈ p.1 ∧ j ∈ p.2
    · simpa only [m, ite_eq_left hp] using (block_mixed_integrable H p.1 p.2 i j r).const_mul (w p)
    · simp [m, hp]
  have hR (p : Finset (Fin N) × Finset (Fin N)) (i j : Fin N) (hi : i ∈ p.1) (hj : j ∈ p.2) :
      R p i j = H i j * (w p * ∫ x, forrelationSmoothedBlockMixed H p.1 p.2 i j (r • x) ∂P) := by
    simp only [R, m, ite_eq_left (And.intro hi hj), integral_const_mul]
  have hz (p : Finset (Fin N) × Finset (Fin N)) (i j : Fin N) (hp : ¬ (i ∈ p.1 ∧ j ∈ p.2)) :
      R p i j = 0 := by simp [R, m, hp]
  have hext (p : Finset (Fin N) × Finset (Fin N)) :
      (∑ i ∈ p.1, ∑ j ∈ p.2, R p i j) = ∑ i, ∑ j, R p i j := by
    calc
      _ = ∑ i ∈ p.1, ∑ j, R p i j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hz p i j (fun hp => hj hp.2))
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        exact Finset.sum_eq_zero (fun j _ => hz p i j (fun hp => hi hp.1))
  have hswap : (∑ p ∈ T, ∑ i, ∑ j, R p i j) = ∑ i, ∑ j, ∑ p ∈ T, R p i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have hcollapse (i j : Fin N) :
      (∑ p ∈ T, R p i j) = H i j *
        ∫ x, forrelationSmoothedBlockPolynomialMixed H T w i j (r • x) ∂P := by
    simp only [R, ← Finset.mul_sum, forrelationSmoothedBlockPolynomialMixed]
    rw [← integral_finsetSum _ (fun p _ => hm p i j)]
  have hderiv := HasDerivAt.fun_sum (u := T) (fun p _ =>
    (forrelation_gaussian_block_character_interpolation H horth p.1 p.2 ht).const_mul (w p))
  have hfun (s : ℝ) :
      (∫ x, forrelationSmoothedBlockPolynomial H T w (Real.sqrt s • x) ∂P) =
        ∑ p ∈ T, w p * ∫ x, forrelationSmoothedBlockCharacter H p.1 p.2 (Real.sqrt s • x) ∂P := by
    unfold forrelationSmoothedBlockPolynomial
    rw [integral_finsetSum _ (fun p _ => (block_character_integrable H p.1 p.2 _).const_mul (w p))]
    simp only [integral_const_mul, P]
  have hc :
      (∑ p ∈ T, w p * (α * ∑ i ∈ p.1, ∑ j ∈ p.2, H i j *
        ∫ x, forrelationSmoothedBlockMixed H p.1 p.2 i j (r • x) ∂P)) =
        α * ∑ i, ∑ j, H i j * ∫ x, forrelationSmoothedBlockPolynomialMixed H T w i j (r • x) ∂P := by
    calc
      _ = α * ∑ p ∈ T, ∑ i, ∑ j, R p i j := by
        simp_rw [← hext]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hR p i j hi hj]
        ring
      _ = _ := by
        rw [hswap]
        simp_rw [hcollapse]
  change HasDerivAt (fun s => ∫ x, forrelationSmoothedBlockPolynomial H T w (Real.sqrt s • x) ∂P)
    (α * ∑ i, ∑ j, H i j * ∫ x, forrelationSmoothedBlockPolynomialMixed H T w i j (r • x) ∂P) t
  rw [funext hfun, ← hc]
  exact hderiv

end
end
end QuantumMachineLearning.Papers.MassiveData26
