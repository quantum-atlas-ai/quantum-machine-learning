module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianBiasedFourier

/-!
# Forrelation interpolation bound in terms of Fourier layers

The normalization and leaf bound control each level of the mixed
derivative by the corresponding biased Fourier weight.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix MeasureTheory ProbabilityTheory Set
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (toSign)
open scoped Classical

noncomputable section
@[expose] public section

/-- The total biased Fourier weight over supports of a given degree. -/
def forrelationChainBiasedFourierWeight {N k L : ℕ}
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ)
    (μ : Fin (k + 1) → Fin N → ℝ) (hμ : ∀ j i, |μ j i| < 1) (l : ℕ) : ℝ :=
  ∑ J ∈ Finset.univ.filter (fun J : Fin (k + 1) → Finset (Fin N) => (∑ j, (J j).card) = l),
    |forrelationChainBiasedFourierCoefficient S w J μ hμ|

/-- The dimension, grouped leaf, and variance factors at a degree. -/
def forrelationFourierLevelFactor (N k l : ℕ) : ℝ :=
  forrelationGaussianDimensionFactor N k l * (4 * ((k : ℝ) + 1)) ^ (8 * l) * (2 : ℝ) ^ l

/-- The level factor with the extra decay on degrees that are not multiples
of the number of blocks. -/
def forrelationFourierRefinedLevelFactor (N k l : ℕ) : ℝ :=
  forrelationGaussianDimensionFactor N k l *
    ((4 * ((k : ℝ) + 1)) ^ (8 * l) * forrelationGaussianDegreeFactor N k l) * (2 : ℝ) ^ l

/-- The dimension, grouped leaf, and variance factors for an individual support. -/
def forrelationFourierSupportFactor {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N)) : ℝ :=
  ((4 * ((k : ℝ) + 1)) ^ (8 * ∑ j, (J j).card) *
    ((Real.sqrt (N : ℝ))⁻¹) ^ forrelationGaussianAdjacentMaxSum J) * (2 : ℝ) ^ (∑ j, (J j).card)

private theorem refined_level_factor_le {N k l : ℕ} (hN : 0 < N) :
    forrelationFourierRefinedLevelFactor N k l ≤ forrelationFourierLevelFactor N k l := by
  unfold forrelationFourierRefinedLevelFactor forrelationFourierLevelFactor
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by unfold forrelationGaussianDimensionFactor; positivity)
  exact mul_le_of_le_one_right (by positivity) (forrelation_gaussian_degree_factor_le_one hN)

private theorem dimension_nonneg (N k l : ℕ) : 0 ≤ forrelationGaussianDimensionFactor N k l := by
  unfold forrelationGaussianDimensionFactor
  positivity

private theorem group_by_degree {N k : ℕ} (c : (Fin (k + 1) → Finset (Fin N)) → ℝ) :
    (∑ J ∈ forrelationGaussianDerivativeSupports N k, forrelationFourierRefinedLevelFactor N k (∑ j, (J j).card) * c J) =
      ∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierRefinedLevelFactor N k l *
        ∑ J ∈ Finset.univ.filter (fun J => (∑ j, (J j).card) = l), c J := by
  let d (J : Fin (k + 1) → Finset (Fin N)) := ∑ j, (J j).card
  have hmap : ∀ J ∈ forrelationGaussianDerivativeSupports N k, d J ∈ Finset.Icc (k + 1) ((k + 1) * k) := by
    intro J hJ
    simpa [d, forrelationGaussianDerivativeSupports] using hJ
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mul_sum]
  have he : (forrelationGaussianDerivativeSupports N k).filter (fun J => d J = l) =
      Finset.univ.filter (fun J => d J = l) := by
    ext J
    simp only [forrelationGaussianDerivativeSupports, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((k + 1 ≤ d J ∧ d J ≤ (k + 1) * k) ∧ d J = l) ↔ d J = l
    exact ⟨And.right, fun h => ⟨by simpa only [h] using Finset.mem_Icc.mp hl, h⟩⟩
  refine Finset.sum_congr he ?_
  intro J hJ
  change forrelationFourierRefinedLevelFactor N k (d J) * c J = _
  have hd : d J = l := (Finset.mem_filter.mp hJ).2
  rw [hd]

private theorem mixed_derivative_abs_le_of_grouped_bound {N k L : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (t : Fin k → ℝ)
    (ht : ∀ q, 0 < t q ∧ t q ≤ 1) (B : ℝ) (A : (Fin (k + 1) → Finset (Fin N)) → ℝ)
    (hgroup : ∀ J record,
      forrelationGaussianDimensionFactor N k (∑ j, (J j).card) *
        |forrelationGaussianGroupedWeight H t J J record| ≤ A J)
    (hB : ∀ μ (hμ : ∀ j i, |μ j i| ≤ 1 / 2), (∑ J ∈ forrelationGaussianDerivativeSupports N k,
      A J * (2 : ℝ) ^ (∑ j, (J j).card) *
        |forrelationChainBiasedFourierCoefficient S w J μ (fun j i => (hμ j i).trans_lt (by norm_num))|) ≤ B) :
    |forrelationTimeDerivatives (forrelationGaussianChainPolynomialMean H S w) (List.finRange k) t| ≤ B := by
  let γ := Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin N))
  let D := forrelationGaussianDerivativeSupports N k
  let d (J : Fin (k + 1) → Finset (Fin N)) := ∑ j, (J j).card
  let μ (record : Fin k → EuclideanSpace ℝ (Fin N)) := forrelationGaussianMeans H (forrelationScaledRows t record)
  let v (J : Fin (k + 1) → Finset (Fin N)) (record : Fin k → EuclideanSpace ℝ (Fin N)) :=
    forrelationChainFourierPartial S w J (μ record) * forrelationGaussianGroupedWeight H t J J record
  have hμ record := forrelation_gaussian_means_abs_le_half hk H (forrelationScaledRows t record)
  have hI (J : Fin (k + 1) → Finset (Fin N)) : Integrable (v J) γ :=
    forrelation_gaussian_polynomial_group_integrable hN H S w J t (fun q => (ht q).1.le)
  rw [forrelation_gaussian_polynomial_grouped_derivative hN hk H horth S w t (fun q => (ht q).1)]
  change |∑ J ∈ D, forrelationGaussianDimensionFactor N k (d J) * ∫ record, v J record ∂γ| ≤ _
  calc
    _ ≤ ∑ J ∈ D, forrelationGaussianDimensionFactor N k (d J) * ∫ record, |v J record| ∂γ := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun J _ => ?_)
      rw [abs_mul, abs_of_nonneg (dimension_nonneg ..)]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (dimension_nonneg ..)
    _ = ∫ record, (∑ J ∈ D, forrelationGaussianDimensionFactor N k (d J) * |v J record|) ∂γ := by
      rw [integral_finsetSum D (fun J _ => (hI J).abs.const_mul _)]
      simp only [integral_const_mul]
    _ ≤ ∫ _, B ∂γ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => ?_)
        (integrable_const _) (ae_of_all _ fun record => ?_)
      · exact mul_nonneg (dimension_nonneg ..) (abs_nonneg _)
      · let c (J : Fin (k + 1) → Finset (Fin N)) :=
          |forrelationChainBiasedFourierCoefficient S w J (μ record)
            (fun j i => (hμ record j i).trans_lt (by norm_num))|
        calc
          _ ≤ ∑ J ∈ D, A J * (2 : ℝ) ^ d J * c J := by
            refine Finset.sum_le_sum fun J _ => ?_
            dsimp only [v, c]
            rw [abs_mul, mul_comm |forrelationChainFourierPartial S w J (μ record)|, ← mul_assoc, mul_assoc (A J)]
            exact mul_le_mul (hgroup J record)
              (forrelation_chain_fourier_partial_abs_le S w J (μ record) (hμ record))
              (abs_nonneg _) ((mul_nonneg (dimension_nonneg ..) (abs_nonneg _)).trans (hgroup J record))
          _ ≤ _ := hB (μ record) (hμ record)
    _ = _ := by simp [γ, integral_const]

/-- A simultaneous bound on biased Fourier coefficients with dimension
factors from their individual supports bounds the mixed derivative in (5.3). -/
theorem forrelation_gaussian_mixed_derivative_abs_le_support_fourier_weight {N k L : ℕ}
    (hN : 0 < N) (hk : 0 < k) (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (t : Fin k → ℝ)
    (ht : ∀ q, 0 < t q ∧ t q ≤ 1) (B : ℝ)
    (hB : ∀ μ (hμ : ∀ j i, |μ j i| ≤ 1 / 2), (∑ J ∈ forrelationGaussianDerivativeSupports N k,
      forrelationFourierSupportFactor J *
        |forrelationChainBiasedFourierCoefficient S w J μ (fun j i => (hμ j i).trans_lt (by norm_num))|) ≤ B) :
    |forrelationTimeDerivatives (forrelationGaussianChainPolynomialMean H S w) (List.finRange k) t| ≤ B := by
  refine mixed_derivative_abs_le_of_grouped_bound hN hk H horth S w t ht B
    (fun J => (4 * ((k : ℝ) + 1)) ^ (8 * ∑ j, (J j).card) *
      ((Real.sqrt (N : ℝ))⁻¹) ^ forrelationGaussianAdjacentMaxSum J) ?_ hB
  intro J record
  rw [mul_comm]
  exact forrelation_gaussian_grouped_weight_abs_le_by_adjacent_max hN hk H hflat t
    (fun q => ⟨(ht q).1.le, (ht q).2⟩) (fun _ => Finset.Subset.rfl) record

/-- A simultaneous bound on all biased levels bounds the mixed time derivative
with extra decay for degrees not divisible by the number of blocks. -/
theorem forrelation_gaussian_mixed_derivative_abs_le_refined_fourier_weight {N k L : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (t : Fin k → ℝ)
    (ht : ∀ q, 0 < t q ∧ t q ≤ 1) (B : ℝ)
    (hB : ∀ μ (hμ : ∀ j i, |μ j i| ≤ 1 / 2),
      (∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierRefinedLevelFactor N k l *
        forrelationChainBiasedFourierWeight S w μ (fun j i => (hμ j i).trans_lt (by norm_num)) l) ≤ B) :
    |forrelationTimeDerivatives (forrelationGaussianChainPolynomialMean H S w) (List.finRange k) t| ≤ B := by
  refine mixed_derivative_abs_le_of_grouped_bound hN hk H horth S w t ht B
    (fun J => forrelationGaussianDimensionFactor N k (∑ j, (J j).card) *
      ((4 * ((k : ℝ) + 1)) ^ (8 * ∑ j, (J j).card) * forrelationGaussianDegreeFactor N k (∑ j, (J j).card))) ?_ ?_
  · intro J record
    exact mul_le_mul_of_nonneg_left
      (forrelation_gaussian_grouped_weight_abs_le_with_degree_factor hN hk H hflat t
        (fun q => ⟨(ht q).1.le, (ht q).2⟩) (fun _ => Finset.Subset.rfl) record)
      (dimension_nonneg ..)
  · intro μ hμ
    let c (J : Fin (k + 1) → Finset (Fin N)) :=
      |forrelationChainBiasedFourierCoefficient S w J μ (fun j i => (hμ j i).trans_lt (by norm_num))|
    change (∑ J ∈ forrelationGaussianDerivativeSupports N k, forrelationFourierRefinedLevelFactor N k (∑ j, (J j).card) *
      c J) ≤ B
    rw [group_by_degree c]
    exact hB μ hμ

private theorem positive_gap_le_of_mixed_bound {N k L : ℕ} (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (B : ℝ)
    (hB : ∀ t : Fin k → ℝ, (∀ q, 0 < t q ∧ t q ≤ 1) →
      |forrelationTimeDerivatives (forrelationGaussianChainPolynomialMean H S w) (List.finRange k) t| ≤ B) :
    |(forrelationGaussianPositive H k).expect (fun z => forrelationChainPolynomial S w (fun j i => toSign (z j i))) -
        forrelationChainPolynomial S w (fun _ _ => 0)| ≤ B := by
  let : IsProbabilityMeasure (forrelationTimeCube k) := ⟨by
    simp [forrelationTimeCube, Measure.pi_univ, Real.volume_Ioc]⟩
  have ht : ∀ᵐ t ∂(forrelationTimeCube k), ∀ j : Fin k, 0 < t j ∧ t j ≤ 1 := by
    rw [forrelationTimeCube, ← Measure.restrict_pi_pi]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ : Fin k => measurableSet_Ioc))] with t ht j
    exact ht j (mem_univ j)
  rw [← forrelation_gaussian_chain_polynomial_integral_derivative hk H horth S w]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _, B ∂(forrelationTimeCube k) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
      filter_upwards [ht] with t ht
      exact hB t ht
    _ = _ := by simp [integral_const]

/-- The interpolation gap with the dimension factor of each individual Fourier support. -/
theorem forrelation_gaussian_positive_gap_le_support_fourier_weight {N k L : ℕ}
    (hN : 0 < N) (hk : 0 < k) (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (B : ℝ)
    (hB : ∀ μ (hμ : ∀ j i, |μ j i| ≤ 1 / 2), (∑ J ∈ forrelationGaussianDerivativeSupports N k,
      forrelationFourierSupportFactor J *
        |forrelationChainBiasedFourierCoefficient S w J μ (fun j i => (hμ j i).trans_lt (by norm_num))|) ≤ B) :
    |(forrelationGaussianPositive H k).expect (fun z => forrelationChainPolynomial S w (fun j i => toSign (z j i))) -
        forrelationChainPolynomial S w (fun _ _ => 0)| ≤ B :=
  positive_gap_le_of_mixed_bound hk H horth S w B (fun t ht =>
    forrelation_gaussian_mixed_derivative_abs_le_support_fourier_weight hN hk H horth hflat S w t ht B hB)

/-- The positive-law expectation differs from the polynomial's uniform
constant by at most the weighted biased levels with the extra dimension decay. -/
theorem forrelation_gaussian_positive_gap_le_refined_fourier_weight {N k L : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (B : ℝ)
    (hB : ∀ μ (hμ : ∀ j i, |μ j i| ≤ 1 / 2),
      (∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierRefinedLevelFactor N k l *
        forrelationChainBiasedFourierWeight S w μ (fun j i => (hμ j i).trans_lt (by norm_num)) l) ≤ B) :
    |(forrelationGaussianPositive H k).expect (fun z => forrelationChainPolynomial S w (fun j i => toSign (z j i))) -
        forrelationChainPolynomial S w (fun _ _ => 0)| ≤ B :=
  positive_gap_le_of_mixed_bound hk H horth S w B (fun t ht =>
    forrelation_gaussian_mixed_derivative_abs_le_refined_fourier_weight hN hk H horth hflat S w t ht B hB)

private theorem refined_fourier_sum_le {N k L : ℕ} (hN : 0 < N)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ)
    (μ : Fin (k + 1) → Fin N → ℝ) (hμ : ∀ j i, |μ j i| < 1) :
    (∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierRefinedLevelFactor N k l *
      forrelationChainBiasedFourierWeight S w μ hμ l) ≤
    ∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor N k l *
      forrelationChainBiasedFourierWeight S w μ hμ l := by
  apply Finset.sum_le_sum
  intro l _
  apply mul_le_mul_of_nonneg_right (refined_level_factor_le hN)
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The mixed derivative bound with the original degree weights of Theorem 3.2. -/
theorem forrelation_gaussian_mixed_derivative_abs_le_fourier_weight {N k L : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (t : Fin k → ℝ)
    (ht : ∀ q, 0 < t q ∧ t q ≤ 1) (B : ℝ)
    (hB : ∀ μ (hμ : ∀ j i, |μ j i| ≤ 1 / 2),
      (∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor N k l *
        forrelationChainBiasedFourierWeight S w μ (fun j i => (hμ j i).trans_lt (by norm_num)) l) ≤ B) :
    |forrelationTimeDerivatives (forrelationGaussianChainPolynomialMean H S w) (List.finRange k) t| ≤ B := by
  refine forrelation_gaussian_mixed_derivative_abs_le_refined_fourier_weight hN hk H horth hflat S w t ht B ?_
  intro μ hμ
  exact (refined_fourier_sum_le hN S w μ _).trans (hB μ hμ)

/-- The positive-law expectation bound with the original degree weights of Theorem 3.2. -/
theorem forrelation_gaussian_positive_gap_le_fourier_weight {N k L : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (B : ℝ)
    (hB : ∀ μ (hμ : ∀ j i, |μ j i| ≤ 1 / 2),
      (∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor N k l *
        forrelationChainBiasedFourierWeight S w μ (fun j i => (hμ j i).trans_lt (by norm_num)) l) ≤ B) :
    |(forrelationGaussianPositive H k).expect (fun z => forrelationChainPolynomial S w (fun j i => toSign (z j i))) -
        forrelationChainPolynomial S w (fun _ _ => 0)| ≤ B := by
  refine forrelation_gaussian_positive_gap_le_refined_fourier_weight hN hk H horth hflat S w B ?_
  intro μ hμ
  exact (refined_fourier_sum_le hN S w μ _).trans (hB μ hμ)


end
end
end QuantumMachineLearning.Papers.MassiveData26
