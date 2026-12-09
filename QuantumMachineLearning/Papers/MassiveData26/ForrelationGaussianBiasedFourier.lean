module

public import QuantumMachineLearning.Papers.MassiveData26.BiasedFourierRestrictions
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianGroupedDerivative

/-!
# Biased Fourier coefficients of the interpolated polynomial

For a multilinear polynomial, the coefficient under independent signs
is the sum of the monomials containing the selected support, evaluated
after deleting that support, times the product of its standard deviations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (toSign)
open Matrix MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section
@[expose] public section

private theorem variance_pos {μ : ℝ} (hμ : |μ| < 1) : 0 < 1 - μ ^ 2 := by
  have h := pow_lt_pow_left₀ hμ (abs_nonneg μ) (by decide : (2 : ℕ) ≠ 0)
  rwa [sq_abs, one_pow, ← sub_pos] at h

private theorem local_moment (μ : ℝ) (hμ : |μ| < 1)
    (tested present : Prop) [Decidable tested] [Decidable present] :
    (forrelationRoundSign μ hμ.le).expect
      (fun x => (if present then toSign x else 1) * forrelationFourierFactor μ tested x) =
      if tested then (if present then Real.sqrt (1 - μ ^ 2) else 0) else (if present then μ else 1) := by
  have hs := Real.sqrt_pos.mpr (variance_pos hμ)
  have hsq := Real.sq_sqrt (variance_pos hμ).le
  by_cases ht : tested <;> by_cases hp : present <;>
    simp [ht, hp, forrelationFourierFactor, toSign, FinDist.expect, forrelationRoundSign] <;>
    field_simp <;> ring_nf
  all_goals nlinarith [hsq]

private theorem monomial_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (hμ : ∀ i, |μ i| < 1) (S J : Finset ι) :
    forrelationProductFourierCoefficient μ hμ (fun x => ∏ i ∈ S, toSign (x i)) J =
      if J ⊆ S then (∏ i ∈ J, Real.sqrt (1 - μ i ^ 2)) * ∏ i ∈ S \ J, μ i else 0 := by
  unfold forrelationProductFourierCoefficient
  simp_rw [← Finset.prod_ite_mem_eq S, ← Finset.prod_mul_distrib]
  let m (i : ι) (x : Bool) : ℝ := (forrelationRoundSign (μ i) (hμ i).le).prob x *
    ((if i ∈ S then toSign x else 1) * forrelationFourierFactor (μ i) (i ∈ J) x)
  change (∑ x : ι → Bool, ∏ i, m i (x i)) = _
  rw [← Fintype.prod_sum m]
  have hmodes : (∏ i, ∑ x : Bool, m i x) =
      ∏ i, if i ∈ J then (if i ∈ S then Real.sqrt (1 - μ i ^ 2) else 0) else (if i ∈ S then μ i else 1) := by
    apply Finset.prod_congr rfl
    intro i _
    exact local_moment (μ i) (hμ i) (i ∈ J) (i ∈ S)
  rw [hmodes]
  by_cases hsub : J ⊆ S
  · rw [ite_eq_left hsub, ← Finset.prod_ite_mem_eq J, ← Finset.prod_ite_mem_eq (S \ J), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hj : i ∈ J
    · simp [hj, hsub hj]
    · simp [hj, Finset.mem_sdiff]
  · obtain ⟨i, hj, hs⟩ := Finset.not_subset.mp hsub
    rw [ite_eq_right hsub]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hj, hs])

/-- The coefficient of a finite multilinear sum, with the variance factors
outside the sum over monomials containing the tested support. -/
theorem forrelation_product_fourier_coefficient_multilinear {ι L : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype L]
    (μ : ι → ℝ) (hμ : ∀ i, |μ i| < 1) (S : L → Finset ι) (w : L → ℝ) (J : Finset ι) :
    forrelationProductFourierCoefficient μ hμ (fun x => ∑ a, w a * ∏ i ∈ S a, toSign (x i)) J =
      (∏ i ∈ J, Real.sqrt (1 - μ i ^ 2)) *
        ∑ a ∈ Finset.univ.filter (fun a => J ⊆ S a), w a * ∏ i ∈ S a \ J, μ i := by
  have hadd : forrelationProductFourierCoefficient μ hμ
      (fun x => ∑ a, w a * ∏ i ∈ S a, toSign (x i)) J =
      ∑ a, w a * forrelationProductFourierCoefficient μ hμ (fun x => ∏ i ∈ S a, toSign (x i)) J := by
    unfold forrelationProductFourierCoefficient
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hadd]
  simp only [monomial_coefficient, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

/-- The flat support of a blockwise character. -/
def forrelationBlockSupport {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N)) :
    Finset (Σ _ : Fin (k + 1), Fin N) :=
  Finset.univ.sigma J

private theorem blockSupport_subset {N k : ℕ} (S J : Fin (k + 1) → Finset (Fin N)) :
    forrelationBlockSupport J ⊆ forrelationBlockSupport S ↔ ∀ j, J j ⊆ S j := by
  simp only [forrelationBlockSupport, Finset.subset_iff, Finset.mem_sigma, Finset.mem_univ, true_and]
  constructor
  · exact fun h j i hi => @h ⟨j, i⟩ hi
  · exact fun h a ha => h a.1 ha

private theorem blockSupport_sdiff {N k : ℕ} (S J : Fin (k + 1) → Finset (Fin N)) :
    forrelationBlockSupport S \ forrelationBlockSupport J =
      forrelationBlockSupport (fun j => S j \ J j) := by
  ext a
  simp [forrelationBlockSupport, Finset.mem_sigma, Finset.mem_sdiff]

/-- The polynomial's biased coefficient at the flattened block support. -/
def forrelationChainBiasedFourierCoefficient {N k L : ℕ}
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (J : Fin (k + 1) → Finset (Fin N))
    (μ : Fin (k + 1) → Fin N → ℝ) (hμ : ∀ j i, |μ j i| < 1) : ℝ :=
  forrelationProductFourierCoefficient (fun a : Σ _ : Fin (k + 1), Fin N => μ a.1 a.2)
    (fun a => hμ a.1 a.2)
    (fun x => forrelationChainPolynomial S w (fun j i => toSign (x ⟨j, i⟩)))
    (forrelationBlockSupport J)

/-- The normalization relating the coordinate partial to the Fourier coefficient. -/
def forrelationChainVarianceRoot {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N))
    (μ : Fin (k + 1) → Fin N → ℝ) : ℝ :=
  ∏ j, ∏ i ∈ J j, Real.sqrt (1 - μ j i ^ 2)

/-- The partial in (5.3) is the biased Fourier coefficient divided by the
standard deviations in the selected support. -/
theorem forrelation_chain_biased_fourier_coefficient_eq {N k L : ℕ}
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (J : Fin (k + 1) → Finset (Fin N))
    (μ : Fin (k + 1) → Fin N → ℝ) (hμ : ∀ j i, |μ j i| < 1) :
    forrelationChainBiasedFourierCoefficient S w J μ hμ =
      forrelationChainVarianceRoot J μ * forrelationChainFourierPartial S w J μ := by
  unfold forrelationChainBiasedFourierCoefficient
  have he (x : (Σ _ : Fin (k + 1), Fin N) → Bool) :
      forrelationChainPolynomial S w (fun j i => toSign (x ⟨j, i⟩)) =
        ∑ a, w a * ∏ i ∈ forrelationBlockSupport (S a), toSign (x i) := by
    simp only [forrelationChainPolynomial, forrelationChainCharacter, forrelationBlockSupport, Finset.prod_sigma]
  simp_rw [he]
  rw [forrelation_product_fourier_coefficient_multilinear _ _ (fun a => forrelationBlockSupport (S a)) w]
  simp only [blockSupport_subset, blockSupport_sdiff]
  simp only [forrelationChainVarianceRoot, forrelationChainFourierPartial, forrelationChainCharacter,
    forrelationBlockSupport, Finset.prod_sigma]

/-- Gaussian interpolation stays in the half-bias cube for a chain with at least one link. -/
theorem forrelation_gaussian_means_abs_le_half {N k : ℕ} (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    ∀ j i, |forrelationGaussianMeans H record j i| ≤ 1 / 2 := by
  intro j i
  unfold forrelationGaussianMeans forrelationChainedMeans
  rw [abs_mul]
  split_ifs with h₁ h₂
  · exact (mul_le_mul (forrelationGaussianPhi_abs_le _) (forrelationGaussianPhi_abs_le _)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · simpa using forrelationGaussianPhi_abs_le (record ⟨j.val, h₁⟩ i)
  · simpa using forrelationGaussianPhi_abs_le
      (forrelationGaussianRight H (record ⟨j.val - 1, by omega⟩) i)
  · exfalso
    omega

private theorem one_half_le_varianceRoot {μ : ℝ} (hμ : |μ| ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ Real.sqrt (1 - μ ^ 2) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hμ 2
  rw [sq_abs] at hs
  exact (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 1 - μ ^ 2)).mpr (by linarith)

/-- In the half-bias cube, inversion of the standard deviations costs
at most a factor of two per tested coordinate. -/
theorem forrelation_chain_fourier_partial_abs_le {N k L : ℕ}
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (J : Fin (k + 1) → Finset (Fin N))
    (μ : Fin (k + 1) → Fin N → ℝ) (hμ : ∀ j i, |μ j i| ≤ 1 / 2) :
    |forrelationChainFourierPartial S w J μ| ≤ (2 : ℝ) ^ (∑ j, (J j).card) *
      |forrelationChainBiasedFourierCoefficient S w J μ (fun j i => (hμ j i).trans_lt (by norm_num))| := by
  have hv : ((1 : ℝ) / 2) ^ (∑ j, (J j).card) ≤ forrelationChainVarianceRoot J μ := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro j _
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => one_half_le_varianceRoot (hμ j i))
  have hpositive : 0 < forrelationChainVarianceRoot J μ := (by positivity : 0 < (1 / 2 : ℝ) ^ _).trans_le hv
  rw [forrelation_chain_biased_fourier_coefficient_eq, abs_mul, abs_of_pos hpositive, ← mul_assoc]
  calc
    _ = ((2 : ℝ) ^ (∑ j, (J j).card) * ((1 : ℝ) / 2) ^ (∑ j, (J j).card)) *
        |forrelationChainFourierPartial S w J μ| := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by positivity)) (abs_nonneg _)

end
end
end QuantumMachineLearning.Papers.MassiveData26
