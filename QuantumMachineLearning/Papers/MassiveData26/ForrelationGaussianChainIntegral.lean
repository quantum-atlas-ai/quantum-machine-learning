module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianChainBoundary
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianChainDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrating the mixed time derivative on the variance cube

Continuity of the single-link expectations reaches time zero.
The fundamental theorem of calculus applies one link at a time,
and the zero-time faces give the difference of the two endpoint
expectations in arXiv:2008.07003v3, (5.2).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix Set
open Qatlib.Papers.KForrelation20.MainResults (toSign)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

private theorem continuous_scaled_expectation {N : ℕ} (f : Row (Fin N) → ℝ)
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ 1) :
    Continuous (fun t : ℝ => ∫ x, f (Real.sqrt t • x) ∂(stdGaussian (Row (Fin N)))) := by
  have hscale (t : ℝ) : Continuous (fun x : Row (Fin N) => Real.sqrt t • x) := by fun_prop
  refine continuous_of_dominated
    (fun t => (hf.comp (hscale t)).measurable.aestronglyMeasurable)
    (fun t => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound (Real.sqrt t • x))
    (integrable_const (1 : ℝ))
    (ae_of_all _ fun x => hf.comp (Real.continuous_sqrt.smul continuous_const))

private theorem link_mean_continuous {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) : Continuous (forrelationGaussianLinkMean H S j) :=
  continuous_scaled_expectation _ (forrelation_smoothedBlockCharacter_continuous H _ _)
    (forrelation_smoothedBlockCharacter_abs_le_one H _ _)

private theorem link_derivative_continuousOn {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) :
    ContinuousOn (forrelationGaussianLinkDerivative H S j) (Icc 0 1) := by
  have hf : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Icc 0 1) :=
    (continuous_const.add continuous_id).continuousOn.inv₀
      (fun _ ht => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one ht.1))
  refine hf.mul (Continuous.continuousOn (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_))
  exact continuous_const.mul (continuous_scaled_expectation _
    (forrelation_smoothedBlockMixed_continuous H _ _ a b)
    (forrelation_smoothedBlockMixed_abs_le_one H _ _ a b))

/-- Integrating the derivative of a link from variance zero to one gives its endpoint difference. -/
theorem forrelation_gaussian_link_integral_derivative {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) :
    (∫ t in 0..1, forrelationGaussianLinkDerivative H S j t) =
      forrelationGaussianLinkMean H S j 1 - forrelationGaussianLinkMean H S j 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (link_mean_continuous H S j).continuousOn
    (fun _ ht => forrelation_gaussian_block_character_interpolation H horth (S j.castSucc) (S j.succ) ht.1)
    ((link_derivative_continuousOn H S j).intervalIntegrable_of_Icc zero_le_one)

/-- The product of the restricted Lebesgue measures on the link variance intervals. -/
def forrelationTimeCube (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Ioc 0 1))

/-- The time measure is Lebesgue measure restricted to the closed unit cube. -/
theorem forrelation_time_cube_eq_closed (k : ℕ) :
    forrelationTimeCube k =
      (Measure.pi fun _ : Fin k => (volume : Measure ℝ)).restrict (Icc (fun _ => 0) (fun _ => 1)) := by
  rw [forrelationTimeCube, ← Measure.restrict_pi_pi]
  exact Measure.restrict_congr_set Measure.univ_pi_Ioc_ae_eq_Icc

private theorem time_cube_ae_pos (k : ℕ) : ∀ᵐ t ∂(forrelationTimeCube k), ∀ j : Fin k, 0 < t j := by
  rw [forrelationTimeCube, ← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ : Fin k => measurableSet_Ioc))] with t ht j
  exact (ht j (mem_univ j)).1

private theorem chain_character_mean_zero {N k : ℕ} (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (S : Fin (k + 1) → Finset (Fin N)) :
    forrelationGaussianChainCharacterMean H S (fun _ => 0) = forrelationChainCharacter S (fun _ _ => 0) := by
  unfold forrelationGaussianChainCharacterMean
  have hmean (record : Fin k → Row (Fin N)) :
      forrelationGaussianMeans H (forrelationScaledRows (fun _ => 0) record) = fun _ _ => 0 := by
    funext j i
    unfold forrelationGaussianMeans forrelationChainedMeans
    simp only [forrelationScaledRows, Real.sqrt_zero, zero_smul, forrelationGaussianRight,
      PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
    have hphi : forrelationGaussianPhi 0 = 0 := by simp [forrelationGaussianPhi]
    simp only [hphi]
    by_cases hj : j.val < k
    · simp [hj]
    · have hj' : 0 < j.val := by omega
      simp [hj, hj']
  simp_rw [hmean, integral_const, probReal_univ, one_smul]

/-- The character case of (5.2), with the lower endpoint identified
by the zero-time faces and the upper endpoint by the positive law. -/
theorem forrelation_gaussian_chain_integral_derivative {N k : ℕ} (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) :
    (∫ t, forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t
      ∂(forrelationTimeCube k)) =
      (forrelationGaussianPositive H k).expect (fun z => forrelationChainCharacter S (fun j i => toSign (z j i))) -
        forrelationChainCharacter S (fun _ _ => 0) := by
  have hall : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  calc
    _ = ∫ t, ∏ j, forrelationGaussianLinkDerivative H S j (t j) ∂(forrelationTimeCube k) := by
      apply integral_congr_ae
      filter_upwards [time_cube_ae_pos k] with t ht
      rw [forrelation_gaussian_chain_time_derivatives H horth S _ (List.nodup_finRange k)
        t (fun j _ => ht j)]
      simp only [forrelationGaussianChainPartialProduct, hall, Finset.mem_univ, ite_true]
    _ = ∏ j, ∫ t in 0..1, forrelationGaussianLinkDerivative H S j t := by
      simp only [forrelationTimeCube, intervalIntegral.integral_of_le zero_le_one]
      exact integral_fintype_prod_eq_prod (forrelationGaussianLinkDerivative H S)
    _ = ∏ j, (forrelationGaussianLinkMean H S j 1 - forrelationGaussianLinkMean H S j 0) := by
      simp only [forrelation_gaussian_link_integral_derivative H horth S]
    _ = _ := by
      rw [forrelation_gaussian_chain_endpoint_difference hk H horth S, forrelation_gaussian_chain_character_endpoint,
        chain_character_mean_zero hk H S]

/-- The multilinear polynomial specified by a finite list of character coefficients. -/
def forrelationChainPolynomial {N k L : ℕ} (S : Fin L → Fin (k + 1) → Finset (Fin N))
    (w : Fin L → ℝ) (z : Fin (k + 1) → Fin N → ℝ) : ℝ :=
  ∑ i, w i * forrelationChainCharacter (S i) z

/-- The interpolated expectation of the polynomial under the independent Gaussian rows. -/
def forrelationGaussianChainPolynomialMean {N k L : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (t : Fin k → ℝ) : ℝ :=
  ∫ record : Fin k → Row (Fin N),
    forrelationChainPolynomial S w (forrelationGaussianMeans H (forrelationScaledRows t record))
    ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N)))

/-- The Gaussian expectation of the polynomial is the same linear combination of character means. -/
theorem forrelation_gaussian_chain_polynomial_mean_sum {N k L : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (t : Fin k → ℝ) :
    forrelationGaussianChainPolynomialMean H S w t =
      ∑ i, w i * forrelationGaussianChainCharacterMean H (S i) t := by
  have hi (i : Fin L) : Integrable
      (fun record => forrelationChainCharacter (S i) (forrelationGaussianMeans H (forrelationScaledRows t record)))
      (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
    simp_rw [forrelation_gaussian_chain_character_factor, forrelationScaledRows]
    refine Integrable.fintype_prod (f := fun j x =>
      forrelationSmoothedBlockCharacter H (S i j.castSucc) (S i j.succ) (Real.sqrt (t j) • x)) ?_
    intro j
    exact Integrable.of_bound
      ((forrelation_smoothedBlockCharacter_continuous H _ _).comp
        (by fun_prop)).measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x => forrelation_smoothedBlockCharacter_abs_le_one H _ _ (Real.sqrt (t j) • x))
  unfold forrelationGaussianChainPolynomialMean forrelationChainPolynomial
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
  simp only [integral_const_mul, forrelationGaussianChainCharacterMean]

private theorem link_derivative_integrable {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) :
    Integrable (forrelationGaussianLinkDerivative H S j) ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
  ((link_derivative_continuousOn H S j).intervalIntegrable_of_Icc zero_le_one).1

/-- Equations (5.1) and (5.2) for a multilinear polynomial on the chained
Gaussian means. The integrated mixed derivative equals the difference
between the expectation under the actual positive law and the value at zero. -/
theorem forrelation_gaussian_chain_polynomial_integral_derivative {N k L : ℕ} (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) :
    (∫ t, forrelationTimeDerivatives (forrelationGaussianChainPolynomialMean H S w) (List.finRange k) t ∂(forrelationTimeCube k)) =
      (forrelationGaussianPositive H k).expect (fun z => forrelationChainPolynomial S w (fun j i => toSign (z j i))) -
        forrelationChainPolynomial S w (fun _ _ => 0) := by
  rw [funext (forrelation_gaussian_chain_polynomial_mean_sum H S w)]
  have hall : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  have hchar (i : Fin L) : Integrable
      (forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H (S i)) (List.finRange k))
      (forrelationTimeCube k) := by
    refine (Integrable.fintype_prod (link_derivative_integrable H (S i))).congr ?_
    filter_upwards [time_cube_ae_pos k] with t ht
    rw [forrelation_gaussian_chain_time_derivatives H horth (S i) _ (List.nodup_finRange k)
      t (fun j _ => ht j)]
    simp only [forrelationGaussianChainPartialProduct, hall, Finset.mem_univ, ite_true]
  calc
    _ = ∫ t, ∑ i, w i * forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H (S i))
        (List.finRange k) t ∂(forrelationTimeCube k) := by
      apply integral_congr_ae
      filter_upwards [time_cube_ae_pos k] with t ht
      rw [forrelation_gaussian_chain_time_derivatives_sum H horth S w _ (List.nodup_finRange k)
        t (fun j _ => ht j)]
      simp_rw [forrelation_gaussian_chain_time_derivatives H horth _ _ (List.nodup_finRange k)
        t (fun j _ => ht j)]
    _ = ∑ i, w i * ((forrelationGaussianPositive H k).expect
        (fun z => forrelationChainCharacter (S i) (fun j l => toSign (z j l))) -
          forrelationChainCharacter (S i) (fun _ _ => 0)) := by
      rw [integral_finsetSum _ (fun i _ => (hchar i).const_mul (w i))]
      simp only [integral_const_mul, forrelation_gaussian_chain_integral_derivative hk H horth]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, FinDist.expect, forrelationChainPolynomial,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _))

end
end
end QuantumMachineLearning.Papers.MassiveData26
