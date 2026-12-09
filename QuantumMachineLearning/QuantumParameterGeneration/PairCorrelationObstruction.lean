module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSpinKernel

/-!
# Exact product-fit obstruction caused by invisible pair correlations

All singleton means can vanish while a product-bit fit has a positive,
exactly minimized normalized L2 error. Product refers to the informative
coordinates of the same record bijection, with the same uniform nuisance law.
This is a representation theorem, not a lower bound for algorithms allowed
to learn pair moments or arbitrary correlations.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

/-- A covariance mismatch controls the three-moment squared fitting error. -/
theorem pair_covariance_error_bound (a b c u v : ℝ) :
    (c-a*b)^2 ≤ (1+u^2+b^2)*((c-u*v)^2+(v-b)^2+(u-a)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (![1,u,b] : Fin 3 → ℝ) (![c-u*v,v-b,u-a] : Fin 3 → ℝ)
  norm_num [Fin.sum_univ_succ] at h
  convert h using 1 <;> ring

/-- A quantitative bounded-mean consequence, applicable to the old fit domain. -/
theorem pair_covariance_error_floor (a b c u v : ℝ)
    (hu : |u| ≤ 1/2) (hb : |b| ≤ 1/2) :
    (2/3:ℝ)*(c-a*b)^2 ≤ (a-u)^2+(b-v)^2+(c-u*v)^2 := by
  have h := pair_covariance_error_bound a b c u v
  have hu2 : u^2 ≤ 1/4 := by
    have hh := abs_le.mp hu
    nlinarith [sq_nonneg (u+1/2), sq_nonneg (u-1/2)]
  have hb2 : b^2 ≤ 1/4 := by
    have hh := abs_le.mp hb
    nlinarith [sq_nonneg (b+1/2), sq_nonneg (b-1/2)]
  have hs : 0 ≤ (c-u*v)^2+(v-b)^2+(u-a)^2 := by positivity
  have hm := mul_le_mul_of_nonneg_right (show 1+u^2+b^2 ≤ (3/2:ℝ) by linarith) hs
  nlinarith

private theorem pair_cross_square_le (c u v : ℝ) (hc : |c| ≤ 1) :
    (1+c*u*v)^2 ≤ (1+u^2)*(1+v^2) := by
  have hr := abs_le.mp hc
  have h1 : 0 ≤ (1+c)*(u-v)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (1-c)*(u+v)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hc2 : c^2 ≤ 1 := by nlinarith [sq_nonneg (c-1),sq_nonneg (c+1)]
  have h3 : 0 ≤ (1-c^2)*(u*v)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- The best independent-informative-bit fit is uniform, for all block counts. -/
theorem pairKernelContrast_zero_means_product_floor {ι : Type*} [Fintype ι]
    (c u v : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    (∏ i, (1+(c i)^2))-1 ≤
      pairKernelContrast (fun _ => 0) (fun _ => 0) c u v (fun i => u i*v i) := by
  classical
  have hprod : (∏ i, (1 + c i * u i * v i)^2) ≤
      ∏ i, (1 + (u i)^2) * (1 + (v i)^2) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (pair_cross_square_le (c i) (u i) (v i) (hc i)) ih
          (by positivity) (by positivity)
  rw [Finset.prod_pow] at hprod
  have hfactor : (∏ i, (1+u i*u i+v i*v i+(u i*v i)*(u i*v i))) =
      ∏ i, (1+(u i)^2)*(1+(v i)^2) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  unfold pairKernelContrast pairProductKernel
  simp only [zero_mul, mul_zero, add_zero]
  rw [hfactor]
  have hsq : (∏ i, (1+c i*(u i*v i)))^2 ≤ ∏ i, (1+(u i)^2)*(1+(v i)^2) := by
    simpa only [mul_assoc] using hprod
  have hA : (∏ i, (1+c i*c i)) = ∏ i, (1+(c i)^2) := by
    congr 1
    funext i
    ring
  rw [hA]
  nlinarith [sq_nonneg ((∏ i, (1+c i*(u i*v i)))-1)]

/-- The lower bound is attained by the legal uniform fit. -/
theorem pairKernelContrast_zero_means_uniform {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    pairKernelContrast (fun _ => 0) (fun _ => 0) c
      (fun _ => 0) (fun _ => 0) (fun _ => 0) = (∏ i, (1+(c i)^2))-1 := by
  simp [pairKernelContrast,pairProductKernel,pow_two]
  ring

/-- The same obstruction on the complete original record alphabet. -/
theorem pairRecordProb_zero_means_product_floor {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (c u v : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    ((∏ i, (1+(c i)^2))-1)/pairRecordScale ι Y ≤
      ∑ x, (pairRecordProb e (fun _ => 0) (fun _ => 0) c x -
        pairRecordProb e u v (fun i => u i*v i) x)^2 := by
  rw [pairRecordProb_sq_dist]
  apply div_le_div_of_nonneg_right (pairKernelContrast_zero_means_product_floor c u v hc)
  unfold pairRecordScale
  positivity

end Qatlib.QuantumParameterGeneration
