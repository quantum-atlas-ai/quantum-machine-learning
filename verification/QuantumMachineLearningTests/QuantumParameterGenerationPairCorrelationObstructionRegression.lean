import QuantumMachineLearning.QuantumParameterGeneration.PairCorrelationObstruction

/-! Complete types, sharp attainability, and all 256 original record slots. -/
set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

example (a b c u v : ℝ) :
    (c-a*b)^2 ≤ (1+u^2+b^2)*((c-u*v)^2+(v-b)^2+(u-a)^2) :=
  pair_covariance_error_bound a b c u v

example (a b c u v : ℝ) (hu : |u| ≤ 1/2) (hb : |b| ≤ 1/2) :
    (2/3:ℝ)*(c-a*b)^2 ≤ (a-u)^2+(b-v)^2+(c-u*v)^2 :=
  pair_covariance_error_floor a b c u v hu hb

example {ι : Type*} [Fintype ι] (c u v : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    (∏ i, (1+(c i)^2))-1 ≤
      (∏ i, (1+c i*c i)) -
        2*(∏ i, (1+c i*(u i*v i))) +
        (∏ i, (1+u i*u i+v i*v i+(u i*v i)*(u i*v i))) := by
  simpa only [pairKernelContrast,pairProductKernel,zero_mul,add_zero] using
    pairKernelContrast_zero_means_product_floor c u v hc

example {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    pairKernelContrast (fun _ => 0) (fun _ => 0) c
      (fun _ => 0) (fun _ => 0) (fun _ => 0) = (∏ i, (1+(c i)^2))-1 :=
  pairKernelContrast_zero_means_uniform c

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (c u v : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    ((∏ i, (1+(c i)^2))-1)/((4:ℝ)^Fintype.card ι*Fintype.card Y) ≤
      ∑ x, (pairRecordProb e (fun _ => 0) (fun _ => 0) c x -
        pairRecordProb e u v (fun i => u i*v i) x)^2 :=
  pairRecordProb_zero_means_product_floor e c u v hc

example (c u v : Fin 0 → ℝ) :
    pairKernelContrast (fun _ => 0) (fun _ => 0) c u v (fun i => u i*v i) = 0 := by
  norm_num [pairKernelContrast,pairProductKernel]

-- All singleton informative means vanish, but every product fit has RMS >= 1/2.
example (u v : Fin 1 → ℝ) :
    (1/4:ℝ) ≤ pairKernelContrast (fun _ => 0) (fun _ => 0) (fun _ => 1/2)
      u v (fun i => u i*v i) := by
  have h := pairKernelContrast_zero_means_product_floor (fun _ : Fin 1 => (1/2:ℝ))
    u v (by intro i; norm_num)
  norm_num at h
  exact h

example {X : Type*} [Fintype X]
    (e : X ≃ (Fin 1 → Bool × Bool) × Fin 64) (u v : Fin 1 → ℝ) :
    (1/1024:ℝ) ≤ ∑ x,
      (pairRecordProb e (fun _ => 0) (fun _ => 0) (fun _ => 1/2) x -
        pairRecordProb e u v (fun i => u i*v i) x)^2 := by
  have h := pairRecordProb_zero_means_product_floor e (fun _ => (1/2:ℝ))
    u v (by intro i; norm_num)
  norm_num [pairRecordScale] at h
  exact h

-- Uniform is a physically admissible minimizer, so this is an exact floor.
example : pairSpinAdmissible 0 0 0 := by norm_num [pairSpinAdmissible]
example {X : Type*} [Fintype X] (e : X ≃ (Fin 1 → Bool × Bool) × Fin 64) :
    (∑ x, (pairRecordProb e (fun _ => 0) (fun _ => 0) (fun _ => (1/2:ℝ)) x -
      pairRecordProb e (fun _ => 0) (fun _ => 0) (fun _ => 0) x)^2) = (1/1024:ℝ) := by
  rw [pairRecordProb_sq_dist,pairKernelContrast_zero_means_uniform]
  norm_num [pairRecordScale]

#print axioms pair_covariance_error_bound
#print axioms pair_covariance_error_floor
#print axioms pairKernelContrast_zero_means_product_floor
#print axioms pairKernelContrast_zero_means_uniform
#print axioms pairRecordProb_zero_means_product_floor
end Qatlib.QuantumParameterGeneration
