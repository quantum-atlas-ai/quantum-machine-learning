import QuantumMachineLearning.QuantumParameterGeneration.SpinBoxCertificate

/-! Full-type consumers with original-record scaling and asymmetric boxes. -/
set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

private noncomputable def kernel {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  (∏ i, (1 + a i*a i)) - 2*(∏ i, (1 + a i*b i)) + ∏ i, (1 + b i*b i)

example {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (i : ι) (l h t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    kernel (Function.update a i ((1-t)*l+t*h)) b ≤
      (1-t)*kernel (Function.update a i l) b + t*kernel (Function.update a i h) b :=
  spinKernelContrast_coordinate_convex a b i l h t ht0 ht1

example {ι : Type*} [Fintype ι] (lo hi a b : ι → ℝ)
    (ha : ∀ i, lo i ≤ a i ∧ a i ≤ hi i) :
    ∃ v : ι → Bool,
      kernel a b ≤ kernel (fun i => if v i then hi i else lo i) b :=
  spinKernelContrast_exists_box_vertex lo hi a b ha

example {ι : Type*} [Fintype ι] (lo hi a b : ι → ℝ)
    (ha : ∀ i, lo i ≤ a i ∧ a i ≤ hi i) (B : ℝ)
    (hv : ∀ v : ι → Bool, kernel (fun i => if v i then hi i else lo i) b ≤ B) :
    kernel a b ≤ B := spinKernelContrast_le_of_vertices lo hi a b ha B hv

private noncomputable def atom {ι X Y : Type*} [Fintype ι] [Fintype Y]
    (e : X ≃ (ι → Bool) × Y) (a : ι → ℝ) (x : X) : ℝ :=
  (∏ i, (1 + a i * (if (e x).1 i then -1 else 1))) /
    ((2:ℝ)^Fintype.card ι * Fintype.card Y)

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool) × Y) (lo hi a b : ι → ℝ)
    (ha : ∀ i, lo i ≤ a i ∧ a i ≤ hi i) (B : ℝ)
    (hv : ∀ v : ι → Bool, kernel (fun i => if v i then hi i else lo i) b ≤ B) :
    (∑ x, (atom e a x - atom e b x)^2) ≤ B / ((2:ℝ)^Fintype.card ι * Fintype.card Y) :=
  spinRecordProb_sq_dist_le_of_vertices e lo hi a b ha B hv

-- Degenerate confidence intervals cause no division-by-zero side condition.
example {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∃ v : ι → Bool, kernel a b ≤ kernel (fun i => if v i then a i else a i) b :=
  spinKernelContrast_exists_box_vertex a a a b (fun _ => ⟨le_rfl, le_rfl⟩)

-- Zero-spin models are normalized constant densities with zero contrast.
example (a b : Fin 0 → ℝ) : kernel a b = 0 := by
  norm_num [kernel]

private noncomputable def low : Fin 2 → ℝ := ![1/8, -(1/4)]
private noncomputable def high : Fin 2 → ℝ := ![3/8, 1/4]
private noncomputable def fit : Fin 2 → ℝ := ![1/4, 1/8]

-- The farthest vertex need not be all lower endpoints or all upper endpoints.
example : kernel (![3/8, -(1/4)] : Fin 2 → ℝ) fit = 11/64 := by
  norm_num [kernel, fit, Fin.prod_univ_two]

example (a : Fin 2 → ℝ) (ha : ∀ i, low i ≤ a i ∧ a i ≤ high i) :
    kernel a fit ≤ 11/64 := by
  apply spinKernelContrast_le_of_vertices low high a fit ha (11/64)
  intro v
  cases h0 : v 0 <;> cases h1 : v 1 <;>
    norm_num [spinKernelContrast, spinProductKernel, Fin.prod_univ_two, low, high, fit, h0, h1]

#print axioms spinKernelContrast_coordinate_convex
#print axioms spinKernelContrast_exists_box_vertex
#print axioms spinKernelContrast_le_of_vertices
#print axioms spinRecordProb_sq_dist_le_of_vertices
end Qatlib.QuantumParameterGeneration
