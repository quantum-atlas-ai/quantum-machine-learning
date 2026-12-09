import QuantumMachineLearning.QuantumParameterGeneration.SpinMomentObstruction

/-! Full literal statements and a two-pivot original-record obstruction. -/
set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

private noncomputable def contrast {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  (∏ i, (1 + a i*a i)) - 2*(∏ i, (1 + a i*b i)) + ∏ i, (1 + b i*b i)

example {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    contrast a b = ∑ s ∈ (Finset.univ : Finset ι).powerset,
      ((∏ i ∈ s, a i)-(∏ i ∈ s, b i))^2 := spinKernelContrast_parity_expansion a b

example {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i, (a i-b i)^2) ≤ contrast a b := spinKernelContrast_ge_mean_sq a b

example {ι : Type*} [Fintype ι] (a b : ι → ℝ) (c : ℝ)
    (hb : ∀ i, |b i| = c) :
    (Fintype.card ι : ℝ)*(∑ i, (a i)^2) - (∑ i, |a i|)^2 ≤
      (Fintype.card ι : ℝ)*contrast a b :=
  by simpa [contrast, spinKernelContrast, spinProductKernel] using
    spinKernelContrast_common_magnitude_floor a b c hb

-- Empty types are included in the division-free statement.
example (a b : Fin 0 → ℝ) (c : ℝ) (_hb : ∀ i, |b i| = c) :
    (0:ℝ)*(∑ i, (a i)^2) - (∑ i, |a i|)^2 ≤ 0*contrast a b := by
  simp [contrast]

private noncomputable def unequal : Fin 2 → ℝ := ![1/8, 3/8]

private theorem two_coordinate_floor (b : Fin 2 → ℝ) (c : ℝ)
    (hb : ∀ i, |b i| = c) : (1/32:ℝ) ≤ spinKernelContrast unequal b := by
  have h := spinKernelContrast_common_magnitude_floor unequal b c hb
  norm_num [unequal, Fin.sum_univ_two] at h
  change (1/32:ℝ) ≤ spinKernelContrast (![1/8, 3/8] : Fin 2 → ℝ) b
  linarith

-- Every shared magnitude and every choice of signs is obstructed, not only
-- the empirical fitting rule or a finite candidate grid.
example (b : Fin 2 → ℝ) (c : ℝ) (hb : ∀ i, |b i| = c) :
    (1/8:ℝ)^2 < contrast unequal b := by
  have h := two_coordinate_floor b c hb
  change (1/8:ℝ)^2 < spinKernelContrast unequal b
  linarith

-- The same statement after retaining all 256 original basis states.
example {X : Type*} [Fintype X] (e : X ≃ (Fin 2 → Bool) × Fin 64)
    (b : Fin 2 → ℝ) (c : ℝ) (hb : ∀ i, |b i| = c) :
    (1/8192:ℝ) ≤ ∑ x, (spinRecordProb e unequal x - spinRecordProb e b x)^2 := by
  rw [spinRecordProb_sq_dist]
  have h := two_coordinate_floor b c hb
  norm_num [spinRecordScale]
  linarith

#print axioms spinKernelContrast_parity_expansion
#print axioms spinKernelContrast_ge_mean_sq
#print axioms spinKernelContrast_common_magnitude_floor
end Qatlib.QuantumParameterGeneration
