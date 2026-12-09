module

public import QuantumMachineLearning.QuantumParameterGeneration.ProductSpinKernel

/-!
# A certified obstruction to fitting heterogeneous means with one magnitude

The product kernel expands as a sum of squared differences of all parity
moments. Its singleton terms already force a residual error. This is a
deterministic representation obstruction for the common-magnitude subfamily,
not a statistical claim that arbitrary dependence has been detected.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

/-- The exact squared contrast is the sum over all parity-moment squares. -/
theorem spinKernelContrast_parity_expansion {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    spinKernelContrast a b =
      ∑ s ∈ (Finset.univ : Finset ι).powerset, ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))^2 := by
  classical
  unfold spinKernelContrast spinProductKernel
  simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- First moments are only a subset of the nonnegative parity contributions. -/
theorem spinKernelContrast_ge_mean_sq {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i, (a i-b i)^2) ≤ spinKernelContrast a b := by
  classical
  rw [spinKernelContrast_parity_expansion]
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).image (fun i => ({i} : Finset ι)),
        ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))^2 := by
      rw [Finset.sum_image]
      · simp
      · intro x _ y _ h
        simpa only [Finset.singleton_inj] using h
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact Finset.mem_powerset.mpr (Finset.subset_univ s)
      · intro s _ _
        exact sq_nonneg _

/-- Even the best choice of signs and a shared magnitude cannot remove the
variation of the absolute coordinate means. The division-free statement also
handles an empty coordinate set. -/
theorem spinKernelContrast_common_magnitude_floor {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (c : ℝ) (hb : ∀ i, |b i| = c) :
    (Fintype.card ι : ℝ) * (∑ i, (a i)^2) - (∑ i, |a i|)^2 ≤
      (Fintype.card ι : ℝ) * spinKernelContrast a b := by
  classical
  have hpoint (i : ι) : (|a i|-c)^2 ≤ (a i-b i)^2 := by
    rw [← hb i]
    have h := abs_abs_sub_abs_le_abs_sub (a i) (b i)
    nlinarith [sq_nonneg (|a i-b i| - abs (|a i|-|b i|)),
      abs_nonneg (a i-b i), abs_nonneg (|a i|-|b i|),
      sq_abs (a i-b i), sq_abs (|a i|-|b i|)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hpoint i)
  have hk := hs.trans (spinKernelContrast_ge_mean_sq a b)
  have hexpand : (∑ i, (|a i|-c)^2) = (∑ i, (a i)^2) -
      2*c*(∑ i, |a i|) + (Fintype.card ι : ℝ)*c^2 := by
    calc
      _ = ∑ i, ((a i)^2 - 2*c*|a i| + c^2) := by
        apply Finset.sum_congr rfl
        intro i _
        nlinarith [sq_abs (a i)]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hm : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hk hm
  rw [hexpand] at hmul
  nlinarith [sq_nonneg ((Fintype.card ι : ℝ)*c - ∑ i, |a i|)]

end Qatlib.QuantumParameterGeneration
