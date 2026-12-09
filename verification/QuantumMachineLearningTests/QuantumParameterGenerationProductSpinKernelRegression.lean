import QuantumMachineLearning.QuantumParameterGeneration.ProductSpinKernel

/-! Independent full-type consumers and finite exact-value checks of the density/atom scaling. -/
set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration
open scoped Classical

private noncomputable def atom {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, (1 + a i * (if x i then -1 else 1))
private noncomputable def contrast {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  (∏ i, (1 + a i * a i)) - 2 * (∏ i, (1 + a i * b i)) + ∏ i, (1 + b i * b i)
private noncomputable def recProb {ι Y X : Type*} [Fintype ι] [Fintype Y]
    (e : X ≃ (ι → Bool) × Y) (a : ι → ℝ) (x : X) : ℝ :=
  atom a (e x).1 / ((2:ℝ)^Fintype.card ι * Fintype.card Y)

example {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ x : ι → Bool, atom a x * atom b x) / (2:ℝ)^Fintype.card ι =
      ∏ i, (1 + a i * b i) := spinProductWeight_inner a b

example {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ x : ι → Bool, (atom a x - atom b x)^2) / (2:ℝ)^Fintype.card ι =
      contrast a b := spinProductWeight_sq_dist a b

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool) × Y) (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (∀ x, 0 ≤ recProb e a x) ∧ (∑ x, recProb e a x = 1) := spinRecordProb_is_law e a ha

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool) × Y) (a b : ι → ℝ) :
    (∑ x, (recProb e a x - recProb e b x)^2) =
      contrast a b / ((2:ℝ)^Fintype.card ι * Fintype.card Y) := spinRecordProb_sq_dist e a b

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool) × Y) (a b : ι → ℝ) (f : X → ℝ) :
    (∑ x, f x * (recProb e a x - recProb e b x))^2 ≤
      ((∑ x, (f x)^2) / ((2:ℝ)^Fintype.card ι * Fintype.card Y)) * contrast a b :=
  spinRecordProb_readout_sq_le e a b f

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool) × Y) (a b : ι → ℝ) :
    (∑ x, |recProb e a x - recProb e b x|)^2 ≤ contrast a b := spinRecordProb_l1_sq_le e a b

-- Zero fitted means give the flat density and cross moment 1.
example {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ x : ι → Bool, atom a x * atom (fun _ => 0) x) / (2:ℝ)^Fintype.card ι = 1 := by
  simpa [atom, spinProductWeight, kernelSpin, spinProductKernel] using
    spinProductWeight_inner a (fun _ => 0)

example {ι : Type*} [Fintype ι] (a : ι → ℝ) : spinKernelContrast a a = 0 := by
  unfold spinKernelContrast
  ring

private noncomputable def aa : Fin 2 → ℝ := fun i => if i=0 then 1/4 else -(1/8)
private noncomputable def bb : Fin 2 → ℝ := fun i => if i=0 then 1/4 else 1/8
private noncomputable def cc : Fin 2 → ℝ := fun i => if i=0 then 1/8 else 1/4

-- Only the second orientation changes; the first biased coordinate still
-- contributes to the squared contrast. Rescaling by the 256-slot alphabet
-- converts the density error into raw squared probability error.
example {X : Type*} [Fintype X] (e : X ≃ (Fin 2 → Bool) × Fin 64) :
    (∑ x, (recProb e aa x - recProb e bb x)^2) = 17/65536 := by
  change (∑ x, (spinRecordProb e aa x - spinRecordProb e bb x)^2) = _
  rw [spinRecordProb_sq_dist]
  norm_num [aa, bb, spinRecordScale, spinKernelContrast, spinProductKernel, Fin.prod_univ_two]

-- Unequal magnitudes and one orientation mismatch.
example : spinKernelContrast aa cc = 41/256 := by
  norm_num [aa, cc, spinKernelContrast, spinProductKernel, Fin.prod_univ_two]

#print axioms spinProductWeight_inner
#print axioms spinProductWeight_sq_dist
#print axioms spinRecordProb_is_law
#print axioms spinRecordProb_sq_dist
#print axioms spinRecordProb_readout_sq_le
#print axioms spinRecordProb_l1_sq_le

end Qatlib.QuantumParameterGeneration
