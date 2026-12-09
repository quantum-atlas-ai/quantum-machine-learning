module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Product-spin density inner products and errors of original record masses

On the uniform Boolean cube, the density associated with signed means `a` is
the product of the coordinate factors `1 + aᵢ xᵢ`. Its cross moment factorizes.
When records are bijectively recoded as spins and independent uniform nuisance
coordinates, the density contrast yields the *unnormalized Euclidean distance*
of the record probabilities after division by the alphabet size. We also give
finite linear-readout and ℓ₁ consequences. These are deterministic identities
and bounds, not shot-complexity, empirical-frequency, or mapper-cost results.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical

/-- False denotes the positive spin; true denotes the negative spin. -/
def kernelSpin (x : Bool) : ℝ := if x then -1 else 1

/-- Density relative to the uniform law on the spin cube. -/
noncomputable def spinProductWeight {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, (1 + a i * kernelSpin (x i))

/-- Cross moment in factored form. -/
noncomputable def spinProductKernel {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  ∏ i, (1 + a i * b i)

/-- Squared contrast of densities under the uniform reference law. -/
noncomputable def spinKernelContrast {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  spinProductKernel a a - 2 * spinProductKernel a b + spinProductKernel b b

private theorem spin_cross_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ x : ι → Bool, spinProductWeight a x * spinProductWeight b x) =
      2 ^ Fintype.card ι * spinProductKernel a b := by
  classical
  let f := fun (i : ι) (s : Bool) => (1 + a i * kernelSpin s) * (1 + b i * kernelSpin s)
  have hc (i : ι) : (∑ s : Bool, f i s) = 2*(1 + a i*b i) := by
    simp [f, kernelSpin]
    ring
  calc
    _ = ∑ x : ι → Bool, ∏ i, f i (x i) := by simp only [f, spinProductWeight, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ s : Bool, f i s := (Fintype.prod_sum f).symm
    _ = _ := by simp only [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                             spinProductKernel]

/-- Exact normalized inner product; means may be any reals for the identity. -/
theorem spinProductWeight_inner {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ x : ι → Bool, spinProductWeight a x * spinProductWeight b x) /
      (2 : ℝ)^Fintype.card ι = spinProductKernel a b := by
  rw [spin_cross_sum]
  field_simp

private theorem spin_sq_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ x : ι → Bool, (spinProductWeight a x - spinProductWeight b x)^2) =
      2 ^ Fintype.card ι * spinKernelContrast a b := by
  calc
    _ = (∑ x, spinProductWeight a x * spinProductWeight a x) -
          2 * (∑ x, spinProductWeight a x * spinProductWeight b x) +
            ∑ x, spinProductWeight b x * spinProductWeight b x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by simp only [spin_cross_sum, spinKernelContrast]; ring

/-- Squared normalized L2 distance is the three-term kernel contrast. -/
theorem spinProductWeight_sq_dist {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ x : ι → Bool, (spinProductWeight a x - spinProductWeight b x)^2) /
      (2 : ℝ)^Fintype.card ι = spinKernelContrast a b := by
  rw [spin_sq_sum]
  field_simp

/-- Number of complete records as a real scalar, assuming the supplied
spin/nuisance bijection. A nonempty nuisance alphabet makes it positive. -/
noncomputable def spinRecordScale (ι Y : Type*) [Fintype ι] [Fintype Y] : ℝ :=
  2 ^ Fintype.card ι * Fintype.card Y

/-- Record probability: density divided by the number of complete records. -/
noncomputable def spinRecordProb {ι Y X : Type*} [Fintype ι] [Fintype Y]
    (e : X ≃ (ι → Bool) × Y) (a : ι → ℝ) (x : X) : ℝ :=
  spinProductWeight a (e x).1 / spinRecordScale ι Y

private theorem sum_spin_record {ι Y X : Type*} [Fintype ι] [Fintype Y] [Fintype X]
    (e : X ≃ (ι → Bool) × Y) (f : (ι → Bool) → ℝ) :
    (∑ x : X, f (e x).1) = Fintype.card Y * (∑ s, f s) := by
  rw [e.sum_comp (fun z : (ι → Bool) × Y => f z.1), Fintype.sum_prod_type, Finset.mul_sum]
  simp

private theorem scale_pos (ι Y : Type*) [Fintype ι] [Fintype Y] [Nonempty Y] :
    0 < spinRecordScale ι Y := by
  unfold spinRecordScale
  positivity

/-- In the physical parameter range these are nonnegative normalized masses. -/
theorem spinRecordProb_is_law {ι Y X : Type*} [Fintype ι] [Fintype Y] [Nonempty Y] [Fintype X]
    (e : X ≃ (ι → Bool) × Y) (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (∀ x, 0 ≤ spinRecordProb e a x) ∧ (∑ x, spinRecordProb e a x = 1) := by
  constructor
  · intro x
    apply div_nonneg _ (scale_pos ι Y).le
    apply Finset.prod_nonneg
    intro i _
    have hi := abs_le.mp (ha i)
    cases h : (e x).1 i <;> simp only [kernelSpin, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] <;> linarith
  · have hz := spin_cross_sum a (fun _ => 0)
    simp [spinProductWeight, spinProductKernel] at hz
    change (∑ x : ι → Bool, spinProductWeight a x) = (2:ℝ)^Fintype.card ι at hz
    unfold spinRecordProb
    rw [← Finset.sum_div, sum_spin_record e, hz]
    unfold spinRecordScale
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

/-- Exact squared Euclidean error of the entire original probability vector. -/
theorem spinRecordProb_sq_dist {ι Y X : Type*} [Fintype ι] [Fintype Y] [Nonempty Y] [Fintype X]
    (e : X ≃ (ι → Bool) × Y) (a b : ι → ℝ) :
    (∑ x : X, (spinRecordProb e a x - spinRecordProb e b x)^2) =
      spinKernelContrast a b / spinRecordScale ι Y := by
  let D := spinRecordScale ι Y
  have hd : D ≠ 0 := (scale_pos ι Y).ne'
  calc
    _ = (∑ x : X, (spinProductWeight a (e x).1 - spinProductWeight b (e x).1)^2) / D^2 := by
      simp only [D, spinRecordProb, ← sub_div, div_pow, Finset.sum_div]
    _ = _ := by
      rw [sum_spin_record e (fun z => (spinProductWeight a z - spinProductWeight b z)^2), spin_sq_sum]
      change _ / D^2 = _ / D
      field_simp
      dsimp [D, spinRecordScale]
      ring

/-- A known linear readout: its average squared coefficient multiplies the kernel. -/
theorem spinRecordProb_readout_sq_le {ι Y X : Type*} [Fintype ι] [Fintype Y]
    [Nonempty Y] [Fintype X] (e : X ≃ (ι → Bool) × Y) (a b : ι → ℝ) (f : X → ℝ) :
    (∑ x, f x * (spinRecordProb e a x - spinRecordProb e b x))^2 ≤
      ((∑ x, (f x)^2) / spinRecordScale ι Y) * spinKernelContrast a b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun x => spinRecordProb e a x - spinRecordProb e b x)
  rw [spinRecordProb_sq_dist] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- A deterministic sufficient bound for ℓ₁ error. This is not the empirical
frequency or shot-cost conclusion required by the complete G5 contract. -/
theorem spinRecordProb_l1_sq_le {ι Y X : Type*} [Fintype ι] [Fintype Y]
    [Nonempty Y] [Fintype X] (e : X ≃ (ι → Bool) × Y) (a b : ι → ℝ) :
    (∑ x, |spinRecordProb e a x - spinRecordProb e b x|)^2 ≤ spinKernelContrast a b := by
  have hcard : (Fintype.card X : ℝ) = spinRecordScale ι Y := by
    rw [Fintype.card_congr e]
    simp [spinRecordScale, Fintype.card_pi]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : X => (1:ℝ))
    (fun x => |spinRecordProb e a x - spinRecordProb e b x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs, spinRecordProb_sq_dist, hcard] at h
  calc
    _ ≤ _ := h
    _ = _ := by field_simp [(scale_pos ι Y).ne']

end Qatlib.QuantumParameterGeneration
