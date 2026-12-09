module

public import QuantumMachineLearning.QuantumParameterGeneration.ProductSpinKernel

/-!
# Independent correlated-pair densities on complete records

A block contains two informative spins with three Walsh moments. Different
blocks are independent; spins within each block need not be. The supplied
bijection retains all original records and uniform nuisance coordinates.
The identities below are algebraic, and normalization additionally requires
the four explicit block masses to be nonnegative. No source independence is
inferred from empirical singleton moments.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

/-- Density of a pair relative to its four uniform outcomes. -/
def pairSpinWeight (a b c : ℝ) (s : Bool × Bool) : ℝ :=
  1 + a * kernelSpin s.1 + b * kernelSpin s.2 +
    c * kernelSpin s.1 * kernelSpin s.2

/-- Exactly the four elementary positivity constraints. -/
def pairSpinAdmissible (a b c : ℝ) : Prop :=
  0 ≤ 1+a+b+c ∧ 0 ≤ 1+a-b-c ∧ 0 ≤ 1-a+b-c ∧ 0 ≤ 1-a-b+c

/-- Density of independent blocks, allowing dependence inside each pair. -/
noncomputable def pairProductWeight {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) (s : ι → Bool × Bool) : ℝ :=
  ∏ i, pairSpinWeight (a i) (b i) (c i) (s i)

/-- Exact factored cross moment under the uniform pair cube. -/
noncomputable def pairProductKernel {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) : ℝ :=
  ∏ i, (1 + a i*u i + b i*v i + c i*w i)

/-- Squared normalized density contrast. -/
noncomputable def pairKernelContrast {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) : ℝ :=
  pairProductKernel a b c a b c -
    2*pairProductKernel a b c u v w + pairProductKernel u v w u v w

private theorem pair_cross_sum {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) :
    (∑ s : ι → Bool × Bool, pairProductWeight a b c s * pairProductWeight u v w s) =
      4^Fintype.card ι * pairProductKernel a b c u v w := by
  classical
  let f := fun (i : ι) (s : Bool × Bool) =>
    pairSpinWeight (a i) (b i) (c i) s * pairSpinWeight (u i) (v i) (w i) s
  have hc (i : ι) : (∑ s : Bool × Bool, f i s) =
      4*(1+a i*u i+b i*v i+c i*w i) := by
    simp [f, Fintype.sum_prod_type, pairSpinWeight, kernelSpin]
    ring
  calc
    _ = ∑ s : ι → Bool × Bool, ∏ i, f i (s i) := by
      simp only [f, pairProductWeight, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ s : Bool × Bool, f i s := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [hc, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, pairProductKernel]

theorem pairProductWeight_inner {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) :
    (∑ s : ι → Bool × Bool, pairProductWeight a b c s * pairProductWeight u v w s) /
      (4:ℝ)^Fintype.card ι = pairProductKernel a b c u v w := by
  rw [pair_cross_sum]
  field_simp

private theorem pair_sq_sum {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) :
    (∑ s : ι → Bool × Bool, (pairProductWeight a b c s-pairProductWeight u v w s)^2) =
      4^Fintype.card ι * pairKernelContrast a b c u v w := by
  calc
    _ = (∑ s, pairProductWeight a b c s*pairProductWeight a b c s) -
        2*(∑ s, pairProductWeight a b c s*pairProductWeight u v w s) +
        ∑ s, pairProductWeight u v w s*pairProductWeight u v w s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by simp only [pair_cross_sum, pairKernelContrast]; ring

theorem pairProductWeight_sq_dist {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) :
    (∑ s : ι → Bool × Bool, (pairProductWeight a b c s-pairProductWeight u v w s)^2) /
      (4:ℝ)^Fintype.card ι = pairKernelContrast a b c u v w := by
  rw [pair_sq_sum]
  field_simp

/-- Full alphabet size, not only the informative block count. -/
noncomputable def pairRecordScale (ι Y : Type*) [Fintype ι] [Fintype Y] : ℝ :=
  4^Fintype.card ι * Fintype.card Y

noncomputable def pairRecordProb {ι X Y : Type*} [Fintype ι] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ) (x : X) : ℝ :=
  pairProductWeight a b c (e x).1 / pairRecordScale ι Y

private theorem pair_scale_pos (ι Y : Type*) [Fintype ι] [Fintype Y] [Nonempty Y] :
    0 < pairRecordScale ι Y := by
  unfold pairRecordScale
  positivity

private theorem sum_pair_record {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (f : (ι → Bool × Bool) → ℝ) :
    (∑ x : X, f (e x).1) = Fintype.card Y * ∑ s, f s := by
  rw [e.sum_comp (fun z : (ι → Bool × Bool) × Y => f z.1),
    Fintype.sum_prod_type, Finset.mul_sum]
  simp

/-- Four local constraints suffice for a normalized law on all original slots. -/
theorem pairRecordProb_is_law {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    [Nonempty Y] (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (h : ∀ i, pairSpinAdmissible (a i) (b i) (c i)) :
    (∀ x, 0 ≤ pairRecordProb e a b c x) ∧ (∑ x, pairRecordProb e a b c x = 1) := by
  constructor
  · intro x
    apply div_nonneg _ (pair_scale_pos ι Y).le
    apply Finset.prod_nonneg
    intro i _
    rcases h i with ⟨h1,h2,h3,h4⟩
    cases hs : ((e x).1 i).1 <;> cases ht : ((e x).1 i).2 <;>
      simp only [pairSpinWeight, hs, ht, kernelSpin, Bool.false_eq_true,
        ↓reduceIte, mul_one, mul_neg] <;> nlinarith
  · have hz := pair_cross_sum a b c (fun _ => 0) (fun _ => 0) (fun _ => 0)
    simp [pairProductWeight, pairSpinWeight, pairProductKernel] at hz
    change (∑ s : ι → Bool × Bool, pairProductWeight a b c s) =
      (4:ℝ)^Fintype.card ι at hz
    unfold pairRecordProb
    rw [← Finset.sum_div, sum_pair_record e, hz]
    unfold pairRecordScale
    have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

/-- The block kernel is exactly the normalized L2 error of original masses. -/
theorem pairRecordProb_sq_dist {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    [Nonempty Y] (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) :
    (∑ x, (pairRecordProb e a b c x-pairRecordProb e u v w x)^2) =
      pairKernelContrast a b c u v w / pairRecordScale ι Y := by
  let D := pairRecordScale ι Y
  have hd : D ≠ 0 := (pair_scale_pos ι Y).ne'
  calc
    _ = (∑ x, (pairProductWeight a b c (e x).1-pairProductWeight u v w (e x).1)^2) / D^2 := by
      simp only [D, pairRecordProb, ← sub_div, div_pow, Finset.sum_div]
    _ = _ := by
      rw [sum_pair_record e (fun z => (pairProductWeight a b c z-pairProductWeight u v w z)^2),
        pair_sq_sum]
      change _ / D^2 = _ / D
      field_simp
      dsimp [D, pairRecordScale]
      ring

/-- Exact product-bit fit inside each pair. -/
theorem pairSpinWeight_factorized (u v : ℝ) (s : Bool × Bool) :
    pairSpinWeight u v (u*v) s =
      (1+u*kernelSpin s.1)*(1+v*kernelSpin s.2) := by
  unfold pairSpinWeight
  ring

theorem pairRecordProb_readout_sq_le {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    [Nonempty Y] (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) (f : X → ℝ) :
    (∑ x, f x*(pairRecordProb e a b c x-pairRecordProb e u v w x))^2 ≤
      ((∑ x, (f x)^2)/pairRecordScale ι Y)*pairKernelContrast a b c u v w := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f
    (fun x => pairRecordProb e a b c x-pairRecordProb e u v w x)
  rw [pairRecordProb_sq_dist] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

end Qatlib.QuantumParameterGeneration
