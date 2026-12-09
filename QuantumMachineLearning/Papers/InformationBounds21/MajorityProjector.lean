module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Majority projectors on retained copies

Appendix E.1(b) of arXiv:2101.02464v2 reads one estimated sign by summing
the tensor product effects whose classical outcomes have that majority
sign. This module establishes the necessary projection and probability
identities on the full matrix algebra of the retained copies.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open scoped BigOperators Classical ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] {m : ℕ}

/-- Tensor the given per-copy matrices in register order. -/
def copyTensor (A : Fin m → Matrix I I ℂ) : Matrix (Fin m → I) (Fin m → I) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

theorem copyTensor_mul (A B : Fin m → Matrix I I ℂ) :
    copyTensor A * copyTensor B = copyTensor (fun i => A i * B i) := by
  ext x y
  simp only [copyTensor, mul_apply, ← Finset.prod_mul_distrib]
  symm
  simpa only [Fintype.piFinset_univ] using
    Finset.prod_univ_sum (t := fun _ : Fin m => (Finset.univ : Finset I))
      (f := fun i z => A i (x i) z * B i z (y i))

omit [Fintype I] in
theorem copyTensor_adjoint (A : Fin m → Matrix I I ℂ) :
    (copyTensor A)ᴴ = copyTensor (fun i => (A i)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply, copyTensor, ← starRingEnd_apply, map_prod]

theorem copyTensor_trace (A : Fin m → Matrix I I ℂ) :
    (copyTensor A).trace = ∏ i, (A i).trace := by
  simp only [trace, diag, copyTensor]
  symm
  simpa only [Fintype.piFinset_univ] using
    Finset.prod_univ_sum (t := fun _ : Fin m => (Finset.univ : Finset I))
      (f := fun i z => A i z z)

theorem copyTensor_pos (A : Fin m → Matrix I I ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (copyTensor A).PosSemidef := by
  let R i := CFC.sqrt (A i)
  have hR i : (R i)ᴴ * R i = A i := by
    have hs : (R i).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [hs.1.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hA i).nonneg
  have h := posSemidef_conjTranspose_mul_self (copyTensor R)
  rw [copyTensor_adjoint, copyTensor_mul, show (fun i => (R i)ᴴ * R i) = A from funext hR] at h
  exact h

/-- A signed outcome record votes positive when a weak majority is true. -/
def majoritySign (record : Fin m → Bool) : Bool :=
  decide (m ≤ 2 * (Finset.univ.filter fun i => record i).card)

/-- Coarsening a tensor projective measurement using the majority vote. -/
def majorityProjector (P : Bool → Matrix I I ℂ) (b : Bool) :
    Matrix (Fin m → I) (Fin m → I) ℂ :=
  ∑ record ∈ Finset.univ.filter (fun record : Fin m → Bool => majoritySign record = b),
    copyTensor (fun i => P (record i))

private theorem copyTensor_word_mul (P : Bool → Matrix I I ℂ)
    (hP : ∀ b c, P b * P c = if b = c then P b else 0)
    (u v : Fin m → Bool) :
    copyTensor (fun i => P (u i)) * copyTensor (fun i => P (v i)) =
      if u = v then copyTensor (fun i => P (u i)) else 0 := by
  rw [copyTensor_mul]
  by_cases huv : u = v
  · subst v
    simp only [hP, ite_true]
  · rw [ite_eq_right huv]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := by simpa only [funext_iff, not_forall] using huv
    ext x y
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change (P (u i) * P (v i)) (x i) (y i) = 0
    rw [hP, ite_eq_right hi, Matrix.zero_apply]

/-- Distinct majority outcomes are orthogonal, and each outcome effect is
a Hermitian idempotent on the whole multi-copy register. -/
theorem majorityProjector_word (P : Bool → Matrix I I ℂ) (hstar : ∀ b, (P b)ᴴ = P b)
    (hP : ∀ b c, P b * P c = if b = c then P b else 0) :
    (∀ b, (majorityProjector (m := m) P b)ᴴ = majorityProjector P b) ∧
    (∀ b c, majorityProjector (m := m) P b * majorityProjector P c =
      if b = c then majorityProjector P b else 0) := by
  constructor
  · intro b
    simp only [majorityProjector, conjTranspose_sum, copyTensor_adjoint, hstar]
  · intro b c
    simp only [majorityProjector, Matrix.sum_mul, Matrix.mul_sum, copyTensor_word_mul P hP]
    by_cases hbc : b = c
    · subst c
      rw [ite_eq_left rfl]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left rfl]
      · intro s _ hs
        rw [ite_eq_right hs]
      · exact fun h => (h hr).elim
    · rw [ite_eq_right hbc]
      apply Finset.sum_eq_zero
      intro r hr
      apply Finset.sum_eq_zero
      intro s hs
      apply ite_eq_right
      intro hsr
      subst s
      exact hbc ((Finset.mem_filter.mp hs).2.symm.trans (Finset.mem_filter.mp hr).2)

omit [Fintype I] in
/-- Summing both majority outcomes recovers the identity whenever the
single-copy projectors sum to the identity. -/
theorem majorityProjector_sum [DecidableEq I] (P : Bool → Matrix I I ℂ)
    (hP : ∑ b, P b = 1) : (∑ b, majorityProjector (m := m) P b) = 1 := by
  have hsum : (∑ b, majorityProjector (m := m) P b) =
      ∑ record : Fin m → Bool, copyTensor (fun i => P (record i)) := by
    rw [Fintype.sum_bool]
    simp only [majorityProjector, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    cases majoritySign r <;> simp
  rw [hsum]
  ext x y
  simp only [Matrix.sum_apply, copyTensor]
  rw [← Fintype.prod_sum (fun i b => P b (x i) (y i))]
  have hlocal (i : Fin m) : (∑ b, P b (x i) (y i)) = (1 : Matrix I I ℂ) (x i) (y i) := by
    rw [← Matrix.sum_apply, hP]
  simp_rw [hlocal]
  simp only [Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

/-- The majority Born trace is the summed independent outcome mass of the
corresponding sign records. The trace identity holds for arbitrary input
matrices before imposing positivity and normalization. -/
theorem majorityProjector_trace (P : Bool → Matrix I I ℂ) (b : Bool) (ρ : Matrix I I ℂ) :
    (majorityProjector (m := m) P b * copyTensor (fun _ => ρ)).trace =
      ∑ record ∈ Finset.univ.filter (fun record : Fin m → Bool => majoritySign record = b),
        ∏ i, (P (record i) * ρ).trace := by
  simp only [majorityProjector, Matrix.sum_mul, trace_sum, copyTensor_mul, copyTensor_trace]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
