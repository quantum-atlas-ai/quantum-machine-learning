module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedScoreComplexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Replacing one scalar loss at a time on a fixed sample

Taking the supremum separately for each sign record permits an arbitrary
nonempty parameter class, without attainment. Bounds on the finite record
ensure the real suprema used below are finite.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

variable {Θ : Type*} [Nonempty Θ]

/-- Supremum for one realization of the signs. -/
@[expose] public noncomputable def signTop (f : Θ → ℝ) : ℝ := sSup (Set.range f)

/-- Each pair of competing parameter settings chooses the sign ordering
that maximizes the separation of its original scores. -/
private theorem twoSigns_le (offset u v : Θ → ℝ)
    (hb₁ : BddAbove (Set.range (fun z => offset z + u z)))
    (hb₂ : BddAbove (Set.range (fun z => offset z - u z)))
    (h : ∀ i j, |v i - v j| ≤ |u i - u j|) :
    signTop (fun z => offset z + v z) + signTop (fun z => offset z - v z) ≤
      signTop (fun z => offset z + u z) + signTop (fun z => offset z - u z) := by
  have hp (z : Θ) : offset z + u z ≤ signTop (fun a => offset a + u a) :=
    le_csSup hb₁ ⟨z,rfl⟩
  have hm (z : Θ) : offset z - u z ≤ signTop (fun a => offset a - u a) :=
    le_csSup hb₂ ⟨z,rfl⟩
  let bound := signTop (fun z => offset z + u z) + signTop (fun z => offset z - u z)
  have pair (i j : Θ) : offset i + v i + (offset j - v j) ≤ bound := by
    have hh := (le_abs_self (v i-v j)).trans (h i j)
    dsimp [bound]
    rcases le_total (u j) (u i) with hij | hij
    · rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hh
      linarith [hp i, hm j]
    · rw [abs_of_nonpos (sub_nonpos.mpr hij)] at hh
      linarith [hm i, hp j]
  apply le_sub_iff_add_le.mp
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i,rfl⟩
  have hr : signTop (fun z => offset z - v z) ≤ bound - (offset i + v i) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    linarith [pair i j]
  change offset i + v i ≤ bound - _
  linarith

/-- The unnormalized signed supremum including an arbitrary fixed offset
for each parameter setting. -/
@[expose] public noncomputable def offsetWidth {n : ℕ} (a : Θ → ℝ) (v : Fin n → Θ → ℝ) : ℝ :=
  𝔼 σ : Fin n → Bool, signTop (fun z => a z + ∑ i, fairSign (σ i) * v i z)

/-- Split the uniform finite probability into the first bit and the sign tail. -/
private theorem split_sign_word {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (𝔼 σ, f σ) = 𝔼 b : Bool, 𝔼 τ : Fin n → Bool, f (Fin.cons b τ) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  calc
    _ = 𝔼 pair : Bool × (Fin n → Bool), f (Fin.cons pair.1 pair.2) :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]

omit [Nonempty Θ] in
/-- Uniform sign words split into two independent pieces, with the head
sign averaged after contracting the tail. -/
private theorem offsetWidth_succ {n : ℕ} (a : Θ → ℝ) (v : Fin (n+1) → Θ → ℝ) :
    offsetWidth a v = 𝔼 b : Bool, offsetWidth
      (fun z => a z + fairSign b * v 0 z) (fun i : Fin n => v i.succ) := by
  unfold offsetWidth
  rw [split_sign_word]
  simp [Fin.sum_univ_succ, add_assoc]

/-- The mean over the two possible values of the head sign. -/
private theorem bool_average (f : Bool → ℝ) :
    (𝔼 b, f b) = (f true + f false)/2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.univ_bool]
  simp

omit [Nonempty Θ] in
/-- The absolute contribution of all remaining terms is bounded uniformly
over the parameters, even when some coordinates share a row. -/
private theorem sumBound {n : ℕ} (v : Fin n → Θ → ℝ) {B : ℝ}
    (hv : ∀ i z, |v i z| ≤ B) (σ : Fin n → Bool) (z : Θ) :
    |∑ i, fairSign (σ i)*v i z| ≤ ∑ _ : Fin n, B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases he : σ i <;> simpa [he, fairSign] using hv i z

/-- Scalar contraction for an arbitrary parameter class on a finite record.
Only the pairs of scores actually attained need satisfy the contraction.
A distinct loss can be used at each labeled sample point. -/
public theorem offsetWidth_contraction {n : ℕ} (a : Θ → ℝ) (u v : Fin n → Θ → ℝ)
    {A B : ℝ} (ha : ∀ z, |a z| ≤ A) (hu : ∀ i z, |u i z| ≤ B)
    (hv : ∀ i z, |v i z| ≤ B) (h : ∀ i z w, |v i z - v i w| ≤ |u i z - u i w|) :
    offsetWidth a v ≤ offsetWidth a u := by
  induction n generalizing a A with
  | zero =>
    simp [offsetWidth, Finset.univ_eq_empty]
  | succ n ih =>
    rw [offsetWidth_succ, offsetWidth_succ]
    let tailV := fun i : Fin n => v i.succ
    let mid := fun (b : Bool) (τ : Fin n → Bool) => signTop
      (fun z => (a z + fairSign b * u 0 z) + ∑ i, fairSign (τ i)*tailV i z)
    calc
      _ ≤ 𝔼 b, 𝔼 τ, mid b τ := by
        unfold offsetWidth
        rw [Finset.expect_comm, Finset.expect_comm (Finset.univ : Finset Bool)]
        apply Finset.expect_le_expect
        intro τ _
        let rest := fun z => a z + ∑ i, fairSign (τ i)*tailV i z
        have hr (z : Θ) : |rest z| ≤ A + ∑ _ : Fin n, B :=
          (abs_add_le _ _).trans (add_le_add (ha _) (sumBound tailV (fun i => hv i.succ) τ z))
        have bp : BddAbove (Set.range fun z => rest z + u 0 z) := by
          refine ⟨A + (∑ _ : Fin n, B) + B, ?_⟩
          rintro _ ⟨z,rfl⟩
          linarith [(abs_le.mp (hr z)).2, (abs_le.mp (hu 0 z)).2]
        have bm : BddAbove (Set.range fun z => rest z - u 0 z) := by
          refine ⟨A + (∑ _ : Fin n, B) + B, ?_⟩
          rintro _ ⟨z,rfl⟩
          linarith [(abs_le.mp (hr z)).2, (abs_le.mp (hu 0 z)).1]
        rw [bool_average, bool_average]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        simpa [mid, rest, tailV, fairSign, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
          using twoSigns_le rest (u 0) (v 0) bp bm (h 0)
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro b _
        refine ih (a := fun z => a z + fairSign b * u 0 z)
          (u := fun i => u i.succ) (v := fun i => v i.succ) (A := A+B) ?_
          (fun i => hu i.succ) (fun i => hv i.succ) (fun i => h i.succ)
        intro z
        refine (abs_add_le _ _).trans (add_le_add (ha _) ?_)
        cases b <;> simpa [fairSign] using hu 0 z

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
