module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ScalarContraction
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-!
# Absolute signed suprema of phase functions

An optional zero function supplies the positive part on each sign word.
The two positive parts have the same mean under sign reversal. This costs
a factor two and does not require a postprocessing function to be odd.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

variable {Θ : Type*} [Nonempty Θ]

/-- The absolute signed-sum supremum before division by the record size. -/
@[expose] public noncomputable def absoluteWidth {n : ℕ} (v : Fin n → Θ → ℝ) : ℝ :=
  𝔼 σ : Fin n → Bool, signTop (fun θ => |∑ i, fairSign (σ i)*v i θ|)

/-- Take values of an arbitrary function, together with the legal extra value zero. -/
@[expose] public def addZero (f : Θ → ℝ) : Option Θ → ℝ
  | none => 0
  | some θ => f θ

omit [Nonempty Θ] in
/-- Pointwise signed sums are absolutely bounded even for an infinite parameter set. -/
private theorem entryBound {n : ℕ} (v : Fin n → Θ → ℝ) {B : ℝ}
    (hv : ∀ i θ, |v i θ| ≤ B) (σ : Fin n → Bool) (θ : Θ) :
    |∑ i, fairSign (σ i)*v i θ| ≤ ∑ _ : Fin n, B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases h : σ i <;> simpa [h,fairSign] using hv i θ

/-- Restoring the option of zero never gives more than the absolute supremum. -/
private theorem zeroWidth_le_absolute {n : ℕ} (v : Fin n → Θ → ℝ) {B : ℝ}
    (hv : ∀ i θ, |v i θ| ≤ B) :
    offsetWidth (fun _ => 0) (fun i => addZero (v i)) ≤ absoluteWidth v := by
  apply Finset.expect_le_expect
  intro σ _
  let S := fun θ => ∑ i, fairSign (σ i)*v i θ
  have hb : BddAbove (Set.range fun θ => |S θ|) := by
    refine ⟨∑ _ : Fin n, B, ?_⟩
    rintro _ ⟨θ,rfl⟩
    exact entryBound v hv σ θ
  have each (θ : Θ) : |S θ| ≤ signTop (fun a => |S a|) := le_csSup hb ⟨θ,rfl⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨o,rfl⟩
  cases o with
  | none => simpa [addZero] using (abs_nonneg (S (Classical.ofNonempty : Θ))).trans (each _)
  | some θ => simpa [addZero, S] using (le_abs_self (S θ)).trans (each θ)

/-- Splitting positive and negative signed suprema costs at most a factor two. -/
private theorem absolute_le_twice_zero {n : ℕ} (v : Fin n → Θ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i θ, |v i θ| ≤ B) :
    absoluteWidth v ≤ 2*offsetWidth (fun _ => 0) (fun i => addZero (v i)) := by
  let S := fun (σ : Fin n → Bool) (o : Option Θ) => ∑ i, fairSign (σ i)*addZero (v i) o
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have each (σ : Fin n → Bool) (o : Option Θ) : S σ o ≤ signTop (S σ) := by
    refine le_csSup ?_ ⟨o,rfl⟩
    refine ⟨∑ _ : Fin n, B, ?_⟩
    rintro _ ⟨o,rfl⟩
    refine (le_abs_self _).trans (entryBound (fun i => addZero (v i)) ?_ σ o)
    rintro i (_|θ) <;> simp [addZero,hB,hv]
  have hn (σ : Fin n → Bool) : 0 ≤ signTop (S σ) := by simpa [S,addZero] using each σ none
  have neg (σ : Fin n → Bool) (θ : Θ) : S (e σ) (some θ) = -S σ (some θ) := by
    have h (i : Fin n) : fairSign ((e σ) i) = -fairSign (σ i) := fairSign_not _
    simp [S,h,Finset.sum_neg_distrib]
  have point (σ : Fin n → Bool) :
      signTop (fun θ => |∑ i, fairSign (σ i)*v i θ|) ≤ signTop (S σ) + signTop (S (e σ)) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨θ,rfl⟩
    change |S σ (some θ)| ≤ _
    have hp := each σ (some θ)
    have hm := each (e σ) (some θ)
    rw [neg] at hm
    rcases le_total 0 (S σ (some θ)) with h | h
    · rw [abs_of_nonneg h]
      linarith [hn (e σ)]
    · rw [abs_of_nonpos h]
      linarith [hn σ]
  have h := Finset.expect_le_expect (s := Finset.univ) (fun σ _ => point σ)
  have he := Fintype.expect_equiv e (fun σ => signTop (S (e σ))) (fun σ => signTop (S σ))
    (fun _ => rfl)
  simpa only [absoluteWidth, offsetWidth, zero_add, Finset.expect_add_distrib, he, two_mul, S]
    using h

/-- Absolute scalar contraction at every coordinate of a deterministic
record for a single possibly nonsymmetric postcomposition fixing zero. -/
public theorem absoluteWidth_contraction {n : ℕ} (v : Fin n → Θ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i θ, |v i θ| ≤ B) (ψ : ℝ → ℝ) (hz : ψ 0 = 0)
    (hl : ∀ a b, |ψ a - ψ b| ≤ |a-b|) :
    absoluteWidth (fun i θ => ψ (v i θ)) ≤ 2 * absoluteWidth v := by
  have hψ (z : ℝ) : |ψ z| ≤ |z| := by simpa [hz] using hl z 0
  have hopt (i : Fin n) (o : Option Θ) : |addZero (v i) o| ≤ B := by
    cases o <;> simp [addZero,hB,hv]
  have hem (i : Fin n) (o : Option Θ) :
      addZero (fun θ => ψ (v i θ)) o = ψ (addZero (v i) o) := by cases o <;> simp [addZero,hz]
  refine (absolute_le_twice_zero _ hB (fun i θ => (hψ _).trans (hv i θ))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (offsetWidth_contraction (A := 0) (B := B) (fun _ : Option Θ => 0)
    (fun i => addZero (v i)) (fun i => addZero (fun θ => ψ (v i θ))) (by simp) hopt ?_ ?_).trans
    (zeroWidth_le_absolute v hv)
  · intro i o
    rw [hem]
    exact (hψ _).trans (hopt i o)
  · intro i o z
    rw [hem,hem]
    exact hl _ _

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
