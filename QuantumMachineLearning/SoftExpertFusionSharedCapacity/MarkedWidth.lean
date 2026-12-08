module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.InteractionSupport
import Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.MarkovBrothers
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding the marked linear part by the original Walsh width

A multilinear polynomial remains in its vertex range on the full cube.
Scaling the marked entries by t stays in that cube. Its polynomial in t
therefore satisfies the locked Markov derivative bound at the origin.

-/

open scoped BigOperators
namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- A multilinear score on arbitrary real parameter entries. -/
@[expose] public noncomputable def multilinear {E V : Type*}
    (active : Finset E) (edge : E → Finset V) (z : E → ℝ) (u : V → ℝ) : ℝ :=
  ∑ e ∈ active, z e * ∏ v ∈ edge e, u v

/-- Holding the remaining bits fixed gives the affine interpolation of the two endpoint scores. -/
private theorem split_bit {E V : Type*} [DecidableEq V] (active : Finset E)
    (edge : E → Finset V) (z : E → ℝ) (u : V → ℝ) (v : V) :
    multilinear active edge z u =
      (1+u v)/2 * multilinear active edge z (Function.update u v 1) +
      (1-u v)/2 * multilinear active edge z (Function.update u v (-1)) := by
  unfold multilinear
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have away (S : Finset V) (h : v ∉ S) (t : ℝ) :
      (∏ i ∈ S, Function.update u v t i) = ∏ i ∈ S, u i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ v := by
      intro eq
      exact h (eq ▸ hi)
    rw [Function.update_of_ne hne]
  by_cases hv : v ∈ edge e
  · rw [← Finset.mul_prod_erase _ u hv,
      ← Finset.mul_prod_erase _ (Function.update u v 1) hv,
      ← Finset.mul_prod_erase _ (Function.update u v (-1)) hv]
    have he : v ∉ (edge e).erase v := by simp
    simp only [Function.update_self, away _ he]
    ring
  · rw [away _ hv, away _ hv]
    ring

/-- The full hypercube lies in any closed range interval that contains all signed scores. -/
public theorem multiaffine_box {E V : Type*} [DecidableEq V] (active : Finset E)
    (edge : E → Finset V) (z : E → ℝ) (lo hi : ℝ)
    (hvertex : ∀ s : V → ℝ, (∀ v, s v = 1 ∨ s v = -1) →
      multilinear active edge z s ∈ Set.Icc lo hi)
    (M : Finset V) (u : V → ℝ) (hu : ∀ v ∈ M, |u v| ≤ 1)
    (hout : ∀ v ∉ M, u v = 1 ∨ u v = -1) :
    multilinear active edge z u ∈ Set.Icc lo hi := by
  induction M using Finset.induction_on generalizing u with
  | empty => exact hvertex u (fun v => hout v (by simp))
  | @insert v M hv ih =>
    have endpt (t : ℝ) (ht : t = 1 ∨ t = -1) :
        multilinear active edge z (Function.update u v t) ∈ Set.Icc lo hi := by
      apply ih
      · intro i hiM
        have hne : i ≠ v := by
          intro eq
          exact hv (eq ▸ hiM)
        rw [Function.update_of_ne hne]
        exact hu i (Finset.mem_insert_of_mem hiM)
      · intro i hiM
        by_cases h : i = v
        · subst i
          simpa using ht
        · rw [Function.update_of_ne h]
          exact hout i (by simpa [h] using hiM)
    have ha := abs_le.mp (hu v (Finset.mem_insert_self ..))
    have hp := endpt 1 (Or.inl rfl)
    have hm := endpt (-1) (Or.inr rfl)
    rw [split_bit active edge z u v]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1+u v by linarith),
        mul_nonneg (sub_nonneg.mpr hm.1) (show 0 ≤ 1-u v by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 1+u v by linarith),
        mul_nonneg (sub_nonneg.mpr hm.2) (show 0 ≤ 1-u v by linarith)]

/-- Changing every marked coordinate by a common factor evaluates the marked polynomial. -/
public theorem marked_eval {E V : Type*} [DecidableEq V] (active : Finset E)
    (edge : E → Finset V) (z : E → ℝ) (M : Finset V) (s : V → ℝ) (t : ℝ) :
    (markedPolynomial active edge M (fun e => z e * ∏ i ∈ edge e, s i)).eval t =
      multilinear active edge z (fun i => s i * (if i ∈ M then t else 1)) := by
  classical
  simp only [markedPolynomial, multilinear, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.prod_ite]
  simp [Finset.filter_mem_eq_inter, mul_assoc]

/-- The absolute signed sum of all single-mark interactions is at most twice k squared times
the half-range. The constant two comes from the locked real Markov inequality. -/
public theorem single_mark_le {E V : Type*} [DecidableEq V] (active : Finset E)
    (edge : E → Finset V) (z : E → ℝ) (M : Finset V) (k : ℕ)
    (hk : ∀ e ∈ active, (edge e).card ≤ k) (mid W : ℝ) (hW : 0 ≤ W)
    (hvertex : ∀ s : V → ℝ, (∀ v, s v = 1 ∨ s v = -1) →
      multilinear active edge z s ∈ Set.Icc (mid-W) (mid+W))
    (s : V → ℝ) (hs : ∀ v, s v = 1 ∨ s v = -1) :
    |∑ e ∈ active, if ((edge e) ∩ M).card = 1 then z e * ∏ i ∈ edge e, s i else 0| ≤
      2*(k:ℝ)^2*W := by
  let val (e : E) := z e * ∏ i ∈ edge e, s i
  let q := markedPolynomial active edge M val
  have hq : q.natDegree ≤ k := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    exact (Polynomial.natDegree_monomial_le _).trans
      ((Finset.card_le_card Finset.inter_subset_left).trans (hk e he))
  have hd : (q - Polynomial.C mid).natDegree ≤ k :=
    (Polynomial.natDegree_sub_le ..).trans (max_le hq (by simp))
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      |(q - Polynomial.C mid).eval t| ≤ W := by
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    change |(markedPolynomial active edge M (fun e => z e * ∏ i ∈ edge e, s i)).eval t - mid| ≤ W
    rw [marked_eval active edge z M s t]
    have H := multiaffine_box active edge z (mid-W) (mid+W) hvertex M
      (fun i => s i * (if i ∈ M then t else 1)) (by
        intro i hi
        rcases hs i with h | h <;> simp [hi,h,abs_le.mpr ht]) (by
        intro i hi
        simpa [hi] using hs i)
    exact abs_le.mpr ⟨by linarith [H.1], by linarith [H.2]⟩
  have h := Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.markov_brothers_deriv_le
    hd hW hbound 0 (by constructor <;> norm_num)
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero] at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at h
  simpa [q, val, coefficient_one_marked] using h

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
