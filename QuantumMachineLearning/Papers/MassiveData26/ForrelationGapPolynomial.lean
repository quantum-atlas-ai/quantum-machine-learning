module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationRounding
public import QuantumMachineLearning.Papers.MassiveData26.ThresholdApproximation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# A coherent polynomial for the Forrelation promise gap

The probability of passing the signed-score test on independent trials
is itself a polynomial in the one-shot probability. Composing it with
the squared signal gives a bounded even polynomial for QSVT. Hoeffding's
bound gives degree proportional to the inverse squared gap and
`log(1/η)`, with no dependence on the number of addresses.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Polynomial
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore empiricalScore_tail)
open Qatlib.Papers.KForrelation20.MainResults (toSign)
open Qatlib.Concepts.QspSimulation.Achievability (HasRealParity)
open Qatlib.Concepts.QsvtCore.LinearSystems (exists_phases_of_bounded)
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Qatlib.Concepts.TrotterFormula.SuzukiFourth (responseP)

noncomputable section
@[expose] public section

/-- The empirical signed-score decision on the record of Boolean outcomes. -/
abbrev forrelationScorePass {m : ℕ} (δ : ℝ) (record : Fin m → Bool) : Prop :=
  3 * δ / 4 ≤ empiricalScore toSign record

/-- The empirical decision probability, with the singular value as input. -/
def forrelationGapPolynomial (m : ℕ) (δ : ℝ) : Polynomial ℝ := by
  classical
  exact (∑ record ∈ Finset.univ.filter (forrelationScorePass (m := m) δ),
    ∏ i : Fin m, if record i then X else 1 - X).comp (X ^ 2)

/-- The empirical decision polynomial has even parity. -/
theorem forrelationGapPolynomial_even (m : ℕ) (δ : ℝ) :
    HasRealParity (2 * m) (forrelationGapPolynomial m δ) := by
  unfold HasRealParity
  rw [pow_mul]
  norm_num
  apply Polynomial.funext
  intro x
  simp only [forrelationGapPolynomial, eval_comp, eval_neg, eval_X, eval_pow, neg_sq]

/-- The decision polynomial has degree at most twice the trial count. -/
theorem forrelationGapPolynomial_degree (m : ℕ) (δ : ℝ) :
    (forrelationGapPolynomial m δ).natDegree ≤ 2 * m := by
  classical
  let q : Polynomial ℝ := ∑ record ∈ Finset.univ.filter (forrelationScorePass (m := m) δ),
    ∏ i : Fin m, if record i then X else 1 - X
  change (q.comp (X ^ 2)).natDegree ≤ 2 * m
  have hq : q.natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro record _
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases record i
        · simp only [Bool.false_eq_true, ite_false]
          exact natDegree_sub_le_of_le (by simp : (1 : Polynomial ℝ).natDegree ≤ 1)
            (by simp : (X : Polynomial ℝ).natDegree ≤ 1)
        · simp
      _ = _ := by simp
  exact natDegree_comp_le.trans (by
    rw [natDegree_X_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hq)

/-- On the unit interval of squared amplitudes the polynomial is the
actual probability of passing the independent signed-score test. -/
theorem forrelationGapPolynomial_eval (m : ℕ) (δ x : ℝ) (hx : |x| ≤ 1) :
    have hμ : |2 * x ^ 2 - 1| ≤ 1 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs, one_pow] at hsq
      exact abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith⟩
    (forrelationGapPolynomial m δ).eval x =
      (forrelationRoundSign (2 * x ^ 2 - 1) hμ).probEvent (forrelationScorePass (m := m) δ) := by
  classical
  dsimp only
  unfold forrelationGapPolynomial FinDist.probEvent FinDist.probOf
  rw [eval_comp]
  simp only [eval_finsetSum, eval_prod, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro record _
  apply Finset.prod_congr rfl
  intro i _
  cases record i <;> simp [forrelationRoundSign]
  ring

/-- The decision polynomial is bounded and its squared response separates
the two one-shot acceptance bands with the stated Hoeffding budget. -/
theorem forrelationGapPolynomial_response {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2)
    (x : ℝ) (hx : |x| ≤ 1) :
    let a := (forrelationGapPolynomial m δ).eval x
    a ∈ Set.Icc 0 1 ∧
      (x ^ 2 ≤ (1 + δ / 2) / 2 → a ^ 2 ≤ η) ∧
      ((1 + δ) / 2 ≤ x ^ 2 → 1 - η ≤ a ^ 2) := by
  classical
  let μ := 2 * x ^ 2 - 1
  have hμ : |μ| ≤ 1 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, one_pow] at hsq
    dsimp only [μ]
    exact abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith⟩
  let law := forrelationRoundSign μ hμ
  let good := forrelationScorePass (m := m) δ
  let bad (r : Fin m → Bool) := δ / 4 ≤ |empiricalScore toSign r - μ|
  have hsum : law.probEvent good + law.probEvent (fun r => ¬ good r) = 1 := by
    unfold FinDist.probEvent
    rw [Finset.sum_filter_add_sum_filter_not]
    exact law.sum_probOf m
  have hnonneg (P : (Fin m → Bool) → Prop) [DecidablePred P] : 0 ≤ law.probEvent P :=
    Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun j _ => law.nonneg (r j)
  have hmono (P Q : (Fin m → Bool) → Prop) [DecidablePred P] [DecidablePred Q]
      (h : ∀ r, P r → Q r) : law.probEvent P ≤ law.probEvent Q := by
    unfold FinDist.probEvent
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h r (Finset.mem_filter.mp hr).2⟩)
      (fun r _ _ => Finset.prod_nonneg fun j _ => law.nonneg (r j))
  have htail : law.probEvent bad ≤ η / 2 := by
    have h := empiricalScore_tail law toSign hm (fun b => by cases b <;> norm_num [toSign])
      (show 0 < δ / 4 by positivity)
    have hmean : law.expect toSign = μ := forrelationRoundSign_expect μ hμ
    rw [hmean] at h
    calc
      _ ≤ 2 * Real.exp (-(m : ℝ) * (δ / 4) ^ 2 / 2) := h
      _ ≤ 2 * Real.exp (-Real.log (4 / η)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        nlinarith [hbudget]
      _ = _ := by
        rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 4 / η), inv_div]
        ring
  have hprob : (forrelationGapPolynomial m δ).eval x = law.probEvent good :=
    forrelationGapPolynomial_eval m δ x hx
  let p := law.probEvent good
  have hp0 : 0 ≤ p := hnonneg good
  have hp1 : p ≤ 1 := by
    have h := hnonneg (fun r => ¬ good r)
    linarith [hsum]
  dsimp only
  rw [hprob]
  refine ⟨⟨hp0, hp1⟩, ?_, ?_⟩
  · intro hlo
    have hu : p ≤ η / 2 := (hmono good bad (fun r hr => by
      change 3 * δ / 4 ≤ empiricalScore toSign r at hr
      exact (by dsimp only [μ]; linarith : δ / 4 ≤ empiricalScore toSign r - μ).trans
        (le_abs_self _))).trans htail
    have hp : p ^ 2 ≤ p := by
      rw [pow_two]
      exact mul_le_of_le_one_right hp0 hp1
    exact hp.trans (hu.trans (by linarith))
  · intro hhi
    have hfail : law.probEvent (fun r => ¬ good r) ≤ η / 2 :=
      (hmono _ _ (fun r hr => by
        have hh : empiricalScore toSign r < 3 * δ / 4 := lt_of_not_ge hr
        exact (by dsimp only [μ]; linarith : δ / 4 ≤ -(empiricalScore toSign r - μ)).trans
          (neg_le_abs _))).trans htail
    have hp : 1 - η / 2 ≤ p := by linarith [hsum, hfail]
    nlinarith [sq_nonneg (p - 1)]

/-- The phase construction for the source promise gap, before substituting
the single-shot physical Forrelation query word. -/
theorem forrelation_gap_phases {m : ℕ} (hm : 0 < m) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    ∃ (base : ℂ) (phases : List ℂ), IsPhase base ∧ (∀ z ∈ phases, IsPhase z) ∧
      phases.length = 2 * m ∧
      ∀ x : ℝ, |x| ≤ 1 →
        let amplified := (((responseP base phases).eval (x : ℂ)).re) ^ 2
        (x ^ 2 ≤ (1 + δ / 2) / 2 → amplified ≤ η) ∧
        ((1 + δ) / 2 ≤ x ^ 2 → 1 - η ≤ amplified) := by
  obtain ⟨base, phases, hbase, hphases, hlen, _, he⟩ := exists_phases_of_bounded
    (degree_le_of_natDegree_le (forrelationGapPolynomial_degree m δ))
    (forrelationGapPolynomial_even m δ) (fun x hx => by
      have h := (forrelationGapPolynomial_response hm hδ hη hbudget x (abs_le.mpr hx)).1
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  refine ⟨base, phases, hbase, hphases, hlen, fun x hx => ?_⟩
  dsimp only
  rw [he x]
  exact (forrelationGapPolynomial_response hm hδ hη hbudget x hx).2

end
end
end QuantumMachineLearning.Papers.MassiveData26
