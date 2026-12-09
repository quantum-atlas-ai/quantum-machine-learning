module

public import QuantumMachineLearning.Papers.InformationBounds21.JointSignReadout
public import QuantumMachineLearning.Papers.LearningExperiments21.ObservableBellBasis
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two-stage simultaneous Pauli estimator

Theorem 2 and Appendix E.1(c) of arXiv:2101.02464v2 first estimate the
magnitudes with a classical Bell record, then measure signs only above
the magnitude threshold. The probabilities below are obtained by
averaging the all-correct quantum branch over the independent Bell record.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
local notation "lockedPauli" => Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord
open Qatlib.Concepts.ProbabilityCore.Concentration (independent eventMass)
open QuantumMachineLearning.Papers.LearningExperiments21 (bellRegisterToBool reindexForBell reindexForBell_trace
  reindexForBell_pauli_trace)
open scoped BigOperators Classical ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- Use independent Bell pairs to estimate the magnitude of a Pauli expectation. -/
def bellMagnitudeEstimate {n m : ℕ} (word : Fin n → Fin 4) (record : Fin m → (Fin n → Bool × Bool)) :
    ℝ :=
  Real.sqrt (max 0 (empiricalScore (bellWordScore word) record))

/-- Request sign measurements only for the magnitudes above the source threshold. -/
def signRequests {k : ℕ} (magnitudes : Fin k → ℝ) (ε : ℝ) : Finset (Fin k) :=
  Finset.univ.filter (fun j => 2 * ε / 3 < magnitudes j)

/-- Small magnitudes are reported as zero. The other outputs use the measured sign. -/
def signedPauliPrediction {k : ℕ} (magnitudes : Fin k → ℝ) (sign : Fin k → Bool) (ε : ℝ)
    (j : Fin k) : ℝ :=
  if j ∈ signRequests magnitudes ε then signScore (sign j) * magnitudes j else 0

/-- On an accurate magnitude record, every sign request has a true gap of
at least ε/3. -/
theorem signRequests_gap {k : ℕ} (magnitudes target : Fin k → ℝ) {ε : ℝ}
    (hgood : ∀ j, abs (magnitudes j - |target j|) < ε / 3)
    {j : Fin k} (hj : j ∈ signRequests magnitudes ε) : ε / 3 ≤ |target j| := by
  have hthreshold := (Finset.mem_filter.mp hj).2
  exact le_of_lt (by linarith [lt_of_le_of_lt (le_abs_self _) (hgood j)])

/-- Accurate magnitudes and correct signs at the requested indices give the
desired uniform signed error. -/
theorem signedPauliPrediction_accurate {k : ℕ} (magnitudes target : Fin k → ℝ)
    (sign : Fin k → Bool) {ε : ℝ} (hε : 0 < ε)
    (hgood : ∀ j, abs (magnitudes j - |target j|) < ε / 3)
    (hsign : ∀ j ∈ signRequests magnitudes ε, sign j = decide (0 ≤ target j)) :
    ∀ j, |signedPauliPrediction magnitudes sign ε j - target j| < ε := by
  intro j
  by_cases hj : j ∈ signRequests magnitudes ε
  · rw [signedPauliPrediction, ite_eq_left hj, hsign j hj]
    by_cases ht : 0 ≤ target j
    · simp only [signScore, decide_eq_true ht, ↓reduceIte, one_mul]
      have he := hgood j
      rw [abs_of_nonneg ht] at he
      linarith
    · simp only [signScore, decide_eq_false ht, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have he : -magnitudes j - target j = -(magnitudes j - |target j|) := by
        rw [abs_of_nonpos (le_of_not_ge ht)]
        ring
      rw [he, abs_neg]
      linarith [hgood j]
  · rw [signedPauliPrediction, ite_eq_right hj, zero_sub, abs_neg]
    have hm : magnitudes j ≤ 2 * ε / 3 := by
      apply le_of_not_gt
      intro h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    linarith [lt_of_le_of_lt (neg_le_abs (magnitudes j - |target j|)) (hgood j)]

/-- The probability of the entirely correct sign branch, in the requested
index order, on the retained copies. The algorithm measures both outcomes
of each corresponding majority projector. -/
def requestedPauliSignBranchWeight {n m k : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (words : Fin k → Fin n → Fin 4) (requests : Finset (Fin k)) : ℝ :=
  let step := List.ofFn fun i => pauliSignBranch (m := m) ρ (words (requests.orderEmbOfFin rfl i))
  let population := copyTensor (m := m) fun _ => ρ
  let M := orderedProjectorProduct step
  (trace (M * population * Mᴴ)).re

/-- The all-correct branch over good Bell records certifies simultaneous
signed error less than ε. Its weight is at least one minus the sum of the
Bell-stage and retained-copy failure bounds. -/
theorem twoStage_pauli_accuracy_mass_lower {n k pairs retained : ℕ}
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hpairs : 0 < pairs) (hretained : 0 < retained)
    (words : Fin k → Fin n → Fin 4) {ε : ℝ} (hε : 0 < ε) :
    let law := bellWordLaw (reindexForBell ρ) (hρ.submatrix (bellRegisterToBool n))
      ((reindexForBell_trace ρ).trans htr)
    let recordLaw := independent (fun _ : Fin pairs => law)
    let actual (j : Fin k) := (trace (lockedPauli (words j) * ρ)).re
    1 - (k * (2 * Real.exp (-(pairs : ℝ) * (ε / 3) ^ 4 / 2)) +
      8 * k * Real.exp (-(retained : ℝ) * (ε / 3) ^ 2 / 2)) ≤
      ∑ record, recordLaw.prob record *
        (let magnitude (j : Fin k) := bellMagnitudeEstimate (words j) record
         if ∀ j, abs (magnitude j - |actual j|) < ε / 3 then
           requestedPauliSignBranchWeight (m := retained) ρ words (signRequests magnitude ε)
         else 0) := by
  let law := bellWordLaw (reindexForBell ρ) (hρ.submatrix (bellRegisterToBool n))
    ((reindexForBell_trace ρ).trans htr)
  let p := independent (fun _ : Fin pairs => law)
  let actual (j : Fin k) := (trace (lockedPauli (words j) * ρ)).re
  let magnitude (r : Fin pairs → (Fin n → Bool × Bool)) (j : Fin k) :=
    bellMagnitudeEstimate (words j) r
  let good r := ∀ j, abs (magnitude r j - |actual j|) < ε / 3
  let B : ℝ := k * (2 * Real.exp (-(pairs : ℝ) * (ε / 3) ^ 4 / 2))
  let L : ℝ := 8 * k * Real.exp (-(retained : ℝ) * (ε / 3) ^ 2 / 2)
  have hε' : 0 < ε / 3 := by linarith
  have hbell : eventMass p (fun r => ¬ good r) ≤ B := by
    have heq (j : Fin k) : (trace
      (QuantumMachineLearning.Papers.InformationBounds21.pauliWord (words j) * reindexForBell ρ)).re =
      actual j := congrArg Complex.re (reindexForBell_pauli_trace ρ (words j))
    have hh := bellWord_magnitudes_tail hpairs (reindexForBell ρ) (hρ.submatrix (bellRegisterToBool n))
      ((reindexForBell_trace ρ).trans htr) words hε'
    refine le_trans ?_ hh
    unfold eventMass Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      simp only [good, not_forall, not_lt, magnitude, bellMagnitudeEstimate, heq] at hr ⊢
      exact hr
    · intro r _ _
      exact p.nonneg r
  have hsingle (r) : 1 - (if ¬ good r then (1 : ℝ) else 0) - L ≤
      (if good r then requestedPauliSignBranchWeight (m := retained) ρ words
        (signRequests (magnitude r) ε) else 0) := by
    by_cases hr : good r
    · simp only [hr, not_true_eq_false, ↓reduceIte, sub_zero]
      let S := signRequests (magnitude r) ε
      have hs := sequential_pauli_sign_failure_le ρ hρ htr hretained
        (fun j => words (S.orderEmbOfFin rfl j)) hε'
        (fun j => signRequests_gap (magnitude r) actual hr (S.orderEmbOfFin_mem rfl j))
      change 1 - requestedPauliSignBranchWeight (m := retained) ρ words S ≤ _ at hs
      have hsize : (S.card : ℝ) ≤ k := by
        exact_mod_cast (show S.card ≤ k from by simpa using Finset.card_le_univ S)
      have hbound : 8 * (S.card : ℝ) * Real.exp (-(retained : ℝ) * (ε / 3) ^ 2 / 2) ≤ L := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by norm_num)) (Real.exp_nonneg _)
      have h := hs.trans hbound
      linarith
    · simp only [hr, not_false_eq_true, ↓reduceIte, sub_self, zero_sub]
      exact neg_nonpos.mpr (by dsimp [L]; positivity)
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun r _ => mul_le_mul_of_nonneg_left (hsingle r) (p.nonneg r))
  have hbadMass : (∑ r, p.prob r * (if ¬ good r then (1 : ℝ) else 0)) =
      eventMass p (fun r => ¬ good r) := by
    simp only [eventMass, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have htotal : (∑ r, p.prob r * (1 - (if ¬ good r then (1 : ℝ) else 0) - L)) =
      1 - (eventMass p (fun r => ¬ good r) + L) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hbadMass, ← Finset.sum_mul,
      p.sum_one, one_mul, sub_add_eq_sub_sub]
  rw [htotal] at h
  exact (by linarith : 1 - (B + L) ≤ 1 - (eventMass p (fun r => ¬ good r) + L)).trans h

private theorem exp_budget {c δ rate : ℝ} (hδ : 0 < δ) (hcd : δ < c) (hRate : 0 < rate) :
    let m := ⌈2 * Real.log (c / δ) / rate⌉₊
    0 < m ∧ c * Real.exp (-(m : ℝ) * rate / 2) ≤ δ := by
  let m := ⌈2 * Real.log (c / δ) / rate⌉₊
  have hc : 0 < c := hδ.trans hcd
  have hlog : 0 < Real.log (c / δ) := Real.log_pos ((one_lt_div hδ).mpr hcd)
  have hceil : 2 * Real.log (c / δ) / rate ≤ (m : ℝ) := Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · exact_mod_cast (div_pos (by positivity : 0 < 2 * Real.log (c / δ)) hRate).trans_le hceil
  · have hbudget := (div_le_iff₀ hRate).mp hceil
    have harg : -(m : ℝ) * rate / 2 ≤ -Real.log (c / δ) := by linarith
    calc
      _ ≤ c * Real.exp (-Real.log (c / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hc.le
      _ = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos hc hδ), inv_div, mul_comm, div_mul_cancel₀ _ hc.ne']

/-- A quantitative form of Theorem 2. Two copies per Bell record and one
per retained register are used. The schedules depend on the number of
requested observables, the desired accuracy, and the failure tolerance. -/
theorem twoStage_pauli_accuracy_budget {n k : ℕ} (hk : 0 < k)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (words : Fin k → Fin n → Fin 4) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let pairs := ⌈2 * Real.log ((2 * k) / (δ / 2)) / (ε / 3) ^ 4⌉₊
    let retained := ⌈2 * Real.log ((8 * k) / (δ / 2)) / (ε / 3) ^ 2⌉₊
    let law := bellWordLaw (reindexForBell ρ) (hρ.submatrix (bellRegisterToBool n))
      ((reindexForBell_trace ρ).trans htr)
    let recordLaw := independent (fun _ : Fin pairs => law)
    let actual (j : Fin k) := (trace (lockedPauli (words j) * ρ)).re
    1 - δ ≤ ∑ record, recordLaw.prob record *
        (let magnitude (j : Fin k) := bellMagnitudeEstimate (words j) record
         if ∀ j, abs (magnitude j - |actual j|) < ε / 3 then
           requestedPauliSignBranchWeight (m := retained) ρ words (signRequests magnitude ε)
         else 0) := by
  have hε' : 0 < ε / 3 := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ' : 0 < δ / 2 := by linarith
  let pairs := ⌈2 * Real.log ((2 * (k : ℝ)) / (δ / 2)) / (ε / 3) ^ 4⌉₊
  let retained := ⌈2 * Real.log ((8 * (k : ℝ)) / (δ / 2)) / (ε / 3) ^ 2⌉₊
  have hpairs : 0 < pairs ∧ 2 * k * Real.exp (-(pairs : ℝ) * (ε / 3) ^ 4 / 2) ≤ δ / 2 :=
    exp_budget hδ' (by linarith : δ / 2 < 2 * (k : ℝ)) (pow_pos hε' 4)
  have hretained : 0 < retained ∧ 8 * k * Real.exp (-(retained : ℝ) * (ε / 3) ^ 2 / 2) ≤ δ / 2 :=
    exp_budget hδ' (by linarith : δ / 2 < 8 * (k : ℝ)) (pow_pos hε' 2)
  have hbell : k * (2 * Real.exp (-(pairs : ℝ) * (ε / 3) ^ 4 / 2)) ≤ δ / 2 := by
    rw [← mul_assoc, mul_comm (k : ℝ) 2]
    exact hpairs.2
  have h := twoStage_pauli_accuracy_mass_lower ρ hρ htr hpairs.1 hretained.1 words hε
  refine le_trans ?_ h
  linarith [hretained.2]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
