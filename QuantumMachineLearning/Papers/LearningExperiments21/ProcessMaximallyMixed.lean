module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessAncillaPreparation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The maximally mixed process in the two-qubit gate model

The null process of Corollary 2 prepares one Bell state per site and then
performs one replacement SWAP per site. The word uses the two zero-initialized
n-qubit ancillary registers of Appendix F.2 of arXiv:2112.00778v1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)

noncomputable section
@[expose] public section

/-- A Bell-pair amplitude on the replacement and environment wires at a site. -/
def processBellPair (p : Bool × Bool) : ℂ :=
  if p.1 = p.2 then (Real.sqrt (1 / 2) : ℝ) else 0

/-- Each Bell pair is normalized in the ordered Boolean basis. -/
theorem processBellPair_normalized : ∑ p, ‖processBellPair p‖ ^ 2 = 1 := by
  have h : (Real.sqrt (1 / 2)) ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by positivity)
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, processBellPair, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), h]

/-- A product of Bell pairs retains a distinct environment record for every output label. -/
private theorem bellPairProduct_matched (n : ℕ) :
    pairAncillaAmplitude (fun _ : Fin n => processBellPair) =
      matchedProcessAmplitude (Function.Embedding.refl (Reg n))
        (fun _ => ((Real.sqrt (1 / 2) : ℝ) : ℂ) ^ n) := by
  funext p
  obtain ⟨x, y⟩ := p
  change (∏ i : Fin n, if x i = y i then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0) =
    if y = x then ((Real.sqrt (1 / 2) : ℝ) : ℂ) ^ n else 0
  by_cases h : y = x
  · subst y
    simp
  · have hxy : ∃ i, x i ≠ y i := by
      by_contra! hall
      exact h (funext fun i => (hall i).symm)
    obtain ⟨i, hi⟩ := hxy
    rw [ite_eq_right h, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ite_eq_right hi, mul_zero]

/-- Discarding the environment of the prepared Bell pairs yields I/2ⁿ. -/
theorem bellPairProduct_marginal (n : ℕ) :
    (outerProduct (pairAncillaAmplitude (fun _ : Fin n => processBellPair))).traceRight =
      pauliNullState n := by
  rw [bellPairProduct_matched, matchedProcessAmplitude_marginal]
  have h : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h' : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = (2 : ℝ)⁻¹ := by
      rw [← pow_two, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [← Complex.ofReal_mul, h', Complex.ofReal_inv]
    norm_num
  ext x y
  simp only [map_pow, Complex.conj_ofReal, ← mul_pow, h, inv_pow,
    Matrix.diagonal_apply, pauliNullState, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hxy : x = y <;> simp [hxy]

/-- The null process in Corollary 2 uses exactly 2n two-qubit gates with 2n zero ancillas. -/
theorem exists_nullProcessCircuit (n : ℕ) :
    ∃ W : List (TwoQubitProcessGate (ProcessWire n)), W.length = 2 * n ∧
      ∀ A : Matrix (Reg n) (Reg n) ℂ,
        evaluateProcessCircuit W A = constantOutputProcess (pauliNullState n) A := by
  obtain ⟨W, hlen, hW⟩ := exists_processPairPreparation (fun _ : Fin n => processBellPair)
    (fun _ => processBellPair_normalized)
  refine ⟨W ++ inputSwapWord n, by simp [hlen, two_mul], fun A => ?_⟩
  rw [evaluateProcessCircuit_replacer hW, bellPairProduct_marginal]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
