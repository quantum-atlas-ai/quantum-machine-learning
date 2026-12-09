module

public import QuantumMachineLearning.Papers.InformationBounds21.FinitePredictionCover
public import QuantumMachineLearning.Papers.InformationBounds21.QuantumPackingQueryBound
import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
import Mathlib.Tactic.Ring

/-!
# From a quantum predictor to identification of a packed target

The output of the learning stage is a classical predictor. If it is
close to the target in mean-square risk, Appendix C.1 of arXiv:2101.02464v2
decodes the packed label. The resulting decoder coarsens the learner's
output POVM and is therefore subject to the per-query dimension bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped BigOperators Classical ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- For k packed targets and at most n returned qubits per query, an
ε-accurate quantum predictor of success at least two thirds requires
4^(n*T) at least 2*k/3. -/
theorem packed_quantum_prediction_query_bound {X O R : Type} [Fintype X] [Fintype O]
    [Fintype R] [DecidableEq R] {k n : ℕ} (hk : 0 < k) (T : ℕ)
    (input : FinDist X) (candidate : Fin k → X → ℝ) (ε : ℝ)
    (hpack : ∀ i j, i ≠ j → 4 * ε < predictionRisk input (candidate i) (candidate j))
    (initial : QueryMemoryMatrix n R) (hinit : initial.PosSemidef) (htrace : initial.trace = 1)
    (query : ℕ → Fin k → QueryMemoryMatrix n R →ₗ[ℂ] QueryMemoryMatrix n R)
    (hpos : ∀ i j A, A.PosSemidef → (query i j A).PosSemidef)
    (htr : ∀ i j A, (query i j A).trace = A.trace)
    (hmemory : ∀ i j k A r s,
      (returnedRegisterBlock (query i j A) r s).trace =
        (returnedRegisterBlock (query i k A) r s).trace)
    (E : O → QueryMemoryMatrix n R) (hE : ∀ o, (E o).PosSemidef) (hcomplete : ∑ o, E o = 1)
    (prediction : O → X → ℝ) :
    let state (j : Fin k) := Nat.rec initial (fun i A => query i j A) T
    (∀ j, (2 : ℝ) / 3 ≤ ∑ o, if predictionRisk input (candidate j) (prediction o) ≤ ε
      then (trace (E o * state j)).re else 0) →
    (2 : ℝ) / 3 * k ≤ (4 : ℝ) ^ (n * T) := by
  dsimp only
  intro hgood
  have hnonempty : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let state (j : Fin k) (q : ℕ) : QueryMemoryMatrix n R := Nat.rec initial (fun i A => query i j A) q
  let decode (o : O) : Fin k :=
    if h : ∃ j, predictionRisk input (candidate j) (prediction o) ≤ ε
      then Classical.choose h else ⟨0, hk⟩
  have hdecode (o : O) (j : Fin k) (h : predictionRisk input (candidate j) (prediction o) ≤ ε) :
      decode o = j := by
    obtain ⟨x, _, hunique⟩ := identifies_packed_prediction input candidate hpack (prediction o) j h
    have hmem : ∃ i, predictionRisk input (candidate i) (prediction o) ≤ ε := ⟨j, h⟩
    simp only [decode, dite_eq_left hmem]
    exact (hunique _ (Classical.choose_spec hmem)).trans (hunique _ h).symm
  let aggregate (j : Fin k) := ∑ o, if decode o = j then E o else 0
  have hagg j : (aggregate j).PosSemidef := Matrix.posSemidef_sum _ (fun o _ => by
    split
    · exact hE o
    · exact Matrix.PosSemidef.zero)
  have htotal : (∑ j, aggregate j) = 1 := by
    simp only [aggregate]
    rw [Finset.sum_comm, ← hcomplete]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp
  have hstate (j : Fin k) (q : ℕ) : (state j q).PosSemidef := by
    induction q with
    | zero => exact hinit
    | succ q ih => exact hpos q j _ ih
  have hguess (j : Fin k) : (2 : ℝ) / 3 ≤ (trace (aggregate j * state j T)).re := by
    calc
      _ ≤ ∑ o, if predictionRisk input (candidate j) (prediction o) ≤ ε then
        (trace (E o * state j T)).re else 0 := hgood j
      _ ≤ ∑ o, if decode o = j then (trace (E o * state j T)).re else 0 := by
        apply Finset.sum_le_sum
        intro o _
        by_cases ho : predictionRisk input (candidate j) (prediction o) ≤ ε
        · simp [ho, hdecode o j ho]
        · by_cases hd : decode o = j
          · simpa only [ite_eq_right ho, ite_eq_left hd] using trace_mul_nonneg (hE o) (hstate j T)
          · simp [ho, hd]
      _ = _ := by
        simp only [aggregate]
        rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        by_cases ho : decode o = j <;> simp [ho]
  calc
    _ = ∑ j : Fin k, (2 : ℝ) / 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ ∑ j, (trace (aggregate j * state j T)).re := Finset.sum_le_sum fun j _ => hguess j
    _ ≤ _ := quantum_query_guessing_bound initial hinit htrace query hpos htr hmemory
      T aggregate hagg htotal

end
end
end QuantumMachineLearning.Papers.InformationBounds21
