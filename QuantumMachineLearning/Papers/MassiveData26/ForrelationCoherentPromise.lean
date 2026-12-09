module

public import QuantumMachineLearning.Papers.MassiveData26.EventAmplitudeThreshold
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGapPolynomial
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationInterferometer
import Mathlib.Tactic.Linarith

/-!

# Coherent Forrelation promise readout

One fixed QSVT word separates the two source promise classes by
amplifying the Born event of the single-shot interferometer. The
query count is exact at the level of interferometer calls.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.TrotterFormula.SuzukiFourth (responseP)
open Qatlib.Concepts.WalkSearch.Spectral (rightSingularTransform)
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- The phase sequence whose real-part QSVT compilation separates the raw Forrelation
acceptance gap on a fixed input and accepting coordinate set. -/
theorem forrelation_gap_event_phases {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (i : I) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    ∃ (base : ℂ) (phases : List ℂ),
      IsPhase base ∧ (∀ z ∈ phases, IsPhase z) ∧ phases.length = 2 * m ∧
      ∀ U : Matrix I I ℂ, U ∈ Matrix.unitaryGroup I ℂ →
        let p := MeasureProb (ApplyGate U (Ket i)) S
        let word := compileRealPartQSVT (rangeProjector (eventAcceptedColumns S))
          (rangeProjector (eventInputColumn i)) base phases
        let probability := postselectionProbability (evaluate (parallelOracle Uᴴ) word)
          (averageFrame (eventInputColumn i)) (averageFrame (eventInputColumn i)) (Ket (0 : Fin 1))
        (p ≤ (1 + δ / 2) / 2 → probability ≤ η) ∧
        ((1 + δ) / 2 ≤ p → 1 - η ≤ probability) := by
  obtain ⟨base, phases, hb, hphases, hlen, happ⟩ :=
    forrelation_gap_phases hm hδ hη hbudget
  let L := eventAcceptedColumns S
  let R := eventInputColumn i
  let word := compileRealPartQSVT (rangeProjector L) (rangeProjector R) base phases
  let amp (x : ℝ) := ((responseP base phases).eval (x : ℂ)).re
  have hL : IsIsometry L := eventAcceptedColumns_isometry S
  have hR : IsIsometry R := eventInputColumn_isometry i
  have heven : phases.length % 2 = 0 := by omega
  refine ⟨base, phases, hb, hphases, hlen, ?_⟩
  intro U hU
  let A := compress L U R
  let p := MeasureProb (ApplyGate U (Ket i)) S
  have henc : ProjectedUnitaryEncoding A U L R := ⟨hU, hL, hR, rfl⟩
  have h := realPartQSVT_even_right_projectedEncoding henc hb phases hphases heven
  rw [realPartResponse_even_right_eq_singularTransform henc base phases heven] at h
  have hcompiled : ProjectedUnitaryEncoding
      (rightSingularTransform A (fun x => (amp x : ℂ)))
      (evaluate (parallelOracle Uᴴ) word) (averageFrame R) (averageFrame R) := by
    simpa only [word, evaluate_compileRealPartQSVT, amp] using h
  have hp : p ∈ Set.Icc 0 1 := by
    refine ⟨measureProb_nonneg _ _, ?_⟩
    calc
      p ≤ MeasureProb (ApplyGate U (Ket i)) Finset.univ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => bornProb_nonneg _ _)
      _ = 1 := measureProb_univ (normalized_applyGate hU (normalized_ket i))
  have hroot : |Real.sqrt p| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg p)]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hp.2⟩
  dsimp only
  rw [threshold_column_born_probability A (event_compress_gram U S i) amp hcompiled]
  simpa only [Real.sq_sqrt hp.1] using happ (Real.sqrt p) hroot

/-- A uniform amplifier at the raw Forrelation acceptance gap.
The calls are to the tested circuit and its adjoint on the same register. -/
theorem forrelation_gap_event_word {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (i : I) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    ∃ word : List (AdjointStep (Bool × I)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m ∧
      adjointGateCount word = 2 * m + 1 ∧
      ∀ U : Matrix I I ℂ, U ∈ Matrix.unitaryGroup I ℂ →
        let p := MeasureProb (ApplyGate U (Ket i)) S
        let probability := postselectionProbability (evaluate (parallelOracle Uᴴ) word)
          (averageFrame (eventInputColumn i)) (averageFrame (eventInputColumn i)) (Ket (0 : Fin 1))
        (p ≤ (1 + δ / 2) / 2 → probability ≤ η) ∧
        ((1 + δ) / 2 ≤ p → 1 - η ≤ probability) := by
  obtain ⟨base, phases, hb, hphases, hlen, hread⟩ := forrelation_gap_event_phases S i hm hδ hη hbudget
  let L := eventAcceptedColumns S
  let R := eventInputColumn i
  let word := compileRealPartQSVT (rangeProjector L) (rangeProjector R) base phases
  have hcnt := counts_compileRealPartQSVT (rangeProjector L) (rangeProjector R) base phases
  exact ⟨word, compileRealPartQSVT_wellFormed
    (rangeProjector_isOrthogonalProjector (eventAcceptedColumns_isometry S))
    (rangeProjector_isOrthogonalProjector (eventInputColumn_isometry i)) hb phases hphases,
    hcnt.1.trans hlen, hcnt.2.trans (congrArg (fun a => a + 1) hlen), hread⟩

/-- The physical Forrelation promise readout uses a single gate word for
all oracles, with no intermediate measurements. Counts here are in
calls to the coherent single-shot interferometer. -/
theorem forrelation_coherent_promise_readout (n k : ℕ) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    let R := eventInputColumn (false, forrelationUniformAddress n)
    ∃ word : List (AdjointStep (Bool × (Bool × Fin (2 ^ n)))),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m ∧
      adjointGateCount word = 2 * m + 1 ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationOneShotCircuit n k o)ᴴ) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨word, hword, hq, hg, hread⟩ := forrelation_gap_event_word
    (Finset.univ.filter (fun p : Bool × Fin (2 ^ n) => p.1 = false))
    (false, forrelationUniformAddress n) hm hδ hη hbudget
  refine ⟨word, hword, hq, hg, ?_⟩
  intro o ho
  have h := hread (forrelationOneShotCircuit n k o) (forrelationOneShotCircuit_unitary n k o)
  dsimp only at h
  rw [forrelationOneShotCircuit_acceptance] at h
  exact ⟨fun hlo => h.1 (by
      have h := (forrelationOracleLabel_low_iff n (k + 1) hδ ho).mp hlo
      linarith [(abs_le.mp h).2]),
    fun hhi => h.2 (by
      have h : δ ≤ forrelationOracleScore n (k + 1) o := of_decide_eq_true hhi
      linarith)⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
