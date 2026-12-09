module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryQueries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coherent promise readout on the padded numbered oracle

The single-shot binary circuit is substituted into the QSVT schedule
before counting queries. The source promise error is verified on this
same word with the original block labels embedded in a binary register.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound (substituteAdjointCircuit substitute_adjoint_evaluate_cost)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (phaseLiftWord phaseLiftWord_counts phaseLiftWord_wellFormed
  phaseLiftWord_evaluate)
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- Start in block zero with a false interference bit and a zero address. -/
def forrelationBinaryInput (n k : ℕ) : ForrelationBinaryWorkspace n k :=
  (forrelationBlockEncoding k 0, (false, forrelationUniformAddress n))

/-- Accept a false interference bit regardless of the block and address. -/
def forrelationBinaryEvent (n k : ℕ) : Finset (ForrelationBinaryWorkspace n k) :=
  Finset.univ ×ˢ (Finset.univ.filter fun x : Bool × Fin (2 ^ n) => x.1 = false)

/-- Contract for a single-shot binary query word with an explicit local gate budget. -/
def ForrelationBinaryQueryBody (n k cost : ℕ) : Prop :=
  ∃ word : List (AdjointStep (ForrelationBinaryWorkspace n k)),
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = k + 1 ∧
    adjointGateCount word ≤ cost ∧
    ∀ o : Fin ((k + 1) * 2 ^ n) → Bool,
      MeasureProb (ApplyGate (evaluate (forrelationBinaryOracle n k o) word)
        (TensorState (Ket (forrelationBlockEncoding k 0)) (Ket (false, forrelationUniformAddress n))))
        (forrelationBinaryEvent n k) = (1 + forrelationOracleScore n (k + 1) o) / 2

/-- Lift a verified single-shot word to the signed oracle slot, preserving its gate budget. -/
theorem forrelation_binary_qsvt_subroutine_of_body (n k cost : ℕ)
    (hword : ForrelationBinaryQueryBody n k cost) :
    ∃ body : List (AdjointStep (Bool × ForrelationBinaryWorkspace n k)),
      WellFormedAdjointCircuit body ∧ adjointQueryCount body = k + 1 ∧
      adjointGateCount body ≤ cost ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, ∃ U : Matrix (ForrelationBinaryWorkspace n k) _ ℂ,
        U ∈ Matrix.unitaryGroup _ ℂ ∧
        evaluate (parallelOracle (forrelationBinaryOracle n k o)) body = parallelOracle Uᴴ ∧
        MeasureProb (ApplyGate U (Ket (forrelationBinaryInput n k))) (forrelationBinaryEvent n k) =
          (1 + forrelationOracleScore n (k + 1) o) / 2 := by
  obtain ⟨bodyWord, hbody, hqueries, hgates, haccept⟩ := hword
  let body := phaseLiftWord (parallelOracle (J := Bool)) (adjointCircuit bodyWord)
  have hc := phaseLiftWord_counts (parallelOracle (J := Bool)) (adjointCircuit bodyWord)
  refine ⟨body, phaseLiftWord_wellFormed (parallelOracle (J := Bool)) (fun _ h => parallelOracle_unitary h)
    hbody.adjointCircuit, hc.1.trans ((adjointQueryCount_adjointCircuit _).trans hqueries),
    (hc.2.trans (adjointGateCount_adjointCircuit _)).le.trans hgates, ?_⟩
  intro o
  let oracle := forrelationBinaryOracle n k o
  let U := evaluate oracle bodyWord
  refine ⟨U, hbody.evaluate_unitary (forrelationBinaryOracle_unitary n k o), ?_, ?_⟩
  · unfold body U
    rw [phaseLiftWord_evaluate (parallelOracle (J := Bool)) parallel_select_one
      (fun _ _ => (parallel_select_mul _ _).symm) (fun A => (parallelOracle_adjoint A).symm),
      evaluate_adjointCircuit]
  · rw [forrelationBinaryInput, ← tensorState_ket_ket]
    exact haccept o

/-- The signed oracle slot in the amplifier is implemented by the actual
binary numbered query word and is uniform over the entire promise. -/
theorem forrelation_binary_qsvt_subroutine (n k : ℕ) :
    ∃ body : List (AdjointStep (Bool × ForrelationBinaryWorkspace n k)),
      WellFormedAdjointCircuit body ∧ adjointQueryCount body = k + 1 ∧
      adjointGateCount body ≤ 2 + (k + 1) * (2 * forrelationBlockSwapGateBound (Nat.size k) + n) + n ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, ∃ U : Matrix (ForrelationBinaryWorkspace n k) _ ℂ,
        U ∈ Matrix.unitaryGroup _ ℂ ∧
        evaluate (parallelOracle (forrelationBinaryOracle n k o)) body = parallelOracle Uᴴ ∧
        MeasureProb (ApplyGate U (Ket (forrelationBinaryInput n k))) (forrelationBinaryEvent n k) =
          (1 + forrelationOracleScore n (k + 1) o) / 2 :=
  forrelation_binary_qsvt_subroutine_of_body n k _ (forrelation_binary_numbered_query_word n k)

/-- The number of matrix phase instructions is tracked separately from the
gates inside the numbered interferometer in the coherent schedule. -/
theorem forrelation_binary_coherent_readout (n k : ℕ) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    let R := eventInputColumn (forrelationBinaryInput n k)
    ∃ word : List (AdjointStep (Bool × ForrelationBinaryWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ (2 * m + 1) +
        (2 * m) * (2 + (k + 1) * (2 * forrelationBlockSwapGateBound (Nat.size k) + n) + n) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationBinaryOracle n k o)) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨body, hbody, hqueries, hgates, heval⟩ := forrelation_binary_qsvt_subroutine n k
  obtain ⟨base, phases, hb, hph, hlength, hread⟩ := forrelation_gap_event_phases (forrelationBinaryEvent n k)
    (forrelationBinaryInput n k) hm hδ hη hbudget
  let L := eventAcceptedColumns (forrelationBinaryEvent n k)
  let R := eventInputColumn (forrelationBinaryInput n k)
  let outer := compileRealPartQSVT (rangeProjector L) (rangeProjector R) base phases
  have hw : WellFormedAdjointCircuit outer := compileRealPartQSVT_wellFormed
    (rangeProjector_isOrthogonalProjector (eventAcceptedColumns_isometry _))
    (rangeProjector_isOrthogonalProjector (eventInputColumn_isometry _)) hb phases hph
  have hcounts := counts_compileRealPartQSVT (rangeProjector L) (rangeProjector R) base phases
  have hq : adjointQueryCount outer = 2 * m := hcounts.1.trans hlength
  have hg : adjointGateCount outer = 2 * m + 1 := hcounts.2.trans (congrArg (fun a => a + 1) hlength)
  refine ⟨substituteAdjointCircuit body outer,
    (substitute_adjoint_evaluate_cost 1 body outer).2.2.2 hbody hw, ?_, ?_, ?_⟩
  · rw [(substitute_adjoint_evaluate_cost 1 body outer).2.1, hq, hqueries]
  · rw [(substitute_adjoint_evaluate_cost 1 body outer).2.2.1, hq, hg]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hgates) _
  · intro o ho
    let oracle := forrelationBinaryOracle n k o
    obtain ⟨U, hU, he, hscore⟩ := heval o
    have h := hread U hU
    dsimp only at h ⊢
    rw [hscore] at h
    rw [(substitute_adjoint_evaluate_cost (parallelOracle oracle) body outer).1, he]
    exact ⟨fun hlo => h.1 (by
        have hlow := (forrelationOracleLabel_low_iff n (k + 1) hδ ho).mp hlo
        linarith [(abs_le.mp hlow).2]),
      fun hhi => h.2 (by
        have hhigh : δ ≤ forrelationOracleScore n (k + 1) o := of_decide_eq_true hhi
        linarith)⟩

/-- The padded schedule occupies exactly the block, address, interference and signal bits. -/
theorem forrelation_binary_coherent_workspace (n k : ℕ) :
    Fintype.card (Bool × ForrelationBinaryWorkspace n k) = 2 ^ (Nat.size k + n + 2) := by
  simp only [ForrelationBinaryWorkspace, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    card_reg, pow_add]
  ring

/-- The explicit E.39 schedule meets the positive-gap Bernstein degree requirement. -/
theorem forrelation_source_gap_budget (k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    0 < δ ∧ 0 < m ∧ 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2 := by
  let x : ℝ := (2 : ℝ) ^ (5 * (k + 1))
  let y : ℝ := (2 : ℝ) ^ (10 * (k + 1))
  let m := ⌈32 * Real.log (4 / η) * y⌉₊
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hsq : x ^ 2 = y := by
    dsimp [x, y]
    rw [← pow_mul]
    exact congrArg (fun e : ℕ => (2 : ℝ) ^ e) (by omega)
  have hlog : 0 < Real.log (4 / η) := Real.log_pos (by
    rw [lt_div_iff₀ hη]
    linarith)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * x⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 2), hsq]
    exact Nat.le_ceil _
  exact ⟨inv_pos.mpr hx, hm, hbudget⟩

/-- With the E.39 promise, the exact padded-oracle count at error `η` is
`2 * m * (k + 1)`, with the same gate word and workspace for every oracle. -/
theorem forrelation_binary_source_gap (n k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    let R := eventInputColumn (forrelationBinaryInput n k)
    ∃ word : List (AdjointStep (Bool × ForrelationBinaryWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ (2 * m + 1) +
        (2 * m) * (2 + (k + 1) * (2 * forrelationBlockSwapGateBound (Nat.size k) + n) + n) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationBinaryOracle n k o)) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨hδ, hm, hbudget⟩ := forrelation_source_gap_budget k hη hη₁
  exact forrelation_binary_coherent_readout n k hm hδ hη hbudget

end
end
end QuantumMachineLearning.Papers.MassiveData26
