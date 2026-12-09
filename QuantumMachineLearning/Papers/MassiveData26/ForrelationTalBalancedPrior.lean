module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTalQueryLower
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTreeAmplification
public import QuantumMachineLearning.Papers.MassiveData26.QueryHardPrior
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationNumberedQueries
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# From constant error to a balanced hard Walsh prior

Independent odd majority reduces the error of the actual randomized
tree to the Forrelation promise gap. The resulting depth bound feeds the
finite Yao construction at its exact error threshold.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath
open scoped Classical

noncomputable section
@[expose] public section

/-- The depth lower bound at error 5/12, with k+1 Walsh blocks. -/
def forrelationTalConstantErrorDepth (n k : ℕ) : ℝ :=
  ((1 / 128 : ℝ) / forrelationTalDepthRatio (2 ^ n) k 1) ^ 2 /
    (2 * (180 * (k + 1 : ℕ)) + 1 : ℕ)

private theorem forrelation_amplification_to_gap (K : ℕ) :
    (5 / 6 : ℝ) * (35 / 36) ^ (180 * K) ≤ ((32 : ℝ) ^ K)⁻¹ := by
  have h36 : (35 / 36 : ℝ) ^ (36 : ℕ) ≤ 1 / 2 := by norm_num
  calc
    _ ≤ (35 / 36 : ℝ) ^ (180 * K) := mul_le_of_le_one_left (by positivity) (by norm_num)
    _ = ((35 / 36 : ℝ) ^ (36 : ℕ)) ^ (5 * K) := by
      rw [← pow_mul, show 180 * K = 36 * (5 * K) by omega]
    _ ≤ (1 / 2 : ℝ) ^ (5 * K) := pow_le_pow_left₀ (by positivity) h36 _
    _ = _ := by
      rw [pow_mul, ← inv_pow]
      norm_num

/-- A constant-error solver of the actual numbered Walsh promise must
exceed the lower bound obtained after accounting for all repeat queries. -/
theorem forrelation_walsh_tree_tal_constant_error_depth_gt {n k r d : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (hsize : 4 / ((((32 : ℝ) ^ (k + 1))⁻¹) ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤ ((32 : ℝ) ^ (k + 1))⁻¹)
    (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r d)
    (hsolve : ∀ x ∈ forrelationOraclePromise n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹,
      1 - (5 / 12 : ℝ) ≤ A.correctProb (forrelationOracleLabel n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹) x) :
    forrelationTalConstantErrorDepth n k < (d : ℝ) := by
  let t := 180 * (k + 1)
  let δ := ((32 : ℝ) ^ (k + 1))⁻¹
  let P := forrelationOracleLabel n (k + 1) δ
  let B := forrelationRepeatedQueryTree A t
  have hamp (x : Fin ((k + 1) * 2 ^ n) → Bool) (hx : x ∈ forrelationOraclePromise n (k + 1) δ) :
      1 - δ ≤ B.correctProb P x := by
    have he : 1 - A.correctProb P x ≤ 5 / 12 := by linarith only [hsolve x hx]
    have h := (forrelation_repeated_query_error_le A t P x he).trans (forrelation_amplification_to_gap (k + 1))
    linarith only [h]
  have hd := forrelation_walsh_tree_tal_depth_gt hn hk δ (by unfold δ; positivity) le_rfl hsize B hamp
  have ht : 0 < (((2 * t + 1 : ℕ) : ℝ)) := by positivity
  unfold forrelationTalConstantErrorDepth
  apply (div_lt_iff₀ ht).mpr
  simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using hd

private theorem forrelation_tal_source_gap (k : ℕ) : ((2 : ℝ) ^ (5 * k))⁻¹ = ((32 : ℝ) ^ k)⁻¹ := by
  rw [pow_mul]
  norm_num

/-- The integer cutoff used to generate class-supported hard priors. -/
def forrelationTalQueryCutoff (n k : ℕ) : ℕ := ⌊forrelationTalConstantErrorDepth n k⌋₊ + 1

/-- The actual NOPE query contract follows from the amplified Walsh
lower bound, including the source's error threshold of 5/12. -/
theorem forrelation_nope_tal_query_lower_bound (n k T b : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hT : 0 < T) (hb : 0 < b)
    (hsize : 4 / ((((32 : ℝ) ^ (k + 1))⁻¹) ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤ ((32 : ℝ) ^ (k + 1))⁻¹) :
    (forrelationNOPE n (k + 1) T b (Nat.succ_pos k) hT hb (((2 : ℝ) ^ (5 * (k + 1)))⁻¹)).RandomizedQueryLowerBound
      (forrelationTalQueryCutoff n k) (5 / 12) := by
  rw [forrelation_tal_source_gap]
  intro d r A hA
  have h := forrelation_walsh_tree_tal_constant_error_depth_gt hn hk hsize A
    (fun x hx => hA ⟨x, hx⟩)
  unfold forrelationTalQueryCutoff
  apply Nat.succ_le_of_lt
  exact (Nat.floor_lt (by unfold forrelationTalConstantErrorDepth; positivity)).mpr h

/-- The finite lower bound now produces actual promise-class priors.
Their balanced mixture defeats every smaller-budget randomized tree. -/
theorem forrelation_tal_balanced_query_prior (n k T b : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hT : 0 < T) (hb : 0 < b) {q : ℕ}
    (hq : q < forrelationTalQueryCutoff n k)
    (hsize : 4 / ((((32 : ℝ) ^ (k + 1))⁻¹) ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤ ((32 : ℝ) ^ (k + 1))⁻¹) :
    let task := forrelationNOPE n (k + 1) T b (Nat.succ_pos k) hT hb ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    ∃ p : Bool → FinDist task.Oracle,
      (∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ) ∧
      ∀ {r : ℕ} (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r q),
        ((p false).expect (fun o => A.correctProb task.property o.val) +
          (p true).expect (fun o => A.correctProb task.property o.val)) / 2 < 2 / 3 :=
  forrelation_classical_balanced_query_prior n (k + 1) T b (Nat.succ_pos k) hT hb hq
    (forrelation_nope_tal_query_lower_bound n k T b hn hk hT hb hsize)

/-- The explicit coherent circuit solves both supported classes while
trees below the finite classical cutoff fail on their balanced mixture.
The known-matrix gate count is the count in the numbered circuit. -/
theorem forrelation_tal_distributional_query_separation (n k T b : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hT : 0 < T) (hb : 0 < b) {q : ℕ}
    (hq : q < forrelationTalQueryCutoff n k)
    (hsize : 4 / ((((32 : ℝ) ^ (k + 1))⁻¹) ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤ ((32 : ℝ) ^ (k + 1))⁻¹)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let task := forrelationNOPE n (k + 1) T b (Nat.succ_pos k) hT hb δ
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    let R := eventInputColumn ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))
    ∃ p : Bool → FinDist task.Oracle,
      (∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ) ∧
      (∀ {r : ℕ} (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r q),
        ((p false).expect (fun o => A.correctProb task.property o.val) +
          (p true).expect (fun o => A.correctProb task.property o.val)) / 2 < 2 / 3) ∧
      Fintype.card (Bool × ForrelationNumberedWorkspace n k) = 4 * (k + 1) * 2 ^ n ∧
      ∃ word : List (AdjointStep (Bool × ForrelationNumberedWorkspace n k)),
        WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
        adjointGateCount word = (2 * m + 1) + (2 * m) * (3 * (k + 1) + 2) ∧
        ∀ γ (o : task.Oracle), (p γ).prob o ≠ 0 →
          let a := postselectionProbability
            (evaluate (parallelOracle (forrelationNumberedOracle n k o.val)) word)
            (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
          1 - η ≤ if γ then a else 1 - a := by
  dsimp only
  obtain ⟨p, hclass, hclassical⟩ := forrelation_tal_balanced_query_prior n k T b hn hk hT hb hq hsize
  obtain ⟨hcard, word, hwell, hquery, hgate, hquantum⟩ := forrelation_numbered_source_gap n k hη hη'
  refine ⟨p, hclass, @hclassical, hcard, word, hwell, hquery, hgate, ?_⟩
  intro γ o ho
  have hlabel := hclass γ o ho
  have h := hquantum o.val o.property
  dsimp only at h ⊢
  cases γ with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    linarith only [h.1 hlabel]
  | true =>
    simpa only [ite_true] using h.2 hlabel

end
end
end QuantumMachineLearning.Papers.MassiveData26
