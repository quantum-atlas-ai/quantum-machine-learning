module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessGeneralization
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessHypothesisSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Learning from a uniformly close finite process net

The input record is publicly sampled before the fresh-copy measurement
schedule is chosen. The theorem averages the resulting output event over
the actual input-record distribution and counts the process calls.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open QuantumMachineLearning.Papers.ImprovedQuantumData20 (ThresholdSearchTree)
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (weightedSum)

noncomputable section
@[expose] public section

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- A finite family containing a uniformly close output prediction admits
a finite-input learner. Its error probability includes both the input
sampling and the Born outcomes. Each compatibility register needs n
evaluations at each of the m sampled inputs. -/
theorem process_learning_from_finite_net {m n q k : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (fallback : Fin k)
    (law : FinDist X) (candidate : Fin k → X → MState I)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hmε : 2 ≤ (m : ℝ) * (ε / 2) ^ 2)
    (hnK : 128 * Real.log (20 * (k : ℝ)) ≤ (n : ℝ)) :
    let d := Nat.clog 2 (Fintype.card (Fin k))
    let η := δ / ((d : ℝ) + 1)
    let u := 1 / (10 * ((d : ℝ) + 1))
    (2 / u ^ 2) * Real.log (8 * (k : ℝ) / η ^ 2) ≤ (q : ℝ) →
    open scoped Classical in
    ∃ T : (Fin m → X) → ThresholdSearchTree (Fin n → Fin m → I) (Fin k) q d,
      (∀ record path, (T record).copiesUsed path * (n * m) = d * q * n * m) ∧
      ∀ actual : X → MState I, ∀ good : Fin k,
        (∀ x, TrDistance (actual x) (candidate good x) ≤ (1 / 512 : ℝ) / (m : ℝ)) →
        (∑ record, law.probOf record *
          (T record).eventWeight ((MState.piProd (fun i => actual (record i))).npow n)
          (fun j => ε ≤ law.expect (fun x => TrDistance (actual x) (candidate j x)))) ≤
          δ + k * (2 * Real.exp (-(m : ℝ) * (ε / 2) ^ 2 / 2)) := by
  classical
  dsimp only
  intro hqBudget
  have hselection (record : Fin m → X) := process_product_hypothesis_search hm hn hq
    (fun j i => candidate j (record i)) fallback (show 0 ≤ ε / 2 by positivity) hδ hδ₁ hmε
    (by simpa only [Fintype.card_fin] using hnK) (by simpa only [Fintype.card_fin] using hqBudget)
  choose T hCopies hSelect using hselection
  refine ⟨T, fun record path => ?_, fun actual good hgood => ?_⟩
  · rw [hCopies]
    ac_rfl
  let distance (j : Fin k) (x : X) := TrDistance (actual x) (candidate j x)
  let PopulationBad (j : Fin k) := ε ≤ law.expect (distance j)
  let RecordBad (record : Fin m → X) :=
    ∃ j, ε / 2 ≤ |empiricalScore (distance j) record - law.expect (distance j)|
  let target (record : Fin m → X) := (MState.piProd (fun i => actual (record i))).npow n
  have hpoint (record : Fin m → X) :
      (T record).eventWeight (target record) PopulationBad ≤
        δ + if RecordBad record then 1 else 0 := by
    by_cases hb : RecordBad record
    · rw [ite_eq_left hb]
      exact (ThresholdSearchTree.eventWeight_mem _ _ _).2.trans (by linarith)
    · rw [ite_eq_right hb, add_zero]
      have hsum : (∑ i, distance good (record i)) ≤ 1 / 512 := by
        calc
          _ ≤ ∑ _ : Fin m, (1 / 512 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum fun i _ => hgood (record i)
          _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
      have hmono (j : Fin k) (hj : PopulationBad j) :
          ε / 2 ≤ (∑ i, distance j (record i)) / (m : ℝ) := by
        have hdev := lt_of_not_ge (fun h => hb ⟨j, h⟩)
        have hmean : ε / 2 ≤ empiricalScore (distance j) record := by
          change ε ≤ law.expect (distance j) at hj
          linarith [(abs_lt.mp hdev).1]
        unfold empiricalScore weightedSum at hmean
        rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_inv] at hmean
        exact hmean
      exact ((T record).eventWeight_mono (target record) PopulationBad _ hmono).trans
        (hSelect record (fun i => actual (record i)) good hsum)
  change (∑ record, law.probOf record * (T record).eventWeight (target record) PopulationBad) ≤ _
  calc
    _ ≤ ∑ record, law.probOf record * (δ + if RecordBad record then 1 else 0) := by
      apply Finset.sum_le_sum
      intro record _
      exact mul_le_mul_of_nonneg_left (hpoint record) (Finset.prod_nonneg fun i _ => law.nonneg (record i))
    _ = δ + law.probEvent RecordBad := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, law.sum_probOf, one_mul,
        FinDist.probEvent, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ ≤ _ :=
      add_le_add le_rfl (process_uniform_input_tail law actual candidate hm (show 0 < ε / 2 by positivity))

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
