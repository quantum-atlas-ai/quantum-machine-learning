module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessInputLaw
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessConfidence
public import QuantumMachineLearning.Papers.ImprovedQuantumData20.ThresholdSearchOutputLaw
import Mathlib.Tactic.Linarith

/-!
# Repeating the physical process learner to increase confidence

Known candidate circuits can be compared using their prediction
distances under the given input law. The learner repeats at fixed
confidence and then chooses a candidate from these comparisons.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open QuantumMachineLearning.Papers.ImprovedQuantumData20 (ThresholdSearchTree)
open QuantumMachineLearning.Papers.ImprovedQuantumData20.ThresholdSearchTree

noncomputable section
@[expose] public section

variable {Wire S A : Type} [Fintype Wire] [DecidableEq Wire] [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [MeasurableSpace (MState S)] [BorelSpace (MState S)]

/-- Expected full trace-norm distance between the outputs of two circuit words. -/
def processPopulationDistance (μ : Measure (MState S)) (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G H : List (TwoQubitProcessGate Wire)) : ℝ :=
  ∫ ρ, ((processWordOutput e zero G ρ).m - (processWordOutput e zero H ρ).m).traceNorm ∂μ

private theorem process_population_integrable (μ : Measure (MState S)) [IsProbabilityMeasure μ]
    (e : (Wire → Bool) ≃ S × A) (zero : A) (G H : List (TwoQubitProcessGate Wire)) :
    Integrable (fun ρ => ((processWordOutput e zero G ρ).m -
      (processWordOutput e zero H ρ).m).traceNorm) μ := by
  have hEq (ρ : MState S) : ((processWordOutput e zero G ρ).m -
      (processWordOutput e zero H ρ).m).traceNorm =
      2 * TrDistance (processWordOutput e zero G ρ) (processWordOutput e zero H ρ) := by
    unfold TrDistance
    ring
  have hcont := (processWordLoss_continuous e zero G H).const_mul (2 : ℝ)
  simp_rw [hEq]
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable 2 (ae_of_all _ fun ρ => ?_)
  have h := process_traceDistance_unit (processWordOutput e zero G ρ) (processWordOutput e zero H ρ)
  rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) h.1)]
  exact (mul_le_mul_of_nonneg_left h.2 (by norm_num)).trans_eq (mul_one _)

omit [BorelSpace (MState S)] in
/-- The prediction distance is symmetric. -/
theorem processPopulationDistance_symm (μ : Measure (MState S))
    (e : (Wire → Bool) ≃ S × A) (zero : A) (G H : List (TwoQubitProcessGate Wire)) :
    processPopulationDistance μ e zero G H = processPopulationDistance μ e zero H G := by
  apply integral_congr_ae
  exact ae_of_all _ fun ρ => by
    change ((processWordOutput e zero G ρ).m - (processWordOutput e zero H ρ).m).traceNorm =
      ((processWordOutput e zero H ρ).m - (processWordOutput e zero G ρ).m).traceNorm
    rw [← Matrix.traceNorm_neg, neg_sub]

/-- The metric triangle inequality remains valid after taking the input-law expectation. -/
theorem processPopulationDistance_triangle (μ : Measure (MState S)) [IsProbabilityMeasure μ]
    (e : (Wire → Bool) ≃ S × A) (zero : A) (G H J : List (TwoQubitProcessGate Wire)) :
    processPopulationDistance μ e zero G J ≤
      processPopulationDistance μ e zero G H + processPopulationDistance μ e zero H J := by
  unfold processPopulationDistance
  have hGH := process_population_integrable μ e zero G H
  have hHJ := process_population_integrable μ e zero H J
  rw [← integral_add hGH hHJ]
  apply integral_mono (process_population_integrable μ e zero G J) (hGH.add hHJ)
  intro ρ
  have h := Matrix.traceNorm_add_le ((processWordOutput e zero G ρ).m - (processWordOutput e zero H ρ).m)
    ((processWordOutput e zero H ρ).m - (processWordOutput e zero J ρ).m)
  rwa [sub_add_sub_cancel] at h

/-- The law of an independent public input record. -/
def processRecordLaw {s m : ℕ} (law : FinDist (Fin s)) : FinDist (Fin m → Fin s) :=
  ⟨law.probOf, fun record => Finset.prod_nonneg fun i _ => law.nonneg (record i), law.sum_probOf m⟩

set_option maxHeartbeats 800000 in
/-- Repeated physical learners over a Borel input law attain the stated
prediction error with a logarithmic factor in confidence. Each repetition
uses fresh samples and registers. The final selection takes only the
candidate outputs and their known pair distances. -/
theorem learn_twoQubitProcessWord_log_confidence
    (e : (Wire → Bool) ≃ S × A) (zero : A) (hw : 0 < Fintype.card Wire)
    {p : ℕ} (fallbackWord : Fin p → TwoQubitProcessGate Wire)
    (μ : Measure (MState S)) [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let δ₀ : ℝ := min (1 / 4) 1
    let t := processInputSide (Fintype.card Wire) p (ε / 3 / 4) δ₀
    let m := t ^ 2
    let L := processNetLogBudget (Fintype.card Wire) p t
    let D := ⌈2 * L⌉₊
    let n := processCompatibilityCopies L
    let q := processSubsetCopies D L (δ₀ / 2)
    let R := processSelectionRepetitions δ
    open scoped Classical in
    ∃ (s : ℕ) (rep : Fin s → MState S) (round : MState S → Fin s)
      (k : ℕ) (net : Fin k → Fin p → TwoQubitProcessGate Wire)
      (T : (Fin m → Fin s) → ThresholdSearchTree (Fin n → Fin m → S) (Fin k) q
        (Nat.clog 2 (Fintype.card (Fin k)))) (select : (Fin R → Fin k) → Fin k),
      Measurable round ∧
      (∀ records : Fin R → Fin m → Fin s,
        ∀ paths : Fin R → Fin (Nat.clog 2 (Fintype.card (Fin k))) → Bool,
          (∑ i, (T (records i)).copiesUsed (paths i) * (n * m)) ≤ R * (D * q * n * m)) ∧
      ∀ G : Fin p → TwoQubitProcessGate Wire,
        let law := processRecordLaw (m := m) (process_finite_input_law (μ.map round))
        let actual := processWordOutput e zero (List.ofFn G)
        let out := averageOutputLaw law T
          (fun record => (MState.piProd (fun i => actual (rep (record i)))).npow n)
        out.probEvent (fun outputs : Fin R → Fin k =>
          ε < processPopulationDistance μ e zero (List.ofFn G) (List.ofFn (net (select outputs)))) ≤ δ := by
  classical
  dsimp only
  have hε₃ : 0 < ε / 3 := by positivity
  have hδ₀ : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨s, rep, round, k, net, T, hround, hBudget, hErr⟩ :=
    learn_twoQubitProcessWord_borel e zero hw fallbackWord μ hε₃ hδ₀
  let R := processSelectionRepetitions δ
  have hR : 0 < R := Nat.succ_pos _
  let candidate := fun j : Fin k => List.ofFn (net j)
  let distance := fun i j : Fin k => processPopulationDistance μ e zero (candidate i) (candidate j)
  let select := processMajorityCandidate distance (2 * (ε / 3)) hR
  refine ⟨s, rep, round, k, net, T, select, hround, ?_, fun G => ?_⟩
  · intro records paths
    calc
      _ ≤ ∑ _ : Fin R, _ := Finset.sum_le_sum fun i _ => hBudget (records i) (paths i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, R]
  · let target := List.ofFn G
    let loss := fun j => processPopulationDistance μ e zero target (candidate j)
    let actual := processWordOutput e zero target
    let t := processInputSide (Fintype.card Wire) p (ε / 3 / 4) (min (1 / 4) 1)
    let m := t ^ 2
    let n := processCompatibilityCopies (processNetLogBudget (Fintype.card Wire) p t)
    let ρ (record : Fin m → Fin s) : MState (Fin n → Fin m → S) :=
      (MState.piProd (fun i => actual (rep (record i)))).npow n
    let law := processRecordLaw (m := m) (process_finite_input_law (μ.map round))
    let out := averageOutputLaw law T ρ
    let weight := fun record => (T record).eventWeight (ρ record) (fun j => ε / 3 ≤ loss j)
    have hweight : (∑ record, law.prob record * weight record) ≤ 1 / 4 := by
      change (∑ record, (process_finite_input_law (μ.map round)).probOf record * weight record) ≤ _
      rw [← process_round_record_integral μ round hround weight]
      exact hErr G
    have hbad : (∑ j ∈ Finset.univ.filter (fun j => ε / 3 < loss j), out.prob j) ≤ 1 / 4 := by
      calc
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => ε / 3 ≤ loss j), out.prob j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.le⟩
          · intro j _ _
            exact out.nonneg j
        _ = ∑ record, law.prob record * weight record :=
          averageOutputLaw_event law T ρ (fun j => ε / 3 ≤ loss j)
        _ ≤ 1 / 4 := hweight
    have hpair (i j : Fin k) : distance i j ≤ loss i + loss j := by
      change processPopulationDistance μ e zero (candidate i) (candidate j) ≤
        processPopulationDistance μ e zero target (candidate i) +
          processPopulationDistance μ e zero target (candidate j)
      rw [processPopulationDistance_symm μ e zero target (candidate i)]
      exact processPopulationDistance_triangle μ e zero (candidate i) target (candidate j)
    have hloss (i j : Fin k) : loss i ≤ distance i j + loss j := by
      have h := processPopulationDistance_triangle μ e zero target (candidate j) (candidate i)
      rw [processPopulationDistance_symm μ e zero (candidate j) (candidate i), add_comm] at h
      exact h
    have htail := (processMajorityCandidate_tail distance loss hpair hloss out (ε / 3) hR hbad).trans
      (processSelectionRepetitions_tail hδ)
    change out.probEvent (fun outputs => ε < loss (select outputs)) ≤ δ
    simpa only [show (3 : ℝ) * (ε / 3) = ε by ring] using htail

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
