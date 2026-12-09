module

public import QuantumMachineLearning.Papers.InformationBounds21.FiniteTrainingRisk
import Qatlib.Papers.TensorNetwork08.MainResults.HadamardTest
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Packing, covering, and empirical risk minimization

The finite prediction cover in arXiv:2101.02464v2 Appendix C supplies
both the decoder for the packed states and the restricted classical
learner. The choice of learner uses the observed values alone.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.TensorNetwork08.MainResults.HadamardTest (probEvent_mono)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Two predictors within squared risk ε of the same prediction cannot be
distinct members of a 4ε-packing. -/
theorem predictionRisk_triangle_sq (p : FinDist X) (f g h : X → ℝ) :
    predictionRisk p f g ≤ 2 * (predictionRisk p f h + predictionRisk p g h) := by
  unfold predictionRisk
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ ≤ p.prob x * (2 * ((f x - h x) ^ 2 + (g x - h x) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x + g x - 2 * h x)]) (p.nonneg x)
    _ = _ := by ring

/-- A successful learned predictor determines the unique member of its packing,
as used by the communication decoder in Appendix C.1. -/
theorem identifies_packed_prediction (p : FinDist X) {k : ℕ} {ε : ℝ} (candidate : Fin k → X → ℝ)
    (hpack : ∀ i j, i ≠ j → 4 * ε < predictionRisk p (candidate i) (candidate j))
    (prediction : X → ℝ) (target : Fin k)
    (hgood : predictionRisk p (candidate target) prediction ≤ ε) :
    ∃! i, predictionRisk p (candidate i) prediction ≤ ε := by
  refine ⟨target, hgood, fun i hi => ?_⟩
  by_contra hne
  linarith [hpack i target hne, predictionRisk_triangle_sq p (candidate i) (candidate target) prediction]

/-- The source's maximal finite packing is a cover at the same squared radius. -/
theorem maximal_prediction_packing_covers (p : FinDist X) (family : Set (X → ℝ))
    (S : Finset (X → ℝ)) (r : ℝ) (hS : ∀ x ∈ S, x ∈ family)
    (hpack : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → r < predictionRisk p f g)
    (hmax : ∀ T : Finset (X → ℝ), (∀ x ∈ T, x ∈ family) →
      (∀ f ∈ T, ∀ g ∈ T, f ≠ g → r < predictionRisk p f g) → T.card ≤ S.card)
    (target : X → ℝ) (ht : target ∈ family) (hr : 0 ≤ r) :
    ∃ f ∈ S, predictionRisk p f target ≤ r := by
  by_contra! h
  have hn : target ∉ S := by
    intro hm
    have hzero : predictionRisk p target target = 0 := by simp [predictionRisk]
    linarith [h target hm]
  have hsymm (f : X → ℝ) : predictionRisk p target f = predictionRisk p f target := by
    unfold predictionRisk
    exact Finset.sum_congr rfl fun x _ => by ring
  have hc := hmax (insert target S) ?_ ?_
  · rw [Finset.card_insert_of_notMem hn] at hc
    omega
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ht
    · exact hS x hx
  · intro f hf g hg hd
    rcases Finset.mem_insert.mp hf with hft | hf
    · subst f
      rcases Finset.mem_insert.mp hg with hgt | hg
      · exact (hd hgt.symm).elim
      · rw [hsymm]; exact h g hg
    · rcases Finset.mem_insert.mp hg with hgt | hg
      · subst g
        exact h f hf
      · exact hpack f hf g hg hd

/-- The observed squared loss summed over the training record. -/
def trainingSquareSum {m : ℕ} (readout : Y → ℝ) (f : X → ℝ)
    (record : Fin m → X × Y) : ℝ :=
  ∑ i, (f (record i).1 - readout (record i).2) ^ 2

omit [Fintype X] [Fintype Y] in
/-- A finite, nonempty class contains an empirical squared-loss minimizer. -/
theorem exists_training_loss_minimizer {k m : ℕ} (hk : 0 < k) (readout : Y → ℝ)
    (candidate : Fin k → X → ℝ) (record : Fin m → X × Y) :
    ∃ j : Fin k, ∀ i, trainingSquareSum readout (candidate j) record ≤
      trainingSquareSum readout (candidate i) record := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin k => trainingSquareSum readout (candidate i) record)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩

/-- A fixed least-squares rule using only the measured classical record. -/
def finiteLeastSquaresLearner {k m : ℕ} (hk : 0 < k) (readout : Y → ℝ)
    (candidate : Fin k → X → ℝ) (record : Fin m → X × Y) : Fin k :=
  Classical.choose (exists_training_loss_minimizer hk readout candidate record)

omit [Fintype X] [Fintype Y] in
theorem finiteLeastSquaresLearner_min {k m : ℕ} (hk : 0 < k) (readout : Y → ℝ)
    (candidate : Fin k → X → ℝ) (record : Fin m → X × Y) (j : Fin k) :
    trainingSquareSum readout (candidate (finiteLeastSquaresLearner hk readout candidate record))
        record ≤ trainingSquareSum readout (candidate j) record :=
  Classical.choose_spec (exists_training_loss_minimizer hk readout candidate record) j

/-- Classical empirical least squares on a finite cover has an explicit
inverse-linear error sample bound. This is Appendix C.2 for finite
outcome laws with the same conditional expectations as in the source. -/
theorem finiteCover_empiricalRisk [DecidableEq X] [DecidableEq Y] {k m : ℕ} (hk : 0 < k)
    (input : FinDist X) (outcome : X → FinDist Y) (readout : Y → ℝ)
    (candidate : Fin k → X → ℝ) (target : X → ℝ)
    (hread : ∀ y, |readout y| ≤ 1) (hf : ∀ j x, |candidate j x| ≤ 1)
    (htarget : ∀ x, |target x| ≤ 1) (hmean : ∀ x, (outcome x).expect readout = target x)
    (ε : ℝ) (hε : 0 < ε) (hcover : ∃ j, predictionRisk input (candidate j) target ≤ 4 * ε) :
    (trainingPairLaw input outcome).probEvent (fun record : Fin m → X × Y =>
      12 * ε ≤ predictionRisk input (candidate (finiteLeastSquaresLearner hk readout candidate record))
        target) ≤ ((k : ℝ) + 1) * Real.exp (-(m : ℝ) * ε / 128) := by
  obtain ⟨near, hnear⟩ := hcover
  let learn := finiteLeastSquaresLearner (m := m) hk readout candidate
  have hlearn := finiteLeastSquaresLearner_min (m := m) hk readout candidate
  let joint := trainingPairLaw input outcome
  let sums (j : Fin k) (record : Fin m → X × Y) :=
    ∑ i, excessSquareLoss readout (candidate j) target (record i)
  let threshold : ℝ := 6 * m * ε
  have hthreshold (j : Fin k) (record : Fin m → X × Y) :
      sums j record = trainingSquareSum readout (candidate j) record -
        trainingSquareSum readout target record := by
    simp only [sums, excessSquareLoss, trainingSquareSum, Finset.sum_sub_distrib]
  let event : Fin (k + 1) → (Fin m → X × Y) → Prop :=
    Fin.lastCases (fun record => threshold ≤ sums near record)
      (fun j record => 12 * ε ≤ predictionRisk input (candidate j) target ∧
        sums j record ≤ threshold)
  have hinclusion (record : Fin m → X × Y)
      (hbad : 12 * ε ≤ predictionRisk input (candidate (learn record)) target) :
      ∃ i, event i record := by
    by_cases hhigh : threshold ≤ sums near record
    · exact ⟨Fin.last k, by simpa only [event, Fin.lastCases_last] using hhigh⟩
    · refine ⟨(learn record).castSucc, ?_⟩
      simp only [event, Fin.lastCases_castSucc]
      refine ⟨hbad, (le_of_lt ?_)⟩
      apply lt_of_le_of_lt _ (lt_of_not_ge hhigh)
      rw [hthreshold, hthreshold]
      exact sub_le_sub_right (hlearn record near) _
  have ht (j : Fin (k + 1)) :
      joint.probEvent (event j) ≤ Real.exp (-(m : ℝ) * ε / 128) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [event, Fin.lastCases_last]
      exact (finiteTrainingRisk_tails input outcome readout (candidate near) target hread
        (hf near) htarget hmean ε hε).1 hnear
    · simp only [event, Fin.lastCases_castSucc]
      by_cases hfar : 12 * ε ≤ predictionRisk input (candidate i) target
      · simp only [hfar, true_and]
        exact (finiteTrainingRisk_tails input outcome readout (candidate i) target hread
          (hf i) htarget hmean ε hε).2 hfar
      · simp [hfar, FinDist.probEvent, (Real.exp_pos _).le]
  calc
    _ ≤ joint.probEvent (fun record => ∃ j, event j record) := probEvent_mono joint hinclusion
    _ ≤ ∑ j, joint.probEvent (event j) := FinDist.union_bound joint event
    _ ≤ ∑ _ : Fin (k + 1), Real.exp (-(m : ℝ) * ε / 128) :=
      Finset.sum_le_sum fun j _ => ht j
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
