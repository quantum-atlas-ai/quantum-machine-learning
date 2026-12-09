module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.ExponentFairness

/-!

# Genuine training transcripts and missing-head probabilities

This module first computes the exact missing-head probability in the uniform
latent-word model.  The independent-block event is the same event used by the
real training law: the learner must see an informative second disclosed bit.
The fair half-exponent theorem in `ExponentFairness` supplies the subsequent
transport to the actual prime-group generator; no hardness assumption is hidden
in these finite probability calculations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The uniform finite law on a nonempty type. -/
def uniformOn (α : Type) [Fintype α] [Nonempty α] : FinDist α where
  prob _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne')

/-- An event under the uniform law has probability equal to its cardinality ratio. -/
theorem uniformOn_eventMass (α : Type) [Fintype α] [Nonempty α]
    (E : α → Prop) [DecidablePred E] :
    eventMass (uniformOn α) E =
      ((Finset.univ.filter E).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold eventMass uniformOn
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- One fair context and one uniform four-bit latent word. -/
def wordRecordLaw : FinDist (Bool × Bits4) := uniformOn _

/-- Construct the training row determined by a context and latent word. -/
def wordRow (regime : Regime) (head : Bool) (draw : Bool × Bits4) :
    LabeledRow Unit :=
  makeRow regime head draw.1 () draw.2

/-- Convert independent context--word draws to the learner's actual row list. -/
def wordRows {rows : ℕ} (regime : Regime) (head : Bool)
    (sample : Fin rows → Bool × Bits4) : List (LabeledRow Unit) :=
  List.ofFn (wordRow regime head ∘ sample)

/-- The independent law of a fixed number of latent training records. -/
def wordTrainingLaw (rows : ℕ) : FinDist (Fin rows → Bool × Bits4) :=
  independentBlock wordRecordLaw rows

/-- The number of latent records that do not identify the head is `misses`. -/
theorem missingWord_count (regime : Regime) (head : Bool) :
    (Finset.univ.filter (fun draw : Bool × Bits4 =>
      informative regime (wordRow regime head draw) = false)).card = misses regime := by
  cases regime <;> cases head <;> decide

/-- One latent training record misses the head with probability `misses / 32`. -/
theorem wordRecord_missing_probability (regime : Regime) (head : Bool) :
    eventMass wordRecordLaw (fun draw => informative regime (wordRow regime head draw) = false) =
      (misses regime : ℝ) / 32 := by
  rw [wordRecordLaw, uniformOn_eventMass, missingWord_count]
  have hcard : Fintype.card (Bool × Bits4) = 32 := by decide
  rw [hcard]
  norm_num

/-- `learnHead` returns `none` exactly when every row is noninformative. -/
theorem learnHead_eq_none_iff {Raw : Type} (regime : Regime)
    (rows : List (LabeledRow Raw)) :
    learnHead regime rows = none ↔
      ∀ row ∈ rows, informative regime row = false := by
  induction rows with
  | nil => simp [learnHead]
  | cons row rows ih =>
      by_cases h : informative regime row = true
      · simp [learnHead, h]
      · have hf : informative regime row = false :=
          (Bool.eq_false_or_eq_true _).resolve_left h
        simp [learnHead, hf, ih]

/-- The genuine fixed-length latent training law misses the head with probability
`(misses / 32)^rows`. -/
theorem wordTraining_missing_probability (regime : Regime) (head : Bool) (rows : ℕ) :
    eventMass (wordTrainingLaw rows)
      (fun sample => learnHead regime (wordRows regime head sample) = none) =
        ((misses regime : ℝ) / 32) ^ rows := by
  have hevent :
      (fun sample : Fin rows → Bool × Bits4 =>
        learnHead regime (wordRows regime head sample) = none) =
      (fun sample => ∀ i, informative regime (wordRow regime head (sample i)) = false) := by
    funext sample
    apply propext
    rw [learnHead_eq_none_iff]
    constructor
    · intro h i
      exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro h row hrow
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      exact h i
  unfold wordTrainingLaw independentBlock
  simp only [hevent]
  calc
    (eventMass (independent fun _ : Fin rows => wordRecordLaw)
        (fun sample => ∀ i, informative regime (wordRow regime head (sample i)) = false)) =
        ∏ i : Fin rows, eventMass wordRecordLaw
          (fun draw => informative regime (wordRow regime head draw) = false) := by
      convert (independent_eventMass_all (fun _ : Fin rows => wordRecordLaw)
        (fun _ draw => informative regime (wordRow regime head draw) = false)) using 1
      exact eventMass_decidablePred_irrelevant _ _ _ _
    _ = ((misses regime : ℝ) / 32) ^ rows := by
      simp only [wordRecord_missing_probability, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]

/-- With `8*n` aligned training rows, missing the head has probability `2^(-8*n)`. -/
theorem aligned_wordTraining_missing_probability (head : Bool) (n : ℕ) :
    eventMass (wordTrainingLaw (8 * n))
      (fun sample => learnHead .aligned (wordRows .aligned head sample) = none) =
        (1 / (2 : ℝ)) ^ (8 * n) := by
  rw [wordTraining_missing_probability]
  norm_num [misses]

/-- With `8*n` half-aligned rows, missing the head has probability `(3/4)^(8*n)`. -/
theorem halfAligned_wordTraining_missing_probability (head : Bool) (n : ℕ) :
    eventMass (wordTrainingLaw (8 * n))
      (fun sample => learnHead .halfAligned (wordRows .halfAligned head sample) = none) =
        (3 / (4 : ℝ)) ^ (8 * n) := by
  rw [wordTraining_missing_probability]
  norm_num [misses]

end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
