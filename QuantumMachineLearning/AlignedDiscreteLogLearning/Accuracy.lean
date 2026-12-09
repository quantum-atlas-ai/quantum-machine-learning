module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.RealTraining
public import Mathlib.Tactic.FieldSimp

/-!

# Population accuracy of the disclosure readout

The finite word counts in `Disclosure` are probabilities under the uniform
context--word law.  The raw-record transport makes the same probabilities
apply to the latent bits of genuine ciphertext records.  An identified real training sample attains the ideal population accuracy.  A
specified `false` fallback on training failure gives an exact overall accuracy
in the joint training--test law; the separate hard-bit reduction remains
necessary for the classical upper bound on unseen algorithms.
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

open PrimeGroup

/-- Success of a public predictor on one latent context--word test record. -/
def latentTestEvent (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) : Bool × Bits4 → Prop :=
  fun draw => label head draw.1 draw.2 = predict draw.1 (disclose regime draw.1 draw.2)

/-- Boolean test agreement is decidable for every public latent predictor. -/
instance latentTestEventDecidable (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) : DecidablePred (latentTestEvent regime head predict) :=
  fun draw => inferInstanceAs (Decidable
    (label head draw.1 draw.2 = predict draw.1 (disclose regime draw.1 draw.2)))

/-- Population accuracy on the uniform latent context--word law. -/
def latentAccuracy (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) : ℝ :=
  eventMass wordRecordLaw (latentTestEvent regime head predict)

/-- The enumeration of all four-bit words has no duplicate. -/
theorem words_nodup : words.Nodup := by decide

/-- The enumerated four-bit words are exactly the finite universe. -/
theorem words_toFinset : words.toFinset = Finset.univ := by decide

/-- The filtered-universe cardinality agrees with the original list count. -/
theorem card_filter_eq_contextWins (regime : Regime) (head context : Bool)
    (predict : Bool → Observation → Bool) :
    (Finset.univ.filter (fun x : Bits4 =>
      latentTestEvent regime head predict (context, x))).card =
        contextWins regime head context (predict context) := by
  rw [← words_toFinset]
  rw [List.Nodup.card_eq_countP words_nodup]
  simp only [contextWins, Bool.beq_eq_decide_eq, latentTestEvent]
  apply List.countP_congr
  intro x _
  rfl

/-- The uniform context--word law is a fair context paired with a uniform word. -/
theorem wordRecordLaw_eq_independentPair :
    wordRecordLaw = FinDist.independentPair fairBit (uniformOn Bits4) := by
  apply FinDist.ext
  rintro ⟨context, word⟩
  have hcard : Fintype.card Bits4 = 16 := by decide
  simp [wordRecordLaw, uniformOn, FinDist.independentPair_prob, fairBit, hcard]
  norm_num

/-- At one fixed context, the success probability is the original count divided by sixteen. -/
theorem context_latentAccuracy (regime : Regime) (head context : Bool)
    (predict : Bool → Observation → Bool) :
    eventMass (uniformOn Bits4)
        (fun x => latentTestEvent regime head predict (context, x)) =
      (contextWins regime head context (predict context) : ℝ) / 16 := by
  rw [uniformOn_eventMass, card_filter_eq_contextWins]
  have hcard : Fintype.card Bits4 = 16 := by decide
  rw [hcard]
  norm_num

/-- Latent population accuracy is exactly the original win count divided by 32. -/
theorem latentAccuracy_eq_wins (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) :
    latentAccuracy regime head predict = (wins regime head predict : ℝ) / 32 := by
  rw [latentAccuracy, wordRecordLaw_eq_independentPair, eventMass]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, FinDist.independentPair_prob]
  rw [Fintype.sum_bool]
  have hfiber (context : Bool) :
      (∑ word : Bits4, if latentTestEvent regime head predict (context, word) then
        fairBit.prob context * (uniformOn Bits4).prob word else 0) =
        (contextWins regime head context (predict context) : ℝ) / 32 := by
    calc
      (∑ word : Bits4, if latentTestEvent regime head predict (context, word) then
          fairBit.prob context * (uniformOn Bits4).prob word else 0) =
          fairBit.prob context * ∑ word : Bits4,
            if latentTestEvent regime head predict (context, word) then
              (uniformOn Bits4).prob word else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro word _
        by_cases h : latentTestEvent regime head predict (context, word) <;> simp [h]
      _ = fairBit.prob context * eventMass (uniformOn Bits4)
          (fun word => latentTestEvent regime head predict (context, word)) := by
        rw [eventMass, Finset.sum_filter]
      _ = (contextWins regime head context (predict context) : ℝ) / 32 := by
        rw [context_latentAccuracy regime head context predict]
        simp [fairBit]
        ring
  rw [hfiber true, hfiber false, wins]
  push_cast
  ring

/-- No latent predictor exceeds the corresponding ideal population ceiling. -/
theorem latentAccuracy_le_budget (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) :
    latentAccuracy regime head predict ≤ (budget regime : ℝ) / 32 := by
  rw [latentAccuracy_eq_wins]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast wins_le_budget regime head predict) (by norm_num)

/-- The disclosure readout attains its regime's ideal population accuracy. -/
theorem latentAccuracy_predictWithHead (regime : Regime) (head : Bool) :
    latentAccuracy regime head (predictWithHead regime head) = (budget regime : ℝ) / 32 := by
  rw [latentAccuracy_eq_wins, predictWithHead_attains]

/-- A latent test evaluated by a predictor with arbitrary independent side information. -/
def latentSideTestEvent {Side : Type} (regime : Regime) (head : Bool)
    (predict : Side → Bool → Observation → Bool) : Side × (Bool × Bits4) → Prop :=
  fun draw => latentTestEvent regime head (predict draw.1) draw.2

/-- Boolean test agreement remains decidable with arbitrary side information. -/
instance latentSideTestEventDecidable {Side : Type} (regime : Regime) (head : Bool)
    (predict : Side → Bool → Observation → Bool) :
    DecidablePred (latentSideTestEvent regime head predict) :=
  fun draw => inferInstanceAs (Decidable (latentTestEvent regime head (predict draw.1) draw.2))

/-- Independent side information cannot increase the ideal Bayes ceiling.  The side variable may
encode public parameters, a real training transcript, private training coins, and ciphertexts in
an ideal test law; those computational independence claims are separate obligations. -/
@[nolint unusedArguments]
theorem sideInformation_latentAccuracy_le {Side : Type} [Fintype Side] [DecidableEq Side]
    (μ : FinDist Side) (regime : Regime) (head : Bool)
    (predict : Side → Bool → Observation → Bool) :
    eventMass (FinDist.independentPair μ wordRecordLaw)
        (latentSideTestEvent regime head predict) ≤ (budget regime : ℝ) / 32 := by
  classical
  simp only [eventMass, Finset.sum_filter, latentSideTestEvent]
  rw [Fintype.sum_prod_type]
  change (∑ side, ∑ draw : Bool × Bits4,
    if latentTestEvent regime head (predict side) draw then
      μ.prob side * wordRecordLaw.prob draw else 0) ≤ (budget regime : ℝ) / 32
  have hfiber (side : Side) :
      (∑ draw : Bool × Bits4,
        if latentTestEvent regime head (predict side) draw then
          μ.prob side * wordRecordLaw.prob draw else 0) =
        μ.prob side * latentAccuracy regime head (predict side) := by
    rw [latentAccuracy, eventMass, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro draw _
    by_cases h : latentTestEvent regime head (predict side) draw <;> simp [h]
  simp only [hfiber]
  calc
    (∑ side, μ.prob side * latentAccuracy regime head (predict side)) ≤
        ∑ side, μ.prob side * ((budget regime : ℝ) / 32) := by
      apply Finset.sum_le_sum
      intro side _
      exact mul_le_mul_of_nonneg_left (latentAccuracy_le_budget regime head (predict side))
        (μ.nonneg side)
    _ = (budget regime : ℝ) / 32 := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

namespace PrimeGroup

/-- Accuracy of a latent predictor on one genuine ciphertext record. -/
def realTestEvent (G : PrimeGroup) (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) :
    Bool × (Fin 4 → Fin G.modulus) → Prop :=
  fun draw => label head draw.1 (G.latentWord draw.2) =
    predict draw.1 (disclose regime draw.1 (G.latentWord draw.2))

/-- Boolean test agreement is decidable for every public predictor on genuine records. -/
instance realTestEventDecidable (G : PrimeGroup) (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) : DecidablePred (G.realTestEvent regime head predict) :=
  fun draw => inferInstanceAs (Decidable
    (label head draw.1 (G.latentWord draw.2) =
      predict draw.1 (disclose regime draw.1 (G.latentWord draw.2))))

/-- The raw-exponent test law gives exactly the same accuracy as the uniform latent law. -/
theorem realTest_accuracy (G : PrimeGroup) (regime : Regime) (head : Bool)
    (predict : Bool → Observation → Bool) :
    eventMass G.rawRecordLaw (G.realTestEvent regime head predict) =
      latentAccuracy regime head predict := by
  rw [latentAccuracy, ← G.rawRecordLaw_latentWord, eventMass_pushforward]
  rfl

/-- Train from the actual private exponents behind a block of real ciphertext records. -/
def learnedRawHead (G : PrimeGroup) (regime : Regime) (head : Bool) {rows : ℕ}
    (samples : Fin rows → Bool × (Fin 4 → Fin G.modulus)) : Option Bool :=
  learnHead regime (trainingRows fun i =>
    G.realRow regime head (G.realRecordFromRaw (samples i)))

/-- The learned real transcript is made from the original head and its latent word. -/
theorem learnedRawHead_rows (G : PrimeGroup) (regime : Regime) (head : Bool) {rows : ℕ}
    (samples : Fin rows → Bool × (Fin 4 → Fin G.modulus)) :
    trainingRows (fun i => G.realRow regime head (G.realRecordFromRaw (samples i))) =
      (List.ofFn samples).map (fun draw =>
        makeRow regime head draw.1 (fun i => G.ciphertext (draw.2 i)) (G.latentWord draw.2)) := by
  simp only [trainingRows, List.map_ofFn, Function.comp_def]
  rfl

/-- Whenever this real training transcript identifies a head, it identifies the original one. -/
theorem learnedRawHead_eq_some (G : PrimeGroup) (regime : Regime) (head : Bool) {rows : ℕ}
    (samples : Fin rows → Bool × (Fin 4 → Fin G.modulus))
    (identified : G.learnedRawHead regime head samples ≠ none) :
    G.learnedRawHead regime head samples = some head := by
  have h := learnHead_genuine regime head
    ((List.ofFn samples).map (fun draw =>
      ((fun i => G.ciphertext (draw.2 i)), draw.1, G.latentWord draw.2)))
  simp only [List.map_map, Function.comp_def] at h
  unfold learnedRawHead at identified ⊢
  rw [learnedRawHead_rows] at identified ⊢
  rw [h] at identified ⊢
  by_cases any :
      (List.map (fun draw => makeRow regime head draw.1
        (fun i => G.ciphertext (draw.2 i)) (G.latentWord draw.2))
        (List.ofFn samples)).any (informative regime) = true
  · rw [ite_eq_left any]
  · rw [ite_eq_right any] at identified
    exact (identified rfl).elim

/-- A real training sample that identifies the head gives the exact attainable accuracy on a
fresh genuine ciphertext test record. -/
theorem identified_realTraining_accuracy (G : PrimeGroup) (regime : Regime) (head : Bool)
    {rows : ℕ} (samples : Fin rows → Bool × (Fin 4 → Fin G.modulus))
    (identified : G.learnedRawHead regime head samples ≠ none) :
    eventMass G.rawRecordLaw (G.realTestEvent regime head
      (predictWithHead regime ((G.learnedRawHead regime head samples).getD false))) =
        (budget regime : ℝ) / 32 := by
  rw [G.learnedRawHead_eq_some regime head samples identified]
  simp only [Option.getD_some]
  rw [G.realTest_accuracy, latentAccuracy_predictWithHead]

/-- A joint draw contains independent real training records and one fresh real test record. -/
def rawTrainingTestLaw (G : PrimeGroup) (rows : ℕ) : FinDist
    ((Fin rows → Bool × (Fin 4 → Fin G.modulus)) ×
      (Bool × (Fin 4 → Fin G.modulus))) :=
  FinDist.independentPair (independentBlock G.rawRecordLaw rows) G.rawRecordLaw

/-- Use the identified head when training succeeds and the fixed output `false` otherwise. -/
def rawLearnedPredictor (G : PrimeGroup) (regime : Regime) (head : Bool) {rows : ℕ}
    (samples : Fin rows → Bool × (Fin 4 → Fin G.modulus)) : Bool → Observation → Bool :=
  match G.learnedRawHead regime head samples with
  | none => fun _ _ => false
  | some learned => predictWithHead regime learned

/-- Probability that the genuine real training transcript identifies its original head. -/
theorem rawTraining_identified_probability (G : PrimeGroup) (regime : Regime) (head : Bool)
    (rows : ℕ) :
    eventMass (independentBlock G.rawRecordLaw rows)
        (fun samples => G.learnedRawHead regime head samples ≠ none) =
      1 - ((misses regime : ℝ) / 32) ^ rows := by
  have hm := G.realTraining_missing_probability regime head rows
  rw [realTrainingLaw, eventMass_pushforward, G.realRecordBlock_eq_pushforward_raw,
    eventMass_pushforward] at hm
  have hm' : eventMass (independentBlock G.rawRecordLaw rows)
      (fun samples => G.learnedRawHead regime head samples = none) =
        ((misses regime : ℝ) / 32) ^ rows := by
    unfold learnedRawHead
    convert hm using 1
  calc
    eventMass (independentBlock G.rawRecordLaw rows)
        (fun samples => G.learnedRawHead regime head samples ≠ none) =
      1 - eventMass (independentBlock G.rawRecordLaw rows)
        (fun samples => G.learnedRawHead regime head samples = none) :=
      eventMass_not _ _
    _ = 1 - ((misses regime : ℝ) / 32) ^ rows := by rw [hm']

/-- The joint probability of identifying the head and answering the fresh real test correctly
factors exactly into training success and the attainable population accuracy. -/
theorem rawTraining_identified_test_probability (G : PrimeGroup) (regime : Regime)
    (head : Bool) (rows : ℕ) :
    eventMass (G.rawTrainingTestLaw rows) (fun pair =>
        G.learnedRawHead regime head pair.1 ≠ none ∧
        G.realTestEvent regime head
          (predictWithHead regime ((G.learnedRawHead regime head pair.1).getD false)) pair.2) =
      (1 - ((misses regime : ℝ) / 32) ^ rows) * ((budget regime : ℝ) / 32) := by
  classical
  unfold rawTrainingTestLaw
  rw [eventMass]
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  change (∑ samples : Fin rows → Bool × (Fin 4 → Fin G.modulus),
    ∑ test : Bool × (Fin 4 → Fin G.modulus),
      if G.learnedRawHead regime head samples ≠ none ∧
        G.realTestEvent regime head
          (predictWithHead regime ((G.learnedRawHead regime head samples).getD false)) test then
        (independentBlock G.rawRecordLaw rows).prob samples * G.rawRecordLaw.prob test else 0) =
    (1 - ((misses regime : ℝ) / 32) ^ rows) * ((budget regime : ℝ) / 32)
  have hfiber (samples : Fin rows → Bool × (Fin 4 → Fin G.modulus)) :
      (∑ test : Bool × (Fin 4 → Fin G.modulus),
        if G.learnedRawHead regime head samples ≠ none ∧
          G.realTestEvent regime head
            (predictWithHead regime ((G.learnedRawHead regime head samples).getD false)) test then
          (independentBlock G.rawRecordLaw rows).prob samples * G.rawRecordLaw.prob test else 0) =
        if G.learnedRawHead regime head samples ≠ none then
          (independentBlock G.rawRecordLaw rows).prob samples * ((budget regime : ℝ) / 32) else 0 := by
    by_cases identified : G.learnedRawHead regime head samples ≠ none
    · rw [G.learnedRawHead_eq_some regime head samples identified]
      simp
      calc
        (∑ test : Bool × (Fin 4 → Fin G.modulus),
          if G.realTestEvent regime head (predictWithHead regime head) test then
            (independentBlock G.rawRecordLaw rows).prob samples * G.rawRecordLaw.prob test else 0) =
          (independentBlock G.rawRecordLaw rows).prob samples *
            eventMass G.rawRecordLaw (G.realTestEvent regime head (predictWithHead regime head)) := by
          rw [eventMass, Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro test _
          by_cases htest : G.realTestEvent regime head (predictWithHead regime head) test <;>
            simp [htest]
        _ = (independentBlock G.rawRecordLaw rows).prob samples * ((budget regime : ℝ) / 32) := by
          rw [G.realTest_accuracy, latentAccuracy_predictWithHead]
    · simp [identified]
  simp only [hfiber]
  calc
    (∑ samples : Fin rows → Bool × (Fin 4 → Fin G.modulus),
      if G.learnedRawHead regime head samples ≠ none then
        (independentBlock G.rawRecordLaw rows).prob samples * ((budget regime : ℝ) / 32) else 0) =
      eventMass (independentBlock G.rawRecordLaw rows)
        (fun samples => G.learnedRawHead regime head samples ≠ none) * ((budget regime : ℝ) / 32) := by
      rw [eventMass, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro samples _
      by_cases identified : G.learnedRawHead regime head samples ≠ none <;> simp [identified]
    _ = (1 - ((misses regime : ℝ) / 32) ^ rows) * ((budget regime : ℝ) / 32) := by
      rw [G.rawTraining_identified_probability]

/-- The event that training failed or a fresh test was answered correctly has the stated lower
bound.  Failure makes the implication true; this is not the accuracy of a specified fallback
predictor. -/
theorem rawTraining_identified_or_correct_lower_bound (G : PrimeGroup) (regime : Regime)
    (head : Bool) (rows : ℕ) :
    (budget regime : ℝ) / 32 - ((misses regime : ℝ) / 32) ^ rows ≤
      eventMass (G.rawTrainingTestLaw rows) (fun pair =>
        G.learnedRawHead regime head pair.1 ≠ none →
          G.realTestEvent regime head
            (predictWithHead regime ((G.learnedRawHead regime head pair.1).getD false)) pair.2) := by
  classical
  have hsubset := eventMass_mono (G.rawTrainingTestLaw rows)
    (fun pair => G.learnedRawHead regime head pair.1 ≠ none ∧
      G.realTestEvent regime head
        (predictWithHead regime ((G.learnedRawHead regime head pair.1).getD false)) pair.2)
    (fun pair => G.learnedRawHead regime head pair.1 ≠ none →
      G.realTestEvent regime head
        (predictWithHead regime ((G.learnedRawHead regime head pair.1).getD false)) pair.2)
    (fun _ h _ => h.2)
  rw [G.rawTraining_identified_test_probability] at hsubset
  have hceiling : (budget regime : ℝ) / 32 ≤ 1 := by
    cases regime <;> norm_num [budget]
  have hmiss : 0 ≤ ((misses regime : ℝ) / 32) ^ rows := by positivity
  have hproduct := mul_nonneg hmiss (sub_nonneg.mpr hceiling)
  linarith

/-- The actual population accuracy of the learned-head predictor with a fixed `false` fallback
is the success-weighted ideal accuracy plus one half of the missing-head probability. -/
theorem rawTraining_population_accuracy (G : PrimeGroup) (regime : Regime)
    (head : Bool) (rows : ℕ) :
    eventMass (G.rawTrainingTestLaw rows) (fun pair =>
        G.realTestEvent regime head (G.rawLearnedPredictor regime head pair.1) pair.2) =
      (1 - ((misses regime : ℝ) / 32) ^ rows) * ((budget regime : ℝ) / 32) +
        ((misses regime : ℝ) / 32) ^ rows * (1 / 2) := by
  classical
  have hidentified :
      eventMass (G.rawTrainingTestLaw rows) (fun pair =>
          G.learnedRawHead regime head pair.1 ≠ none ∧
          G.realTestEvent regime head (G.rawLearnedPredictor regime head pair.1) pair.2) =
        (1 - ((misses regime : ℝ) / 32) ^ rows) * ((budget regime : ℝ) / 32) := by
    have hevent :
        (fun pair : (Fin rows → Bool × (Fin 4 → Fin G.modulus)) ×
            (Bool × (Fin 4 → Fin G.modulus)) =>
          G.learnedRawHead regime head pair.1 ≠ none ∧
          G.realTestEvent regime head (G.rawLearnedPredictor regime head pair.1) pair.2) =
        (fun pair =>
          G.learnedRawHead regime head pair.1 ≠ none ∧
          G.realTestEvent regime head
            (predictWithHead regime ((G.learnedRawHead regime head pair.1).getD false)) pair.2) := by
      funext pair
      by_cases identified : G.learnedRawHead regime head pair.1 ≠ none
      · have hsome := G.learnedRawHead_eq_some regime head pair.1 identified
        simp [rawLearnedPredictor, hsome]
      · simp [identified]
    simp only [hevent]
    exact G.rawTraining_identified_test_probability regime head rows
  have hfalse : eventMass G.rawRecordLaw
      (G.realTestEvent regime head (fun _ _ => false)) = 1 / 2 := by
    have hw : wins regime head (fun _ _ => false) = 16 := by
      cases regime <;> cases head <;> decide
    rw [G.realTest_accuracy, latentAccuracy_eq_wins, hw]
    norm_num
  have hmiss : eventMass (independentBlock G.rawRecordLaw rows)
      (fun samples => G.learnedRawHead regime head samples = none) =
        ((misses regime : ℝ) / 32) ^ rows := by
    have hnot := eventMass_not (independentBlock G.rawRecordLaw rows)
      (fun samples => G.learnedRawHead regime head samples ≠ none)
    simp only [ne_eq, not_not] at hnot
    rw [G.rawTraining_identified_probability] at hnot
    linarith
  have hfailure :
      eventMass (G.rawTrainingTestLaw rows) (fun pair =>
          G.learnedRawHead regime head pair.1 = none ∧
          G.realTestEvent regime head (G.rawLearnedPredictor regime head pair.1) pair.2) =
        ((misses regime : ℝ) / 32) ^ rows * (1 / 2) := by
    have hevent :
        (fun pair : (Fin rows → Bool × (Fin 4 → Fin G.modulus)) ×
            (Bool × (Fin 4 → Fin G.modulus)) =>
          G.learnedRawHead regime head pair.1 = none ∧
          G.realTestEvent regime head (G.rawLearnedPredictor regime head pair.1) pair.2) =
        (fun pair =>
          G.learnedRawHead regime head pair.1 = none ∧
          G.realTestEvent regime head (fun _ _ => false) pair.2) := by
      funext pair
      cases h : G.learnedRawHead regime head pair.1 <;>
        simp [rawLearnedPredictor, h]
    simp only [hevent]
    unfold rawTrainingTestLaw
    rw [independentPair_eventMass_and (independentBlock G.rawRecordLaw rows) G.rawRecordLaw
      (fun samples => G.learnedRawHead regime head samples = none)
      (G.realTestEvent regime head (fun _ _ => false)), hmiss, hfalse]
  rw [← hidentified, ← hfailure]
  simp only [eventMass, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro pair _
  by_cases h : G.learnedRawHead regime head pair.1 = none
  · have hp : G.rawLearnedPredictor regime head pair.1 = (fun _ _ => false) := by
      simp [rawLearnedPredictor, h]
    simp [h, hp]
  · have hsome := G.learnedRawHead_eq_some regime head pair.1 h
    simp [rawLearnedPredictor, hsome]

/-- With `8*n` aligned rows, the specified fallback learner has exact population accuracy
`1 - 2^(-8*n) / 2`. -/
theorem aligned_rawTraining_population_accuracy (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
        G.realTestEvent .aligned head (G.rawLearnedPredictor .aligned head pair.1) pair.2) =
      1 - (1 / (2 : ℝ)) ^ (8 * n) / 2 := by
  rw [G.rawTraining_population_accuracy .aligned head (8 * n)]
  norm_num [misses, budget]
  ring

/-- With `8*n` half-aligned rows, the specified fallback learner has exact population accuracy
`3/4 - (3/4)^(8*n) / 4`. -/
theorem halfAligned_rawTraining_population_accuracy (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
        G.realTestEvent .halfAligned head (G.rawLearnedPredictor .halfAligned head pair.1) pair.2) =
      3 / 4 - (3 / (4 : ℝ)) ^ (8 * n) / 4 := by
  rw [G.rawTraining_population_accuracy .halfAligned head (8 * n)]
  norm_num [misses, budget]
  ring

/-- With misaligned rows, the specified fallback learner has exact population accuracy `1/2`. -/
theorem misaligned_rawTraining_population_accuracy (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
        G.realTestEvent .misaligned head (G.rawLearnedPredictor .misaligned head pair.1) pair.2) =
      1 / 2 := by
  rw [G.rawTraining_population_accuracy .misaligned head (8 * n)]
  norm_num [misses, budget]

/-- The aligned fallback learner's shortfall from perfect population accuracy is negligible. -/
theorem negligible_aligned_rawTraining_accuracy_error (G : PrimeGroup) (head : Bool) :
    Negligible (fun n => 1 - eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
      G.realTestEvent .aligned head (G.rawLearnedPredictor .aligned head pair.1) pair.2)) := by
  have hbound : Negligible (fun n => (1 / (2 : ℝ)) ^ (8 * n) / 2) := by
    apply negligible_of_abs_le negligible_eight_n_error
    intro n
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hq : (0 : ℝ) ≤ (1 / (2 : ℝ)) ^ (8 * n) := by positivity
    linarith
  apply negligible_of_abs_le hbound
  intro n
  rw [G.aligned_rawTraining_population_accuracy head n, sub_sub_cancel]

/-- The half-aligned fallback learner's shortfall from `3/4` population accuracy is negligible. -/
theorem negligible_halfAligned_rawTraining_accuracy_error (G : PrimeGroup) (head : Bool) :
    Negligible (fun n => 3 / 4 - eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
      G.realTestEvent .halfAligned head (G.rawLearnedPredictor .halfAligned head pair.1) pair.2)) := by
  have hbound : Negligible (fun n => (3 / (4 : ℝ)) ^ (8 * n) / 4) := by
    apply negligible_of_abs_le negligible_three_div_four_eight_n_error
    intro n
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hq : (0 : ℝ) ≤ (3 / (4 : ℝ)) ^ (8 * n) := by positivity
    linarith
  apply negligible_of_abs_le hbound
  intro n
  rw [G.halfAligned_rawTraining_population_accuracy head n, sub_sub_cancel]

/-- The misaligned fallback learner's shortfall from one-half population accuracy is zero. -/
theorem negligible_misaligned_rawTraining_accuracy_error (G : PrimeGroup) (head : Bool) :
    Negligible (fun n => 1 / 2 - eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
      G.realTestEvent .misaligned head (G.rawLearnedPredictor .misaligned head pair.1) pair.2)) := by
  have hzero : (fun n => 1 / 2 - eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
      G.realTestEvent .misaligned head (G.rawLearnedPredictor .misaligned head pair.1) pair.2)) =
      (fun _ => 0) := by
    funext n
    rw [G.misaligned_rawTraining_population_accuracy head n]
    ring
  rw [hzero]
  exact negligible_zero

end PrimeGroup
end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
