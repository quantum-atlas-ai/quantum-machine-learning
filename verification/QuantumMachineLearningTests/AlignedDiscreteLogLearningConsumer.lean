module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.Validation
public import QuantumMachineLearning.AlignedDiscreteLogLearning.QuantumRecovery
public import QuantumMachineLearning.AlignedDiscreteLogLearning.LiuHardBit

/-!

Independent consumers for the probability, group-input, hybrid, and amplified-recovery interfaces.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.AlignedDiscreteLogLearning

open QuantumMachineLearning.AlignedDiscreteLogLearning
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.HspRecovery.JointDlog
open QuantumMachineLearning.AlignedDiscreteLogLearning.PrimeGroup
open Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Concepts.HspRecovery.CfOrder
open Qatlib.Concepts.ClassicalTape.FairCoinTape
open scoped BigOperators

noncomputable section

example {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (μ : FinDist X) (f : X → Y) (E : Y → Prop) [DecidablePred E] :
    eventMass (pushforward μ f) E = eventMass μ (fun x => E (f x)) :=
  eventMass_pushforward μ f E

example {Atom : Type} (real fresh : Fin 4 → Slot Atom) :
    hybridSlots 4 real fresh = fun i => ((real i).1, (fresh i).2) :=
  hybrid_all real fresh

example {Atom : Type} (i : Fin 4) (real fresh : Fin 4 → Slot Atom) :
    insertChallenge i ((real i).1, (fresh i).2) real fresh = hybridSlots (i.val + 1) real fresh :=
  insert_fresh i real fresh

example (G : PrimeGroup) (D : (ZMod G.p)ˣ × Bool → Bool) :
    eventMass G.realChallenge (fun x => D x = true) -
        eventMass G.idealChallenge (fun x => D x = true) =
      eventMass G.realChallenge
        (fun x => distinguisherPredictor D x = G.ciphertextHiddenBit x.1) -
      eventMass G.idealChallenge (fun x => distinguisherPredictor D x = x.2) :=
  G.challenge_distinguisher_gap_eq_prediction_gap D

example (G : PrimeGroup) :
    G.realRecordLaw = relabel G.ciphertextRecordEquiv G.exponentRecordLaw :=
  G.realRecordLaw_eq_relabel

example (G : PrimeGroup) :
    uniformFin G.modulus =
      relabel G.exponentHalfEquiv.symm
        (FinDist.independentPair fairBit (uniformFin (G.modulus / 2))) :=
  G.uniformFin_eq_relabel_exponentHalf

example (G : PrimeGroup) (b : Bool) :
    eventMass (uniformFin G.modulus) (fun r => G.hiddenBit r = b) = 1 / 2 :=
  G.eventMass_hiddenBit b

example (G : PrimeGroup) (r : Fin G.modulus) :
    G.liuHalfBit r = !G.ciphertextHiddenBit (G.g ^ G.liuExponent r * G.g⁻¹) ∧
      G.g ^ G.liuExponent r * G.g⁻¹ = G.ciphertext r :=
  ⟨G.liuHalfBit_eq_not_ciphertextHiddenBit_shift r, G.liuCiphertext_shift r⟩

#print axioms PrimeGroup.liuExponent_bounds
#print axioms PrimeGroup.ciphertext_mul_generator
#print axioms PrimeGroup.liuCiphertext_shift
#print axioms PrimeGroup.liuHalfBit_eq_not_hiddenBit
#print axioms PrimeGroup.liuHalfBit_eq_not_ciphertextHiddenBit_shift

example (head : Bool) (n : ℕ) :
    eventMass (wordTrainingLaw (8 * n))
      (fun sample => learnHead .aligned (wordRows .aligned head sample) = none) =
        (1 / (2 : ℝ)) ^ (8 * n) :=
  aligned_wordTraining_missing_probability head n

example (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.realTrainingLaw .aligned head (8 * n))
        (fun sample => learnHead .aligned (trainingRows sample) = none) =
      (1 / (2 : ℝ)) ^ (8 * n) :=
  G.aligned_realTraining_missing_probability head n

example (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.realTrainingLaw .halfAligned head (8 * n))
        (fun sample => learnHead .halfAligned (trainingRows sample) = none) =
      (3 / (4 : ℝ)) ^ (8 * n) :=
  G.halfAligned_realTraining_missing_probability head n

example (G : PrimeGroup) :
    pushforward G.rawRecordLaw (fun draw => (draw.1, G.latentWord draw.2)) = wordRecordLaw :=
  G.rawRecordLaw_latentWord

example {Atom : Type} [Fintype Atom] [DecidableEq Atom]
    (real ideal : FinDist (Atom × Bool)) (hidden : Atom → Bool)
    (D : Atom × Bool → Bool) (hreal : RealChallenge real hidden) :
    eventMass real (fun x => D x = true) - eventMass ideal (fun x => D x = true) =
      eventMass real (fun x => distinguisherPredictor D x = hidden x.1) -
        eventMass ideal (fun x => distinguisherPredictor D x = x.2) :=
  distinguisher_gap_eq_prediction_gap real ideal hidden D hreal

example {Atom : Type} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist (Atom × Bool)) (fair : FairChallenge μ) (predict : Atom → Bool) :
    eventMass μ (predictionEvent predict) = 1 / 2 :=
  fair_predictionEvent μ fair predict

example (G : PrimeGroup) (D : (ZMod G.p)ˣ × Bool → Bool) :
    eventMass (challengeCoinLaw G.realChallenge) (coinPredictionEvent D) - 1 / 2 =
      eventMass G.realChallenge (fun x => D x = true) -
        eventMass G.idealChallenge (fun x => D x = true) := by
  simpa only [PrimeGroup.realChallenge, PrimeGroup.idealChallenge] using
    (coinPrediction_excess_eq_gap G.ciphertextLaw G.ciphertextHiddenBit D)

example (G : PrimeGroup) (D : (ZMod G.p)ˣ × Bool → Bool) :
    eventMass (challengeCoinLaw G.idealChallenge) (coinPredictionEvent D) = 1 / 2 := by
  simpa only [PrimeGroup.idealChallenge] using ideal_coinPredictionEvent G.ciphertextLaw D

example (D : Unit × Bool → Bool)
    (hfalse : D ((), false) = false) (htrue : D ((), true) = true) :
    eventMass (challengeCoinLaw (realBitLaw (uniformOn Unit) (fun _ => false)))
        (coinPredictionEvent D) - 1 / 2 = -1 / 2 := by
  have hD (x : Unit × Bool) : D x = true ↔ True ∧ x.2 = true := by
    rcases x with ⟨u, b⟩
    have hu : u = () := Subsingleton.elim _ _
    subst u
    cases b <;> simp [hfalse, htrue]
  rw [coinPrediction_excess_eq_gap]
  have hreal : eventMass (realBitLaw (uniformOn Unit) (fun _ => false))
      (fun x => D x = true) = 0 := by
    calc
      eventMass (realBitLaw (uniformOn Unit) (fun _ => false))
          (fun x => D x = true) =
          eventMass (realBitLaw (uniformOn Unit) (fun _ => false))
            (fun x => True ∧ x.2 = true) := eventMass_congr _ _ _ hD
      _ = 0 := by
        rw [eventMass]
        apply Finset.sum_eq_zero
        intro x hx
        have hb := (Finset.mem_filter.mp hx).2.2
        simp [realBitLaw, hb]
  have hideal : eventMass (idealBitLaw (uniformOn Unit))
      (fun x => D x = true) = 1 / 2 := by
    calc
      eventMass (idealBitLaw (uniformOn Unit)) (fun x => D x = true) =
          eventMass (idealBitLaw (uniformOn Unit)) (fun x => True ∧ x.2 = true) :=
        eventMass_congr _ _ _ hD
      _ = 1 / 2 := by
        rw [idealBitLaw, independentPair_eventMass_and (uniformOn Unit) fairBit
          (fun _ : Unit => True) (fun b : Bool => b = true)]
        have hu : eventMass (uniformOn Unit) (fun _ : Unit => True) = 1 := by
          rw [uniformOn_eventMass]
          have h1 : (Finset.univ.filter (fun _ => True) : Finset Unit).card = 1 := by
            decide
          have h2 : Fintype.card Unit = 1 := by decide
          rw [h1, h2]
          norm_num
        have hf : eventMass fairBit (fun b : Bool => b = true) = 1 / 2 := by
          have heq : (Finset.univ.filter (fun b => b = true) : Finset Bool) = {true} := by
            ext b; simp
          rw [eventMass, heq, Finset.sum_singleton]
          rfl
        rw [hu, hf]
        norm_num
  rw [hreal, hideal]
  norm_num

example {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (μ ν : FinDist X) (f : X → Y) :
    pushforward (μ.independentPair ν) (fun xy : X × X => (f xy.1, f xy.2)) =
      (pushforward μ f).independentPair (pushforward ν f) :=
  pushforward_independentPair μ ν f f

example (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) : (A.run input coins).2 ≤ A.budget input :=
  A.run_reads_le_budget input coins

example (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) :
    coinTapeTransitionCount A.machine (input.map some) (List.ofFn coins) ≤ A.budget input :=
  A.transitionCount_le_budget input coins

example (A : UniformRandomizedTape) (input : List Bool) (target : Bool) :
    eventMass (A.outcomeLaw input) (fun b => b = target) =
      eventMass (independentBlock fairBit (A.budget input))
        (fun coins => A.decision input coins = target) :=
  A.outcomeLaw_event input (fun b => b = target)

example (b : Bool) (input : List Bool)
    (coins : Fin ((UniformRandomizedTape.constant b).budget input) → Bool) :
    (UniformRandomizedTape.constant b).decision input coins = b :=
  UniformRandomizedTape.constant_decision b input coins

example (b : Bool) (input : List Bool) :
    eventMass ((UniformRandomizedTape.constant b).outcomeLaw input)
      (fun output => output = b) = 1 :=
  UniformRandomizedTape.constant_outcomeLaw_event b input

example {X : Fin 4 → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (real ideal : ∀ i, FinDist (X i)) (E : (∀ i, X i) → Prop) [DecidablePred E] :
    eventMass (independent ideal) E - eventMass (independent real) E =
      ∑ i : Fin 4,
        (eventMass (coordinateHybrid real ideal (i.val + 1)) E -
          eventMass (coordinateHybrid real ideal i.val) E) :=
  coordinateHybrid_four_eventMass_gap real ideal E

example {X : Fin 4 → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (real ideal : ∀ i, FinDist (X i)) (E : (∀ i, X i) → Prop) [DecidablePred E]
    {ε : ℝ}
    (h : ∀ i : Fin 4,
      |eventMass (coordinateHybrid real ideal (i.val + 1)) E -
        eventMass (coordinateHybrid real ideal i.val) E| ≤ ε) :
    |eventMass (independent ideal) E - eventMass (independent real) E| ≤ 4 * ε :=
  coordinateHybrid_four_eventMass_gap_le real ideal E h

example {ε : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ ε n) (h : InversePolynomialOften ε) :
    ¬ Negligible ε :=
  not_negligible_of_inversePolynomialOften hnonneg h

example {p r : ℕ} [NeZero p] [NeZero r] (g : (ZMod p)ˣ) (e : Fin r)
    (n : ℕ) (hg : orderOf g = r) (hr : 2 ≤ r) (hn : r ≤ 2 ^ n) :
    1 - solveError n ≤ eventMass
      (independentBlock
        (cyclicDlogRecordDist r (additiveGenerator g) (Additive.ofMul (g ^ e.val)))
        (amplifiedSamples n))
      (fun ω => (jointDlogVerified (additiveGenerator g) (Additive.ofMul (g ^ e.val))
        (List.ofFn ω)).1 = some (e.val : ZMod r)) :=
  cyclic_units_success_two_n g e n hg hr hn

example :
    Negligible (fun n => (1 / (2 : ℝ)) ^ (8 * n) +
      (32 * n : ℕ) * (1 / (2 : ℝ)) ^ n) :=
  negligible_training_error

example (regime : Regime) (head : Bool) (predict : Bool → Observation → Bool) :
    latentAccuracy regime head predict = (wins regime head predict : ℝ) / 32 :=
  latentAccuracy_eq_wins regime head predict

example (regime : Regime) (head : Bool) :
    latentAccuracy regime head (predictWithHead regime head) = (budget regime : ℝ) / 32 :=
  latentAccuracy_predictWithHead regime head

example {Side : Type} [Fintype Side] [DecidableEq Side]
    (μ : FinDist Side) (regime : Regime) (head : Bool)
    (predict : Side → Bool → Observation → Bool) :
    eventMass (FinDist.independentPair μ wordRecordLaw)
        (latentSideTestEvent regime head predict) ≤ (budget regime : ℝ) / 32 :=
  sideInformation_latentAccuracy_le μ regime head predict

example (G : PrimeGroup) (regime : Regime) (head : Bool) {rows : ℕ}
    (samples : Fin rows → Bool × (Fin 4 → Fin G.modulus))
    (identified : G.learnedRawHead regime head samples ≠ none) :
    eventMass G.rawRecordLaw (G.realTestEvent regime head
      (predictWithHead regime ((G.learnedRawHead regime head samples).getD false))) =
        (budget regime : ℝ) / 32 :=
  G.identified_realTraining_accuracy regime head samples identified

example (G : PrimeGroup) (regime : Regime) (head : Bool) (rows : ℕ) :
    (budget regime : ℝ) / 32 - ((misses regime : ℝ) / 32) ^ rows ≤
      eventMass (G.rawTrainingTestLaw rows) (fun pair =>
        G.learnedRawHead regime head pair.1 ≠ none →
          G.realTestEvent regime head
            (predictWithHead regime ((G.learnedRawHead regime head pair.1).getD false)) pair.2) :=
  G.rawTraining_identified_or_correct_lower_bound regime head rows

example (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
        G.realTestEvent .aligned head (G.rawLearnedPredictor .aligned head pair.1) pair.2) =
      1 - (1 / (2 : ℝ)) ^ (8 * n) / 2 :=
  G.aligned_rawTraining_population_accuracy head n

example (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
        G.realTestEvent .halfAligned head (G.rawLearnedPredictor .halfAligned head pair.1) pair.2) =
      3 / 4 - (3 / (4 : ℝ)) ^ (8 * n) / 4 :=
  G.halfAligned_rawTraining_population_accuracy head n

example (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
        G.realTestEvent .misaligned head (G.rawLearnedPredictor .misaligned head pair.1) pair.2) =
      1 / 2 :=
  G.misaligned_rawTraining_population_accuracy head n

example (G : PrimeGroup) (head : Bool) :
    Negligible (fun n => 1 - eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
      G.realTestEvent .aligned head (G.rawLearnedPredictor .aligned head pair.1) pair.2)) :=
  G.negligible_aligned_rawTraining_accuracy_error head

example (G : PrimeGroup) (head : Bool) :
    Negligible (fun n => 3 / 4 - eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
      G.realTestEvent .halfAligned head (G.rawLearnedPredictor .halfAligned head pair.1) pair.2)) :=
  G.negligible_halfAligned_rawTraining_accuracy_error head

example (G : PrimeGroup) (head : Bool) :
    Negligible (fun n => 1 / 2 - eventMass (G.rawTrainingTestLaw (8 * n)) (fun pair =>
      G.realTestEvent .misaligned head (G.rawLearnedPredictor .misaligned head pair.1) pair.2)) :=
  G.negligible_misaligned_rawTraining_accuracy_error head

example {X : Type} [Fintype X] [DecidableEq X]
    (μ : FinDist X) (E : X → Prop) [DecidablePred E] {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 0 < γ) :
    eventMass (independentBlock μ m)
        (fun samples => γ / 2 ≤ validationScore μ E m samples - eventMass μ E) ≤
      Real.exp (-(m : ℝ) * γ ^ 2 / 2) :=
  validation_midpoint_tail μ E hm hγ

example {Atom : Type} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) (D : Atom × Bool → Bool) :
    ∃ E : Atom × Bool → Bool,
      eventMass (challengeCoinLaw (realBitLaw μ hidden)) (coinPredictionEvent E) - 1 / 2 =
        |eventMass (realBitLaw μ hidden) (fun x => D x = true) -
          eventMass (idealBitLaw μ) (fun x => D x = true)| :=
  exists_coinPrediction_excess_abs_gap μ hidden D

example (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) :
    (A.complement).decision input coins = !A.decision input coins ∧
      (A.complement).budget input = A.budget input :=
  ⟨A.complement_decision input coins, rfl⟩

example (A : UniformRandomizedTape) (input : List Bool) (target : Bool) :
    eventMass (A.complement.outcomeLaw input) (fun output => output = target) =
      eventMass (A.outcomeLaw input) (fun output => (!output) = target) :=
  A.complement_outcomeLaw_event input target

example (A : UniformRandomizedTape) (input : List Bool) {m : ℕ}
    (hm : A.budget input = m) (hm' : A.complement.budget input = m) (coins : Fin m → Bool) :
    A.complement.decisionWithBudget input hm' coins = !A.decisionWithBudget input hm coins :=
  A.complement_decisionWithBudget input hm hm' coins

example {Atom : Type} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) (A : UniformRandomizedTape)
    (encode : Atom × Bool → List Bool) {m : ℕ} (hm : ∀ x, A.budget (encode x) = m) :
    ∃ (B : UniformRandomizedTape) (hB : ∀ x, B.budget (encode x) = m),
      eventMass (challengeCoinLaw (realBitLaw
        (μ.independentPair (independentBlock fairBit m)) (fun x => hidden x.1)))
        (coinPredictionEvent (randomizedTapeTable B encode hB)) - 1 / 2 =
      |eventMass (realBitLaw (μ.independentPair (independentBlock fairBit m))
          (fun x => hidden x.1)) (fun x => randomizedTapeTable A encode hm x = true) -
        eventMass (idealBitLaw (μ.independentPair (independentBlock fairBit m)))
          (fun x => randomizedTapeTable A encode hm x = true)| :=
  exists_tapeCoinPrediction_excess_abs_gap μ hidden A encode hm

#print axioms UniformRandomizedTape.coinTapeRunAux_complement
#print axioms UniformRandomizedTape.coinTapeRun_complement
#print axioms UniformRandomizedTape.complement_decision
#print axioms UniformRandomizedTape.complement_outcomeLaw_event
#print axioms UniformRandomizedTape.complement_decisionWithBudget
#print axioms randomizedTapeTable_complement
#print axioms exists_coinPrediction_excess_abs_gap
#print axioms exists_tapeCoinPrediction_excess_abs_gap

example {X : Type} [Fintype X] (μ : FinDist X) (E : X → Prop)
    (d₁ d₂ : DecidablePred E) :
    @eventMass X _ μ E d₁ = @eventMass X _ μ E d₂ :=
  eventMass_decidablePred_irrelevant μ E d₁ d₂

example {X : Type} [Fintype X] (μ : FinDist X) (E F : X → Prop)
    [DecidablePred E] [DecidablePred F] (h : ∀ x, E x ↔ F x) :
    eventMass μ E = eventMass μ F :=
  eventMass_congr μ E F h

#print axioms eventMass_decidablePred_irrelevant
#print axioms eventMass_congr
#print axioms eventMass_pushforward
#print axioms hybrid_all
#print axioms insert_fresh
#print axioms PrimeGroup.challenge_distinguisher_gap_eq_prediction_gap
#print axioms PrimeGroup.realChallenge_eq_relabel
#print axioms PrimeGroup.realInputLaw_eq_relabel
#print axioms PrimeGroup.realRecordLaw_eq_relabel
#print axioms PrimeGroup.exponentHalfEquiv
#print axioms PrimeGroup.hiddenBit_eq_exponentHalfEquiv_fst
#print axioms PrimeGroup.uniformFin_eq_relabel_exponentHalf
#print axioms PrimeGroup.eventMass_hiddenBit
#print axioms wordTraining_missing_probability
#print axioms aligned_wordTraining_missing_probability
#print axioms halfAligned_wordTraining_missing_probability
#print axioms PrimeGroup.exponentBlock_latentWord_fiber
#print axioms PrimeGroup.rawRecordLaw_latentWord
#print axioms PrimeGroup.realTraining_missing_probability
#print axioms PrimeGroup.aligned_realTraining_missing_probability
#print axioms PrimeGroup.halfAligned_realTraining_missing_probability
#print axioms PrimeGroup.misaligned_realTraining_missing_probability
#print axioms latentAccuracy_eq_wins
#print axioms latentAccuracy_le_budget
#print axioms latentAccuracy_predictWithHead
#print axioms sideInformation_latentAccuracy_le
#print axioms PrimeGroup.realTest_accuracy
#print axioms PrimeGroup.learnedRawHead_eq_some
#print axioms PrimeGroup.identified_realTraining_accuracy
#print axioms PrimeGroup.rawTraining_identified_probability
#print axioms PrimeGroup.rawTraining_identified_test_probability
#print axioms PrimeGroup.rawTraining_identified_or_correct_lower_bound
#print axioms independentPair_eventMass_and
#print axioms coordinateHybrid_four_eventMass_gap
#print axioms coordinateHybrid_four_eventMass_gap_le
#print axioms UniformRandomizedTape.run_reads_le_budget
#print axioms UniformRandomizedTape.transitionCount_le_budget
#print axioms UniformRandomizedTape.outcomeLaw_event
#print axioms UniformRandomizedTape.constant_decision
#print axioms UniformRandomizedTape.constant_outcomeLaw_event
#print axioms ideal_coinPredictionEvent
#print axioms coinPrediction_excess_eq_gap
#print axioms PrimeGroup.rawTraining_population_accuracy
#print axioms PrimeGroup.aligned_rawTraining_population_accuracy
#print axioms PrimeGroup.halfAligned_rawTraining_population_accuracy
#print axioms PrimeGroup.misaligned_rawTraining_population_accuracy
#print axioms negligible_three_div_four_pow
#print axioms negligible_three_div_four_eight_n_error
#print axioms PrimeGroup.negligible_aligned_rawTraining_accuracy_error
#print axioms PrimeGroup.negligible_halfAligned_rawTraining_accuracy_error
#print axioms PrimeGroup.negligible_misaligned_rawTraining_accuracy_error
#print axioms validationScore_expectation
#print axioms validation_upper_tail
#print axioms validation_midpoint_tail
#print axioms not_negligible_of_inversePolynomialOften
#print axioms cyclic_units_success_two_n
#print axioms cyclic_units_failures_le
#print axioms negligible_training_error

end
end QuantumMachineLearningTests.AlignedDiscreteLogLearning
