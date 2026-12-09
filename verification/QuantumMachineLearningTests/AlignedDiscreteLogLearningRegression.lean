import QuantumMachineLearning.AlignedDiscreteLogLearning.Disclosure

set_option autoImplicit false
set_option warningAsError true

open QuantumMachineLearning.AlignedDiscreteLogLearning

example (a b c d head : Bool) :
    label head false ⟨a, b, c, d⟩ = ((a ^^ b) ^^ (head && (c ^^ d))) ∧
    label head true ⟨a, b, c, d⟩ = ((a ^^ c) ^^ (head && (b ^^ c))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases head <;> decide

example (a b c d : Bool) :
    disclose .aligned true ⟨a, b, c, d⟩ = (a ^^ c, b ^^ c) ∧
    disclose .halfAligned false ⟨a, b, c, d⟩ = (a ^^ b, c ^^ d) ∧
    disclose .halfAligned true ⟨a, b, c, d⟩ = (a, d) ∧
    disclose .misaligned false ⟨a, b, c, d⟩ = (a, d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

example : words.length = 16 ∧ trainingPool.length = 32 := by decide

example {Raw State : Type} (head : Bool)
    (train : List (LabeledRow Raw) → State) (predict : State → Raw → Bool → Bool × Bool → Bool)
    (draws : List (List (LabeledRow Raw) × Raw)) :
    totalIdealWins .aligned head train predict draws ≤ 32 * draws.length ∧
    totalIdealWins .halfAligned head train predict draws ≤ 24 * draws.length ∧
    totalIdealWins .misaligned head train predict draws ≤ 16 * draws.length := by
  simpa only [budget, Nat.mul_comm draws.length] using
    And.intro (totalIdealWins_le .aligned head train predict draws)
      (And.intro (totalIdealWins_le .halfAligned head train predict draws)
        (totalIdealWins_le .misaligned head train predict draws))

example (head : Bool) :
    wins .aligned head (predictWithHead .aligned head) = 32 ∧
    wins .halfAligned head (predictWithHead .halfAligned head) = 24 ∧
    wins .misaligned head (fun _ _ => false) = 16 := by
  have hidden : (predictWithHead .misaligned head) = (fun _ _ => false) := by
    funext c observed
    rfl
  exact ⟨predictWithHead_attains .aligned head, predictWithHead_attains .halfAligned head,
    hidden ▸ predictWithHead_attains .misaligned head⟩

example (head : Bool) (n : Nat) :
    (iidDraws trainingPool n).length = 32 ^ n ∧
    (iidDraws trainingPool n).countP (fun rows => rows.all
      (fun e => !(informative .halfAligned (makeRow .halfAligned head e.1 () e.2)))) = 24 ^ n :=
  ⟨iid_training_count n, count_iid_no_identification .halfAligned head n⟩

example {Atom State : Type} (head : Bool) (train : List (LabeledRow (Fin 4 → Atom)) → State)
    (predict : State → (Fin 4 → Atom) → Bool → Bool × Bool → Bool)
    (draws : List (List (LabeledRow (Fin 4 → Atom)) × (Fin 4 → Atom × Bool)))
    (error : Nat) (single : ∀ i : Fin 4,
      challengeAgreement .halfAligned head train predict (testTrials draws) i false ≤
      challengeAgreement .halfAligned head train predict (testTrials draws) i true + error) :
    (testTrials draws).length = draws.length * 32 ∧
    hybridAgreement .halfAligned head train predict (testTrials draws) 0 ≤
      draws.length * 24 + 4 * error :=
  ⟨testTrials_count draws, matched_real_bound .halfAligned head train predict draws error single⟩

example :
    validationCount (List.replicate 2 (referencePool .halfAligned)) 2 = 576 ∧
    validationCount (List.replicate 2 (referencePool .misaligned)) 2 = 256 ∧
    validationCount (List.replicate 2 (referencePool .misaligned)) 1 = 768 := by
  change validationCount [referencePool .halfAligned, referencePool .halfAligned] (1 + 1) = 576 ∧
    validationCount [referencePool .misaligned, referencePool .misaligned] (1 + 1) = 256 ∧
    validationCount [referencePool .misaligned, referencePool .misaligned] (0 + 1) = 768
  rw [validationCount_cons (referencePool .halfAligned) [referencePool .halfAligned] 1,
    validationCount_cons (referencePool .misaligned) [referencePool .misaligned] 1,
    validationCount_cons (referencePool .misaligned) [referencePool .misaligned] 0]
  decide

example {Atom : Type} (n : Nat) (outers : List (ValidationOuter Atom n)) :
    (validationTrials outers).length = outers.length * 32 ^ n :=
  validationTrials_length outers

example {Atom State : Type} (n : Nat) (head : Bool)
    (train : List (LabeledRow (Fin 4 → Atom)) → State)
    (predict : State → (Fin 4 → Atom) → Bool → Bool × Bool → Bool)
    (outers : List (ValidationOuter Atom n)) (threshold error : Nat)
    (single : ∀ i : Fin (4 * n),
      batchChallenge .halfAligned head train predict (validationTrials outers) threshold i false ≤
      batchChallenge .halfAligned head train predict (validationTrials outers) threshold i true
        + error) :
    batchAgreement .halfAligned head train predict (validationTrials outers) threshold 0 ≤
      outers.length * validationCount (List.replicate n
        (List.replicate 24 true ++ List.replicate 8 false)) threshold + (4 * n) * error :=
  matched_validation_bound .halfAligned head train predict outers threshold error single

#print axioms span_iff_aligned
#print axioms disclose_balanced
#print axioms label_balanced
#print axioms learnThenPredict_attains
#print axioms count_iid_no_identification
#print axioms iid_training_count
#print axioms challenge_event_pair
#print axioms hybrid_preserves_raw
#print axioms testTrials_count
#print axioms matched_real_bound
#print axioms matched_validation_bound
#print axioms validationTrials_length
