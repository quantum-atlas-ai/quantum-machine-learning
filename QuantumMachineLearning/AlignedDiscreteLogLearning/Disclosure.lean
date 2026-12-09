module

public import Std.Tactic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

/-!

# Exact finite-disclosure model

This module fixes the three equal-width disclosure policies, their ideal Bayes
ceilings, the honest-training hybrids, and the independent validation counts.
It does not assert the hard-bit or quantum-computation interfaces as hypotheses.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning
@[expose] public section

/-- A four-bit exponent feature vector or linear functional over `Bool`. -/
structure Bits4 where
  b₁ : Bool
  b₂ : Bool
  b₃ : Bool
  b₄ : Bool
  deriving DecidableEq, Repr, Fintype, Inhabited

abbrev Observation := Bool × Bool

/-- The width-two disclosure policy used in an experimental arm. -/
inductive Regime where
  | aligned
  | halfAligned
  | misaligned
  deriving DecidableEq, Repr

/-- Uniform latent bits, as a finite list with each word present once. -/
def words : List Bits4 :=
  [false, true].flatMap fun b₁ =>
    [false, true].flatMap fun b₂ =>
      [false, true].flatMap fun b₃ =>
        [false, true].map fun b₄ => ⟨b₁, b₂, b₃, b₄⟩

/-- The inner product of the mask and the latent word over `𝔽₂`. -/
def dot (mask x : Bits4) : Bool :=
  (mask.b₁ && x.b₁) ^^ (mask.b₂ && x.b₂) ^^ (mask.b₃ && x.b₃) ^^ (mask.b₄ && x.b₄)

/-- Sum of two masks over `𝔽₂`. -/
def add (x y : Bits4) : Bits4 :=
  ⟨x.b₁ ^^ y.b₁, x.b₂ ^^ y.b₂, x.b₃ ^^ y.b₃, x.b₄ ^^ y.b₄⟩

/-- The two label features at each public context. -/
def signal : Bool → Bits4 × Bits4
  | false => (⟨true, true, false, false⟩, ⟨false, false, true, true⟩)
  | true => (⟨true, false, true, false⟩, ⟨false, true, true, false⟩)

/-- Whether the active disclosure equals the label features. -/
def isAligned : Regime → Bool → Bool
  | .aligned, _ => true
  | .halfAligned, context => !context
  | .misaligned, _ => false

/-- The pair of disclosed masks at the specified context and regime. -/
def disclosedRows (regime : Regime) (context : Bool) : Bits4 × Bits4 :=
  if isAligned regime context then signal context
  else (⟨true, false, false, false⟩, ⟨false, false, false, true⟩)

/-- The unknown head selects the first feature or the sum of both features. -/
def targetRow (head context : Bool) : Bits4 :=
  if head then add (signal context).1 (signal context).2 else (signal context).1

/-- The target label is independent of the disclosure regime. -/
def label (head context : Bool) (x : Bits4) : Bool := dot (targetRow head context) x

/-- The two observed feature bits in a particular experimental arm. -/
def disclose (regime : Regime) (context : Bool) (x : Bits4) : Observation :=
  (dot (disclosedRows regime context).1 x, dot (disclosedRows regime context).2 x)

/-- Membership in the span of the two disclosed rows over `𝔽₂`. -/
def inDisclosureSpan (regime : Regime) (head context : Bool) : Bool :=
  let (a, b) := disclosedRows regime context
  let w := targetRow head context
  decide (w = ⟨false, false, false, false⟩ ∨ w = a ∨ w = b ∨ w = add a b)

/-- The three paired regimes agree exactly with the row-space test for either head. -/
theorem span_iff_aligned (regime : Regime) (head context : Bool) :
    inDisclosureSpan regime head context = isAligned regime context := by
  cases regime <;> cases head <;> cases context <;> decide

/-- Each possible observation occurs four times at every fixed context. -/
theorem disclose_balanced (regime : Regime) (context left right : Bool) :
    words.countP (fun x => disclose regime context x == (left, right)) = 4 := by
  cases regime <;> cases context <;> cases left <;> cases right <;> decide

/-- The binary label is balanced for every head and context. -/
theorem label_balanced (head context : Bool) : words.countP (label head context) = 8 := by
  cases head <;> cases context <;> decide

/-- In the aligned case the disclosed pair gives the label by the shared linear head. -/
theorem aligned_readout (regime : Regime) (head context : Bool) (x : Bits4)
    (aligned : isAligned regime context = true) :
    label head context x = ((disclose regime context x).1 ^^ (head && (disclose regime context x).2)) := by
  cases regime <;> cases context <;> cases head <;> rcases x with ⟨a, b, c, d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide

/-- In each outside-row-space fiber both labels occur twice. -/
theorem unaligned_fiber (regime : Regime) (head context left right answer : Bool)
    (unaligned : isAligned regime context = false) :
    words.countP (fun x => disclose regime context x == (left, right) &&
      label head context x == answer) = 2 := by
  cases regime <;> cases head <;> cases context <;> cases left <;> cases right <;> cases answer <;>
    first | contradiction | decide

/-- Counting agreement by its four disjoint observation fibers. -/
theorem count_by_observation {α : Type} (examples : List α)
    (observation : α → Observation) (target : α → Bool) (predict : Observation → Bool) :
    examples.countP (fun x => target x == predict (observation x)) =
      examples.countP (fun x => observation x == (false, false) && target x == predict (false, false)) +
      examples.countP (fun x => observation x == (false, true) && target x == predict (false, true)) +
      examples.countP (fun x => observation x == (true, false) && target x == predict (true, false)) +
      examples.countP (fun x => observation x == (true, true) && target x == predict (true, true)) := by
  induction examples with
  | nil => rfl
  | cons x rest ih =>
      rcases h : observation x with ⟨first, second⟩
      cases first <;> cases second <;>
        simp [List.countP_cons, ih, h] <;> omega

/-- Number of wins over all 16 latent inputs at one fixed public context. -/
def contextWins (regime : Regime) (head context : Bool) (predict : Observation → Bool) : Nat :=
  words.countP (fun x => label head context x == predict (disclose regime context x))

/-- Outside the disclosure row space every decision rule attains exactly one-half. -/
theorem unaligned_context_wins (regime : Regime) (head context : Bool)
    (predict : Observation → Bool) (unaligned : isAligned regime context = false) :
    contextWins regime head context predict = 8 := by
  unfold contextWins
  rw [count_by_observation]
  simp only [unaligned_fiber regime head context _ _ _ unaligned]

/-- Over both equiprobable contexts the denominators are 32 test cases. -/
def wins (regime : Regime) (head : Bool) (predict : Bool → Observation → Bool) : Nat :=
  contextWins regime head false (predict false) + contextWins regime head true (predict true)

/-- The exact attainable number of wins in each arm out of 32. -/
def budget : Regime → Nat
  | .aligned => 32
  | .halfAligned => 24
  | .misaligned => 16

/-- No fixed classical prediction rule can exceed the corresponding ideal Bayes accuracy. -/
theorem wins_le_budget (regime : Regime) (head : Bool) (predict : Bool → Observation → Bool) :
    wins regime head predict ≤ budget regime := by
  have upper (c : Bool) : contextWins regime head c (predict c) ≤ 16 := by
    exact List.countP_le_length (l := words)
  cases regime with
  | aligned =>
      have h₀ := upper false
      have h₁ := upper true
      change contextWins .aligned head false (predict false) + contextWins .aligned head true (predict true) ≤ 32
      omega
  | halfAligned =>
      have h₀ := upper false
      change contextWins .halfAligned head false (predict false) +
        contextWins .halfAligned head true (predict true) ≤ 24
      rw [unaligned_context_wins .halfAligned head true (predict true) rfl]
      omega
  | misaligned =>
      change contextWins .misaligned head false (predict false) +
        contextWins .misaligned head true (predict true) ≤ 16
      rw [unaligned_context_wins .misaligned head false (predict false) rfl,
        unaligned_context_wins .misaligned head true (predict true) rfl]

/-- Decode disclosed signal features when possible and return zero in a fair fiber. -/
def predictWithHead (regime : Regime) (head context : Bool) (seen : Observation) : Bool :=
  if isAligned regime context then seen.1 ^^ (head && seen.2) else false

/-- The simple readout attains `1`, `3/4`, and `1/2` respectively. -/
theorem predictWithHead_attains (regime : Regime) (head : Bool) :
    wins regime head (predictWithHead regime head) = budget regime := by
  cases regime <;> cases head <;> decide

/-- The training information made available by the real generator. -/
structure LabeledRow (Raw : Type) where
  raw : Raw
  context : Bool
  seen : Observation
  answer : Bool
  deriving DecidableEq, Fintype

/-- Construct one real training row from its raw data and its true latent bits. -/
def makeRow {Raw : Type} (regime : Regime) (head context : Bool) (raw : Raw) (x : Bits4) :
    LabeledRow Raw :=
  ⟨raw, context, disclose regime context x, label head context x⟩

/-- A row that fixes the unknown head through the disclosed linear features. -/
def informative {Raw : Type} (regime : Regime) (row : LabeledRow Raw) : Bool :=
  isAligned regime row.context && row.seen.2

/-- The first informative training record suffices to learn the unknown head. -/
def learnHead {Raw : Type} (regime : Regime) : List (LabeledRow Raw) → Option Bool
  | [] => none
  | row :: rows =>
    if informative regime row then some (row.answer ^^ row.seen.1) else learnHead regime rows

/-- Training on genuine rows recovers exactly the chosen head if it encounters an informative row. -/
theorem learnHead_genuine {Raw : Type} (regime : Regime) (head : Bool)
    (examples : List (Raw × Bool × Bits4)) :
    let rows := examples.map (fun e => makeRow regime head e.2.1 e.1 e.2.2)
    learnHead regime rows = if rows.any (informative regime) then some head else none := by
  induction examples with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨raw, context, x⟩
      simp only [List.map_cons, learnHead, List.any_cons]
      by_cases hit : informative regime (makeRow regime head context raw x) = true
      · have fields : isAligned regime context = true ∧ (disclose regime context x).2 = true :=
          Bool.and_eq_true_iff.mp hit
        simp only [hit, ↓reduceIte, Bool.true_or]
        change some (label head context x ^^ (disclose regime context x).1) = some head
        rw [aligned_readout regime head context x fields.1, fields.2]
        cases head <;> cases (disclose regime context x).1 <;> rfl
      · have notInformative : informative regime (makeRow regime head context raw x) = false :=
          (Bool.eq_false_or_eq_true _).resolve_left hit
        simp only [notInformative, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact ih

/-- Score every independent ideal test word, while retaining the actual training records and raw input. -/
def totalIdealWins {Raw State : Type} (regime : Regime) (head : Bool)
    (train : List (LabeledRow Raw) → State) (predict : State → Raw → Bool → Observation → Bool)
    (observed : List (List (LabeledRow Raw) × Raw)) : Nat :=
  (observed.map (fun e => wins regime head (predict (train e.1) e.2))).sum

/-- Genuine training, raw test input and arbitrary fixed coins cannot raise the independent ideal ceiling. -/
theorem totalIdealWins_le {Raw State : Type} (regime : Regime) (head : Bool)
    (train : List (LabeledRow Raw) → State) (predict : State → Raw → Bool → Observation → Bool)
    (observed : List (List (LabeledRow Raw) × Raw)) :
    totalIdealWins regime head train predict observed ≤ observed.length * budget regime := by
  induction observed with
  | nil => simp [totalIdealWins]
  | cons e rest ih =>
      have bound := wins_le_budget regime head (predict (train e.1) e.2)
      change wins regime head (predict (train e.1) e.2) + totalIdealWins regime head train predict rest ≤
        (rest.length + 1) * budget regime
      rw [Nat.succ_mul, Nat.add_comm (rest.length * budget regime)]
      exact Nat.add_le_add bound ih

/-- Training and readout attain the ceiling on any genuine transcript that identifies the head. -/
theorem learnThenPredict_attains {Raw : Type} (regime : Regime) (head : Bool)
    (examples : List (Raw × Bool × Bits4))
    (identified : (examples.map (fun e => makeRow regime head e.2.1 e.1 e.2.2)).any
      (informative regime) = true) :
    let learned := learnHead regime (examples.map (fun e => makeRow regime head e.2.1 e.1 e.2.2))
    wins regime head (predictWithHead regime (learned.getD false)) = budget regime := by
  dsimp only
  rw [learnHead_genuine]
  simp only [identified, ↓reduceIte]
  exact predictWithHead_attains regime head

/-- Enumerate independent draws with replacement from a finite space without removing multiplicities. -/
def iidDraws {α : Type} (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => pool.flatMap fun x => (iidDraws pool n).map (fun rest => x :: rest)

/-- The count of all-pass sequences factors over the first draw and the remaining draws. -/
theorem count_all_cons {α : Type} (pool : List α) (tails : List (List α)) (pass : α → Bool) :
    (pool.flatMap fun x => tails.map (fun rest => x :: rest)).countP (fun xs => xs.all pass) =
      pool.countP pass * tails.countP (fun xs => xs.all pass) := by
  induction pool with
  | nil => simp
  | cons x pool ih =>
      by_cases h : pass x = true
      · simp [Function.comp_def, h, ih, Nat.add_mul, Nat.add_comm]
      · have no := (Bool.eq_false_or_eq_true _).resolve_left h
        simp [Function.comp_def, no, ih]

/-- Under independent uniform choices the count of sequences passing every check is a power. -/
theorem count_all_iid {α : Type} (pool : List α) (pass : α → Bool) (n : Nat) :
    (iidDraws pool n).countP (fun xs => xs.all pass) = (pool.countP pass) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iidDraws, count_all_cons, ih, Nat.pow_succ, Nat.mul_comm]

/-- One training draw consists of a fair context and a fair latent word. -/
def trainingPool : List (Bool × Bits4) :=
  [false, true].flatMap fun c => words.map fun x => (c, x)

/-- Number of the 32 one-row draws that do not identify the head via this disclosure. -/
def misses : Regime → Nat
  | .aligned => 16
  | .halfAligned => 24
  | .misaligned => 32

/-- The exact no-identification count from `n` independent draws is `misses regime ^ n`. -/
theorem count_iid_no_identification (regime : Regime) (head : Bool) (n : Nat) :
    (iidDraws trainingPool n).countP
      (fun rows => rows.all (fun e => !(informative regime (makeRow regime head e.1 () e.2)))) =
      misses regime ^ n := by
  rw [count_all_iid]
  have base : trainingPool.countP
      (fun e => !(informative regime (makeRow regime head e.1 () e.2))) = misses regime := by
    cases regime <;> cases head <;> decide
  rw [base]

/-- The exact denominator for a uniform draw of an `n`-row training transcript. -/
theorem iid_training_count (n : Nat) : (iidDraws trainingPool n).length = 32 ^ n := by
  have allTrue (xs : List (Bool × Bits4)) : xs.all (fun _ => true) = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have count := count_all_iid trainingPool (fun _ => true) n
  simp only [allTrue, List.countP_true] at count
  exact count

/-- A ciphertext slot, with its real or replacement exponent bit. -/
abbrev Slot (Atom : Type) := Atom × Bool

/-- All four raw group elements visible to the learning algorithm. -/
abbrev RawInput (Atom : Type) := Fin 4 → Atom

/-- The four bits supplied by the real witnesses or by independent replacement bits. -/
def slotBits {Atom : Type} (slots : Fin 4 → Slot Atom) : Bits4 :=
  ⟨(slots 0).2, (slots 1).2, (slots 2).2, (slots 3).2⟩

/-- The hybrid keeps every ciphertext and replaces only the first `boundary` latent bits. -/
def hybridSlots {Atom : Type} (boundary : Nat) (real fresh : Fin 4 → Slot Atom) : Fin 4 → Slot Atom :=
  fun j => ((real j).1, if j.val < boundary then (fresh j).2 else (real j).2)

/-- Insert a hard-bit challenge at `i` and generate all other slots by the public hybrid prescription. -/
def insertChallenge {Atom : Type} (i : Fin 4) (challenge : Slot Atom)
    (real fresh : Fin 4 → Slot Atom) : Fin 4 → Slot Atom :=
  fun j => if j = i then challenge else hybridSlots i.val real fresh j

/-- A real hard-bit challenge makes the earlier of the two adjacent test hybrids. -/
theorem insert_real {Atom : Type} (i : Fin 4) (real fresh : Fin 4 → Slot Atom) :
    insertChallenge i (real i) real fresh = hybridSlots i.val real fresh := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [insertChallenge, hybridSlots]
  · simp [insertChallenge, eq]

/-- An independent challenge bit makes the later of the two adjacent test hybrids. -/
theorem insert_fresh {Atom : Type} (i : Fin 4) (real fresh : Fin 4 → Slot Atom) :
    insertChallenge i ((real i).1, (fresh i).2) real fresh = hybridSlots (i.val + 1) real fresh := by
  funext j
  rw [insertChallenge]
  by_cases eq : j = i
  · subst j
    simp [hybridSlots]
  · have different : j.val ≠ i.val := fun h => eq (Fin.ext h)
    have sameThreshold : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [eq, hybridSlots, sameThreshold]

/-- The distinguisher's event is prediction agreement on the hybrid test row, using shared training. -/
def testEvent {Atom State : Type} (regime : Regime) (head context : Bool)
    (training : List (LabeledRow (RawInput Atom)))
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (slots : Fin 4 → Slot Atom) : Bool :=
  let bits := slotBits slots
  label head context bits == predict (train training) (fun j => (slots j).1) context
    (disclose regime context bits)

/-- Both challenge cases retain the original training and recompute the test label and disclosure together. -/
theorem challenge_event_pair {Atom State : Type} (regime : Regime) (head context : Bool)
    (training : List (LabeledRow (RawInput Atom)))
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (real fresh : Fin 4 → Slot Atom) (i : Fin 4) :
    let event := testEvent regime head context training train predict
    event (insertChallenge i (real i) real fresh) = event (hybridSlots i.val real fresh) ∧
    event (insertChallenge i ((real i).1, (fresh i).2) real fresh) =
      event (hybridSlots (i.val + 1) real fresh) := by
  exact ⟨congrArg _ (insert_real i real fresh), congrArg _ (insert_fresh i real fresh)⟩

/-- Replacing latent test bits leaves the raw test input unchanged. -/
theorem hybrid_preserves_raw {Atom : Type} (boundary : Nat) (real fresh : Fin 4 → Slot Atom)
    (j : Fin 4) :
    (hybridSlots boundary real fresh j).1 = (real j).1 := by
  simp [hybridSlots]

/-- A common draw of the real training rows, test context and coupled test slots. -/
structure Trial (Atom : Type) where
  training : List (LabeledRow (RawInput Atom))
  context : Bool
  real : Fin 4 → Slot Atom
  fresh : Fin 4 → Slot Atom

/-- Count wins across a finite ensemble after replacing the first `boundary` slots. -/
def hybridAgreement {Atom State : Type} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (trials : List (Trial Atom)) (boundary : Nat) : Nat :=
  trials.countP fun e => testEvent regime head e.context e.training train predict
    (hybridSlots boundary e.real e.fresh)

/-- Score the single-coordinate hard-bit test with the unchanged training sample of each trial. -/
def challengeAgreement {Atom State : Type} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (trials : List (Trial Atom)) (i : Fin 4) (independent : Bool) : Nat :=
  trials.countP fun e => testEvent regime head e.context e.training train predict
    (insertChallenge i (if independent then ((e.real i).1, (e.fresh i).2) else e.real i)
      e.real e.fresh)

/-- Four single-bit agreement bounds transfer to the real and fully replaced test scores. -/
theorem four_hybrid_bound {Atom State : Type} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (trials : List (Trial Atom)) (error : Nat)
    (each : ∀ i, challengeAgreement regime head train predict trials i false ≤
      challengeAgreement regime head train predict trials i true + error) :
    hybridAgreement regime head train predict trials 0 ≤
      hybridAgreement regime head train predict trials 4 + 4 * error := by
  have matchesEarlier (i : Fin 4) : challengeAgreement regime head train predict trials i false =
      hybridAgreement regime head train predict trials i.val := by
    unfold challengeAgreement hybridAgreement
    refine List.countP_congr fun e _ => ?_
    simp [insert_real]
  have matchesLater (i : Fin 4) : challengeAgreement regime head train predict trials i true =
      hybridAgreement regime head train predict trials (i.val + 1) := by
    unfold challengeAgreement hybridAgreement
    refine List.countP_congr fun e _ => ?_
    simp [insert_fresh]
  have step (i : Fin 4) := each i
  simp only [matchesEarlier, matchesLater] at step
  have step₀ := step ⟨0, by decide⟩
  have step₁ := step ⟨1, by decide⟩
  have step₂ := step ⟨2, by decide⟩
  have step₃ := step ⟨3, by decide⟩
  change hybridAgreement regime head train predict trials 0 ≤
    hybridAgreement regime head train predict trials 1 + error at step₀
  change hybridAgreement regime head train predict trials 1 ≤
    hybridAgreement regime head train predict trials 2 + error at step₁
  change hybridAgreement regime head train predict trials 2 ≤
    hybridAgreement regime head train predict trials 3 + error at step₂
  change hybridAgreement regime head train predict trials 3 ≤
    hybridAgreement regime head train predict trials 4 + error at step₃
  omega

/-- Read one coordinate of a latent word. -/
def bitAt (bits : Bits4) (i : Fin 4) : Bool :=
  if i.val = 0 then bits.b₁ else if i.val = 1 then bits.b₂ else if i.val = 2 then bits.b₃ else bits.b₄

/-- Keep every raw element and assign the supplied word of independent test bits. -/
def replaceWord {Atom : Type} (real : Fin 4 → Slot Atom) (bits : Bits4) : Fin 4 → Slot Atom :=
  fun i => ((real i).1, bitAt bits i)

/-- Reading the slot bits after replacing a word returns exactly that word. -/
theorem slotBits_replaceWord {Atom : Type} (real : Fin 4 → Slot Atom) (bits : Bits4) :
    slotBits (replaceWord real bits) = bits := by
  cases bits
  rfl

/-- The final hybrid keeps the original ciphertexts and uses all four replacement bits. -/
theorem hybrid_all {Atom : Type} (real fresh : Fin 4 → Slot Atom) :
    hybridSlots 4 real fresh = fun i => ((real i).1, (fresh i).2) := by
  funext i
  simp [hybridSlots, i.isLt]

/-- A single outer draw fixes the training sample and raw test elements with their real bits. -/
abbrev OuterDraw (Atom : Type) := List (LabeledRow (RawInput Atom)) × (Fin 4 → Slot Atom)

/-- For each outer draw, enumerate the fair context and independent fair test word. -/
def testTrials {Atom : Type} (draws : List (OuterDraw Atom)) : List (Trial Atom) :=
  draws.flatMap fun draw => trainingPool.map fun input =>
    ⟨draw.1, input.1, draw.2, replaceWord draw.2 input.2⟩

/-- Each retained outer draw contributes exactly 32 equally weighted test cases. -/
theorem testTrials_count {Atom : Type} (draws : List (OuterDraw Atom)) :
    (testTrials draws).length = draws.length * 32 := by
  induction draws with
  | nil => rfl
  | cons draw draws ih =>
      simp only [testTrials, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, Nat.succ_mul]
      change 32 + (testTrials draws).length = draws.length * 32 + 32
      rw [ih, Nat.add_comm]

/-- The final hybrid count is the independent ideal count on the very same outer draws. -/
theorem finalHybrid_eq_ideal {Atom State : Type} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (draws : List (OuterDraw Atom)) :
    hybridAgreement regime head train predict (testTrials draws) 4 =
      totalIdealWins regime head train predict (draws.map fun draw => (draw.1, fun i => (draw.2 i).1)) := by
  induction draws with
  | nil => rfl
  | cons draw draws ih =>
      change hybridAgreement regime head train predict
        ((trainingPool.map fun input => ⟨draw.1, input.1, draw.2, replaceWord draw.2 input.2⟩) ++
          testTrials draws) 4 =
        wins regime head (predict (train draw.1) (fun i => (draw.2 i).1)) +
          totalIdealWins regime head train predict (draws.map fun e => (e.1, fun i => (e.2 i).1))
      unfold hybridAgreement at *
      rw [List.countP_append, ih]
      congr 1
      have hfresh (bits : Bits4) :
          (fun i => ((draw.2 i).1, (replaceWord draw.2 bits i).2)) =
            replaceWord draw.2 bits := by
        funext i
        rfl
      simp [trainingPool, Function.comp_def, hybrid_all, wins, contextWins, testEvent,
        hfresh, slotBits_replaceWord]

/-- Any finite single-bit prediction gap transfers to the real accuracy with the ideal ceiling. -/
theorem matched_real_bound {Atom State : Type} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (draws : List (OuterDraw Atom)) (error : Nat)
    (each : ∀ i, challengeAgreement regime head train predict (testTrials draws) i false ≤
      challengeAgreement regime head train predict (testTrials draws) i true + error) :
    hybridAgreement regime head train predict (testTrials draws) 0 ≤
      draws.length * budget regime + 4 * error := by
  have transfer := four_hybrid_bound regime head train predict (testTrials draws) error each
  rw [finalHybrid_eq_ideal] at transfer
  have ceiling := totalIdealWins_le regime head train predict
    (draws.map fun e => (e.1, fun i => (e.2 i).1))
  rw [List.length_map] at ceiling
  exact Nat.le_trans transfer (Nat.add_le_add_right ceiling _)

/-- Enumerate one independent choice from every finite validation pool. -/
def independentChoices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | pool :: pools => pool.flatMap fun value =>
      (independentChoices pools).map (value :: ·)

/-- Count independent score vectors whose number of wins reaches a fixed threshold. -/
def validationCount (pools : List (List Bool)) (threshold : Nat) : Nat :=
  (independentChoices pools).countP fun scores => decide (threshold ≤ scores.countP id)

/-- Raising the threshold can only decrease the count of accepted score vectors. -/
theorem validationCount_antitone (pools : List (List Bool)) {low high : Nat}
    (order : low ≤ high) : validationCount pools high ≤ validationCount pools low := by
  apply List.countP_mono_left
  intro scores _ accepted
  exact decide_eq_true (Nat.le_trans order (of_decide_eq_true accepted))

/-- The size of an independent batch is the product of the successive pool sizes. -/
theorem independentChoices_length_uniform {α : Type} (pools : List (List α)) (width : Nat)
    (lengths : ∀ pool ∈ pools, pool.length = width) :
    (independentChoices pools).length = width ^ pools.length := by
  induction pools with
  | nil => rfl
  | cons pool pools ih =>
      have here := lengths pool (List.mem_cons_self ..)
      have rest := ih (fun next h => lengths next (List.mem_cons_of_mem _ h))
      have product (xs : List α) (tails : List (List α)) :
          (xs.flatMap fun value => tails.map (value :: ·)).length = xs.length * tails.length := by
        induction xs with
        | nil => simp
        | cons value xs ih =>
            simp [ih, Nat.succ_mul, Nat.add_comm]
      simp only [independentChoices, List.length_cons, product, here, rest, Nat.pow_succ]
      exact Nat.mul_comm _ _

/-- A passing first row lowers the number of additional wins required by one. -/
theorem validationCount_cons (pool : List Bool) (pools : List (List Bool)) (k : Nat) :
    validationCount (pool :: pools) (k + 1) =
      pool.countP id * validationCount pools k +
      (pool.countP fun bit => !bit) * validationCount pools (k + 1) := by
  have expand (P : List Bool → Bool) :
      (independentChoices (pool :: pools)).countP P =
        (pool.map fun bit =>
          (independentChoices pools).countP (fun scores => P (bit :: scores))).sum := by
    simp only [independentChoices]
    induction pool with
    | nil => simp
    | cons bit pool ih =>
        simp only [List.flatMap_cons, List.countP_append, List.countP_map,
          List.map_cons, List.sum_cons, ih, Function.comp_def]
  have branch (bit : Bool) :
      (independentChoices pools).countP
          (fun scores => decide (k + 1 ≤ (bit :: scores).countP id)) =
        if bit then validationCount pools k else validationCount pools (k + 1) := by
    cases bit <;> simp [validationCount]
  calc
    validationCount (pool :: pools) (k + 1) =
        (pool.map fun bit => (independentChoices pools).countP
          (fun scores => decide (k + 1 ≤ (bit :: scores).countP id))).sum := by
      unfold validationCount
      rw [expand]
    _ = (pool.map fun bit =>
        if bit then validationCount pools k else validationCount pools (k + 1)).sum := by
      simp only [branch]
    _ = pool.countP id * validationCount pools k +
        (pool.countP fun bit => !bit) * validationCount pools (k + 1) := by
      clear expand
      induction pool with
      | nil => simp
      | cons bit pool ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          rw [ih]
          cases bit <;> simp [Nat.add_mul] <;> omega

/-- An ensemble of equally sized pools with at most 'good' wins per pool has no larger tail
than the same number of pools each attaining 'good' wins. -/
theorem validationCount_le_reference (pools : List (List Bool)) (reference : List Bool)
    (sameSize : ∀ pool ∈ pools, pool.length = reference.length)
    (winsBound : ∀ pool ∈ pools, pool.countP id ≤ reference.countP id) (threshold : Nat) :
    validationCount pools threshold ≤
      validationCount (List.replicate pools.length reference) threshold := by
  induction pools generalizing threshold with
  | nil => exact Nat.le_refl _
  | cons pool pools ih =>
      have sizeHere := sameSize pool (List.mem_cons_self ..)
      have boundHere := winsBound pool (List.mem_cons_self ..)
      have sizeRest (p : List Bool) (h : p ∈ pools) :=
        sameSize p (List.mem_cons_of_mem _ h)
      have boundRest (p : List Bool) (h : p ∈ pools) :=
        winsBound p (List.mem_cons_of_mem _ h)
      cases threshold with
      | zero =>
          have repSize : ∀ p ∈ List.replicate (pools.length + 1) reference,
              (p : List Bool).length = reference.length := by
            intro p mem
            obtain rfl := List.eq_of_mem_replicate mem
            rfl
          simp only [validationCount, Nat.zero_le, decide_true, List.countP_true, List.length_cons]
          rw [independentChoices_length_uniform _ _ sameSize,
            independentChoices_length_uniform _ _ repSize, List.length_replicate]
          exact Nat.le_refl _
      | succ k =>
          simp only [List.length_cons, List.replicate_succ, validationCount_cons]
          refine Nat.le_trans (Nat.add_le_add
            (Nat.mul_le_mul_left _ (ih sizeRest boundRest k))
            (Nat.mul_le_mul_left _ (ih sizeRest boundRest (k + 1)))) ?_
          have tailOrder := validationCount_antitone (List.replicate pools.length reference)
            (Nat.le_succ k)
          obtain ⟨delta, rise⟩ := Nat.exists_eq_add_of_le tailOrder
          have complement (xs : List Bool) :
              xs.countP id + xs.countP (fun bit => !bit) = xs.length := by
            induction xs with
            | nil => rfl
            | cons bit xs ih =>
                cases bit <;> simp <;> omega
          rw [rise, Nat.mul_add, Nat.mul_add]
          have coefficients : pool.countP id + pool.countP (fun bit => !bit) =
              reference.countP id + reference.countP (fun bit => !bit) := by
            rw [complement, complement, sizeHere]
          have base (c : Nat) :
              pool.countP id * c + (pool.countP fun bit => !bit) * c =
                reference.countP id * c + (reference.countP fun bit => !bit) * c := by
            rw [← Nat.add_mul, ← Nat.add_mul, coefficients]
          have increase := Nat.mul_le_mul_right delta boundHere
          rw [Nat.add_right_comm _ (pool.countP id * delta),
            Nat.add_right_comm _ (reference.countP id * delta), base]
          exact Nat.add_le_add_left increase _

/-- The 32 equally weighted ideal scores for a fixed state and its actual raw test input. -/
def idealValidationPool {Atom State : Type} (regime : Regime) (head : Bool)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (state : State) (raw : RawInput Atom) : List Bool :=
  trainingPool.map fun e =>
    label head e.1 e.2 == predict state raw e.1 (disclose regime e.1 e.2)

/-- Each independent ideal test has the exact denominator and the stated ceiling. -/
theorem idealValidationPool_count {Atom State : Type} (regime : Regime) (head : Bool)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (state : State) (raw : RawInput Atom) :
    (idealValidationPool regime head predict state raw).length = 32 ∧
    (idealValidationPool regime head predict state raw).countP id ≤ budget regime := by
  have counts : (idealValidationPool regime head predict state raw).countP id =
      wins regime head (predict state raw) := by
    simp [idealValidationPool, trainingPool, Function.comp_def, wins, contextWins]
  exact ⟨by simp [idealValidationPool, trainingPool]; decide,
    counts ▸ wins_le_budget regime head (predict state raw)⟩

/-- A reference Bernoulli pool attaining the test-accuracy ceiling at every draw. -/
def referencePool (regime : Regime) : List Bool :=
  List.replicate (budget regime) true ++ List.replicate (32 - budget regime) false

/-- For any fixed genuinely trained state and fixed raw validation inputs, the ideal
threshold-event count is at most the binomial tail at the corresponding ceiling. -/
theorem idealValidation_le_binomial {Atom State : Type} (regime : Regime) (head : Bool)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (state : State) (raws : List (RawInput Atom)) (threshold : Nat) :
    validationCount (raws.map (idealValidationPool regime head predict state)) threshold ≤
      validationCount (List.replicate raws.length (referencePool regime)) threshold := by
  rw [← List.length_map (as := raws) (idealValidationPool regime head predict state)]
  apply validationCount_le_reference
  · intro pool member
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp member
    rw [(idealValidationPool_count regime head predict state raw).1]
    cases regime <;> decide
  · intro pool member
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp member
    have refCount : (referencePool regime).countP id = budget regime := by
      cases regime <;> decide
    rw [refCount]
    exact (idealValidationPool_count regime head predict state raw).2

/-- A validation draw has one genuine training transcript and four slots per fresh test row. -/
structure ValidationDraw (Atom : Type) (rows : Nat) where
  training : List (LabeledRow (RawInput Atom))
  context : Fin rows → Bool
  real : Fin (4 * rows) → Slot Atom
  fresh : Fin (4 * rows) → Slot Atom

/-- Replace a prefix of slots across the ordered validation batch. -/
def validationSlots {Atom : Type} {rows : Nat} (draw : ValidationDraw Atom rows)
    (boundary : Nat) : Fin (4 * rows) → Slot Atom :=
  fun i => ((draw.real i).1, if i.val < boundary then (draw.fresh i).2 else (draw.real i).2)

/-- Insert one hard-bit challenge at a slot of the validation batch. -/
def validationInsert {Atom : Type} {rows : Nat} (draw : ValidationDraw Atom rows)
    (i : Fin (4 * rows)) (challenge : Slot Atom) : Fin (4 * rows) → Slot Atom :=
  fun j => if j = i then challenge else validationSlots draw i.val j

/-- The two challenge answers give the adjacent validation hybrids exactly. -/
theorem validationInsert_pair {Atom : Type} {rows : Nat} (draw : ValidationDraw Atom rows)
    (i : Fin (4 * rows)) :
    validationInsert draw i (draw.real i) = validationSlots draw i.val ∧
    validationInsert draw i ((draw.real i).1, (draw.fresh i).2) = validationSlots draw (i.val + 1) := by
  constructor
  · funext j
    by_cases same : j = i
    · subst j
      simp [validationInsert, validationSlots]
    · simp [validationInsert, same]
  · funext j
    by_cases same : j = i
    · subst j
      simp [validationInsert, validationSlots]
    · have different : j.val ≠ i.val := fun equal => same (Fin.ext equal)
      have sameThreshold : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [validationInsert, validationSlots, same, sameThreshold]

/-- All validation predictions use one state trained on the unchanged real transcript. -/
def validationScores {Atom State : Type} {rows : Nat} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (draw : ValidationDraw Atom rows) (slots : Fin (4 * rows) → Slot Atom) : List Bool :=
  let state := train draw.training
  List.ofFn fun i : Fin rows =>
    testEvent regime head (draw.context i) draw.training (fun _ => state) predict
      (fun j => slots ⟨4 * i.val + j.val, by omega⟩)

/-- Count the validation batches whose threshold is met in the specified hybrid. -/
def batchAgreement {Atom State : Type} {rows : Nat} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (draws : List (ValidationDraw Atom rows)) (threshold boundary : Nat) : Nat :=
  draws.countP fun draw =>
    decide (threshold ≤ (validationScores regime head train predict draw
      (validationSlots draw boundary)).countP id)

/-- Count an above-threshold validation event with one inserted hard-bit challenge. -/
def batchChallenge {Atom State : Type} {rows : Nat} (regime : Regime) (head : Bool)
    (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (draws : List (ValidationDraw Atom rows)) (threshold : Nat) (i : Fin (4 * rows))
    (independent : Bool) : Nat :=
  draws.countP fun draw =>
    decide (threshold ≤ (validationScores regime head train predict draw
      (validationInsert draw i
        (if independent then ((draw.real i).1, (draw.fresh i).2) else draw.real i))).countP id)

/-- The full batch hybrid transfers the threshold-event bound at cost four bit tests per row. -/
theorem batchAgreement_transfer {Atom State : Type} {rows : Nat} (regime : Regime)
    (head : Bool) (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (draws : List (ValidationDraw Atom rows)) (threshold error : Nat)
    (each : ∀ i : Fin (4 * rows),
      batchChallenge regime head train predict draws threshold i false ≤
      batchChallenge regime head train predict draws threshold i true + error) :
    batchAgreement regime head train predict draws threshold 0 ≤
      batchAgreement regime head train predict draws threshold (4 * rows) + (4 * rows) * error := by
  let score := batchAgreement regime head train predict draws threshold
  have earlier (i : Fin (4 * rows)) :
      batchChallenge regime head train predict draws threshold i false = score i.val := by
    unfold batchChallenge score batchAgreement
    apply List.countP_congr
    intro draw _
    simp [(validationInsert_pair draw i).1]
  have later (i : Fin (4 * rows)) :
      batchChallenge regime head train predict draws threshold i true = score (i.val + 1) := by
    unfold batchChallenge score batchAgreement
    apply List.countP_congr
    intro draw _
    simp [(validationInsert_pair draw i).2]
  have telescope (k : Nat) (inRange : k ≤ 4 * rows) : score 0 ≤ score k + k * error := by
    induction k with
    | zero => simp
    | succ k ih =>
        let i : Fin (4 * rows) := ⟨k, by omega⟩
        have step := each i
        rw [earlier, later] at step
        have previous := ih (by omega)
        change score k ≤ score (k + 1) + error at step
        rw [Nat.succ_mul]
        omega
  exact telescope (4 * rows) (Nat.le_refl _)

/-- The fixed training and raw test slots to which independent validation coins are appended. -/
structure ValidationOuter (Atom : Type) (rows : Nat) where
  training : List (LabeledRow (RawInput Atom))
  real : Fin (4 * rows) → Slot Atom

/-- The raw input of one ordered validation row. -/
def validationRaw {Atom : Type} {rows : Nat} (outer : ValidationOuter Atom rows)
    (i : Fin rows) : RawInput Atom :=
  fun j => (outer.real ⟨4 * i.val + j.val, by omega⟩).1

/-- Enumerate all tuples of independent contexts and fresh four-bit words. -/
def uniformValidationWords : (rows : Nat) → List (Fin rows → Bool × Bits4)
  | 0 => [Fin.elim0]
  | rows + 1 => trainingPool.flatMap fun first =>
      (uniformValidationWords rows).map (Fin.cases first)

/-- The independent validation words have exactly 32 choices per row. -/
theorem uniformValidationWords_length (rows : Nat) :
    (uniformValidationWords rows).length = 32 ^ rows := by
  induction rows with
  | zero => rfl
  | succ rows ih =>
      have poolSize : trainingPool.length = 32 := by decide
      simp only [uniformValidationWords, List.length_flatMap, List.length_map, ih,
        List.map_const', List.sum_replicate_nat, poolSize, Nat.pow_succ]
      exact Nat.mul_comm _ _

/-- Row-by-row evaluation of a uniform validation tuple has the independent score law. -/
theorem uniformValidationWords_scores {rows : Nat}
    (eval : Fin rows → Bool × Bits4 → Bool) :
    (uniformValidationWords rows).map (fun coins => List.ofFn fun i => eval i (coins i)) =
      independentChoices (List.ofFn fun i => trainingPool.map (eval i)) := by
  induction rows with
  | zero => rfl
  | succ rows ih =>
      simp only [uniformValidationWords, List.ofFn_succ, independentChoices,
        List.map_flatMap, List.flatMap_map, List.map_map]
      apply congrArg (fun f => trainingPool.flatMap f)
      funext first
      have tail := ih (fun i => eval i.succ)
      have prepend := congrArg (List.map (eval 0 first :: ·)) tail
      simpa only [List.map_map, Function.comp_def, Fin.cases_zero, Fin.cases_succ] using prepend

/-- Independent fresh bits modify no ciphertexts or training examples. -/
def validationDraw {Atom : Type} {rows : Nat} (outer : ValidationOuter Atom rows)
    (coins : Fin rows → Bool × Bits4) : ValidationDraw Atom rows where
  training := outer.training
  context i := (coins i).1
  real := outer.real
  fresh i :=
    ((outer.real i).1, bitAt (coins ⟨i.val / 4, by omega⟩).2 ⟨i.val % 4, by omega⟩)

/-- Build the common batch ensemble from genuine outer data and independent test coins. -/
def validationTrials {Atom : Type} {rows : Nat}
    (outers : List (ValidationOuter Atom rows)) : List (ValidationDraw Atom rows) :=
  outers.flatMap fun outer => (uniformValidationWords rows).map (validationDraw outer)

/-- The same denominator is used for the real, independent, and challenge counts. -/
theorem validationTrials_length {Atom : Type} {rows : Nat}
    (outers : List (ValidationOuter Atom rows)) :
    (validationTrials outers).length = outers.length * 32 ^ rows := by
  induction outers with
  | nil => simp [validationTrials]
  | cons outer outers ih =>
      change
        (((uniformValidationWords rows).map (validationDraw outer)) ++ validationTrials outers).length
          = (outers.length + 1) * 32 ^ rows
      rw [List.length_append, List.length_map, uniformValidationWords_length, ih,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The final hybrid leaves the training state and every raw test input in place. -/
theorem validationDraw_final_scores {Atom State : Type} {rows : Nat} (regime : Regime)
    (head : Bool) (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (outer : ValidationOuter Atom rows) (coins : Fin rows → Bool × Bits4) :
    validationScores regime head train predict (validationDraw outer coins)
      (validationSlots (validationDraw outer coins) (4 * rows)) =
    List.ofFn fun i : Fin rows =>
      label head (coins i).1 (coins i).2 ==
        predict (train outer.training) (validationRaw outer i) (coins i).1
          (disclose regime (coins i).1 (coins i).2) := by
  have final : validationSlots (validationDraw outer coins) (4 * rows) =
      (validationDraw outer coins).fresh := by
    funext i
    simp [validationSlots, validationDraw, i.isLt]
  rw [final]
  unfold validationScores
  apply congrArg List.ofFn
  funext i
  have slots : (fun j : Fin 4 =>
      (validationDraw outer coins).fresh ⟨4 * i.val + j.val, by omega⟩) =
      (fun j => (validationRaw outer i j, bitAt (coins i).2 j)) := by
    funext j
    have quotient : (⟨(4 * i.val + j.val) / 4, by omega⟩ : Fin rows) = i := by
      apply Fin.ext
      change (4 * i.val + j.val) / 4 = i.val
      have bound := j.isLt
      omega
    have remainder : (⟨(4 * i.val + j.val) % 4, by omega⟩ : Fin 4) = j := by
      apply Fin.ext
      change (4 * i.val + j.val) % 4 = j.val
      have bound := j.isLt
      omega
    change ((outer.real ⟨4 * i.val + j.val, by omega⟩).1,
      bitAt (coins ⟨(4 * i.val + j.val) / 4, by omega⟩).2
        ⟨(4 * i.val + j.val) % 4, by omega⟩) = _
    rw [quotient, remainder]
    rfl
  have word (bits : Bits4) : slotBits (fun j => (validationRaw outer i j, bitAt bits j)) = bits := by
    cases bits
    rfl
  change testEvent regime head (coins i).1 outer.training
    (fun _ => train outer.training) predict _ = _
  rw [slots]
  simp only [testEvent, word]

/-- The ideal validation-event count is at most the ceiling's binomial tail per outer draw. -/
theorem batchAgreement_ideal_bound {Atom State : Type} {rows : Nat} (regime : Regime)
    (head : Bool) (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (outers : List (ValidationOuter Atom rows)) (threshold : Nat) :
    batchAgreement regime head train predict (validationTrials outers) threshold (4 * rows) ≤
      outers.length * validationCount (List.replicate rows (referencePool regime)) threshold := by
  have localBound (outer : ValidationOuter Atom rows) :
      batchAgreement regime head train predict
        ((uniformValidationWords rows).map (validationDraw outer)) threshold (4 * rows) ≤
      validationCount (List.replicate rows (referencePool regime)) threshold := by
    let eval (i : Fin rows) (e : Bool × Bits4) :=
      label head e.1 e.2 == predict (train outer.training) (validationRaw outer i) e.1
        (disclose regime e.1 e.2)
    have law := uniformValidationWords_scores eval
    have pools := idealValidation_le_binomial regime head predict (train outer.training)
      (List.ofFn (validationRaw outer)) threshold
    simp only [List.map_ofFn, List.length_ofFn] at pools
    have samePools :
        (List.ofFn fun i => trainingPool.map (eval i)) =
          (List.ofFn fun i => idealValidationPool regime head predict (train outer.training)
            (validationRaw outer i)) := rfl
    rw [samePools] at law
    have marked := congrArg (List.countP fun scores => decide (threshold ≤ scores.countP id)) law
    have bridge : batchAgreement regime head train predict
        ((uniformValidationWords rows).map (validationDraw outer)) threshold (4 * rows) =
        validationCount (List.ofFn fun i => idealValidationPool regime head predict
          (train outer.training) (validationRaw outer i)) threshold := by
      simpa only [batchAgreement, List.countP_map, Function.comp_def, validationDraw_final_scores,
        validationCount, eval] using marked
    rw [bridge]
    exact pools
  induction outers with
  | nil => simp [batchAgreement, validationTrials]
  | cons outer outers ih =>
      change batchAgreement regime head train predict
        (((uniformValidationWords rows).map (validationDraw outer)) ++ validationTrials outers)
          threshold (4 * rows) ≤ (outers.length + 1) * _
      unfold batchAgreement at *
      rw [List.countP_append]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm] using Nat.add_le_add (localBound outer) ih

/-- An above-ceiling validation score with genuine training is bounded by the ideal binomial
tail plus one hard-bit error for each of the four coordinates of each validation row. -/
theorem matched_validation_bound {Atom State : Type} {rows : Nat} (regime : Regime)
    (head : Bool) (train : List (LabeledRow (RawInput Atom)) → State)
    (predict : State → RawInput Atom → Bool → Observation → Bool)
    (outers : List (ValidationOuter Atom rows)) (threshold error : Nat)
    (each : ∀ i : Fin (4 * rows),
      batchChallenge regime head train predict (validationTrials outers) threshold i false ≤
      batchChallenge regime head train predict (validationTrials outers) threshold i true + error) :
    batchAgreement regime head train predict (validationTrials outers) threshold 0 ≤
      outers.length * validationCount (List.replicate rows (referencePool regime)) threshold
        + (4 * rows) * error := by
  exact Nat.le_trans (batchAgreement_transfer regime head train predict _ threshold error each)
    (Nat.add_le_add_right (batchAgreement_ideal_bound regime head train predict outers threshold) _)

end
end QuantumMachineLearning.AlignedDiscreteLogLearning
