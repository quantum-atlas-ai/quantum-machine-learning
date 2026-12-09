module

public import QuantumMachineLearning.Papers.MassiveData26.NoisyEncoding
public import Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
public import Qatlib.Papers.Forrelation14.MainResults.ForrelationModel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!

# NOPE, finite data laws, and nonuniform classical learning machines

This is the source model for Task E.1 and Appendix E.2 of
arXiv:2604.07639v2.  An oracle promise is represented by a finite subtype.
The data law draws a uniform valid noisy encoding, independent uniform
addresses, and independent fair situation bits for each length-`T` block.
A randomized machine is a finite mixture of time-inhomogeneous branching
programs, so its sample complexity `M` and space `S` have the same meaning as
in the paper.  No hardness conclusion is assumed by these definitions.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Papers.Forrelation14.MainResults.Model
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The uniform finite law on a nonempty type. -/
def uniformLaw (α : Type) [Fintype α] [Nonempty α] : FinDist α where
  prob _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne')

/-- A NOPE task with a partial Boolean oracle property and a noisy encoding. -/
structure NOPE (N T b : ℕ) where
  Npos : 0 < N
  Tpos : 0 < T
  bpos : 0 < b
  promise : Set (Fin N → Bool)
  property : (Fin N → Bool) → Bool
  encoding : BitString b → BitString b → Bool
  encoding_nonempty : ∀ o : Fin N → Bool, ∃ Y : Bool → Fin N → BitString b,
    ∀ x, encoding (Y false x) (Y true x) = o x

namespace NOPE

variable {N T b : ℕ} (task : NOPE N T b)

/-- The finite subtype of oracles satisfying the task promise. -/
abbrev Oracle := {o : Fin N → Bool // o ∈ task.promise}

/-- Two length-`b` encodings, one for each binary situation. -/
abbrev EncodingPair (_task : NOPE N T b) := Bool → Fin N → BitString b

/-- Whether a pair encodes exactly the given oracle table. -/
def Encodes (Y : task.EncodingPair) (o : Fin N → Bool) : Prop :=
  ∀ x, task.encoding (Y false x) (Y true x) = o x

/-- The finite fiber of valid encodings of one promised oracle. -/
abbrev EncodingFiber (o : task.Oracle) := {Y : task.EncodingPair // task.Encodes Y o.val}

instance encodingFiberNonempty (o : task.Oracle) : Nonempty (task.EncodingFiber o) := by
  obtain ⟨Y, hY⟩ := task.encoding_nonempty o.val
  exact ⟨⟨Y, hY⟩⟩

/-- One NOPE input record `(x,y,α)`. -/
abbrev Sample (_task : NOPE N T b) := Fin N × BitString b × Bool

/-- Generate one record from an encoding, situation, and uniformly chosen address. -/
def sample (Y : task.EncodingPair) (situation : Bool) (x : Fin N) : task.Sample :=
  (x, Y situation x, situation)

/-- Situation bits that stay constant within each length-`T` block. -/
abbrev BlockSituation (_task : NOPE N T b) (M : ℕ) :=
  {α : Fin M → Bool // ∀ i j, i.val / T = j.val / T → α i = α j}

instance blockSituationNonempty (M : ℕ) : Nonempty (task.BlockSituation M) := by
  exact ⟨⟨fun _ => false, fun _ _ _ => rfl⟩⟩

instance encodingFiberFintype (o : task.Oracle) : Fintype (task.EncodingFiber o) := by
  classical
  infer_instance

instance blockSituationFintype (M : ℕ) : Fintype (task.BlockSituation M) := by
  classical
  infer_instance

/-- All randomness in a finite NOPE data draw. -/
structure SampledData (o : task.Oracle) (M : ℕ) where
  encoding : task.EncodingFiber o
  address : Fin M → Fin N
  situation : task.BlockSituation M
  deriving Fintype

instance sampledDataNonempty (o : task.Oracle) (M : ℕ) : Nonempty (task.SampledData o M) := by
  exact ⟨{
    encoding := Classical.choice (task.encodingFiberNonempty o)
    address := fun _ => ⟨0, task.Npos⟩
    situation := Classical.choice (task.blockSituationNonempty M)
  }⟩

/-- Convert all random choices to the sequence of records seen by the learner. -/
def transcript {o : task.Oracle} {M : ℕ} (draw : task.SampledData o M) : Fin M → task.Sample :=
  fun i => task.sample draw.encoding.val (draw.situation.val i) (draw.address i)

/-- The exact finite law of the random choices in the NOPE data-generation process. -/
def dataLaw (o : task.Oracle) (M : ℕ) : FinDist (task.SampledData o M) :=
  uniformLaw _

/-- A deterministic `M`-layer branching program with at most `2^S` states per layer. -/
structure Machine (M S : ℕ) where
  initial : Fin (2 ^ S)
  next : Fin M → Fin (2 ^ S) → task.Sample → Fin (2 ^ S)
  answer : Fin (2 ^ S) → Bool

/-- The final state reached by a deterministic branching program. -/
def Machine.finalState {M S : ℕ} (machine : task.Machine M S)
    (inputs : Fin M → task.Sample) : Fin (2 ^ S) :=
  (List.finRange M).foldl (fun state i => machine.next i state (inputs i)) machine.initial

/-- The Boolean output after reading the complete sample sequence. -/
def Machine.predict {M S : ℕ} (machine : task.Machine M S)
    (inputs : Fin M → task.Sample) : Bool :=
  machine.answer (Machine.finalState task machine inputs)

/-- A finite randomized mixture of deterministic branching programs. -/
structure RandomizedMachine (M S r : ℕ) where
  weight : Fin r → ℝ
  weight_nonneg : ∀ seed, 0 ≤ weight seed
  weight_sum : ∑ seed, weight seed = 1
  machine : Fin r → task.Machine M S

/-- The success probability of a randomized machine on one fixed data sequence. -/
def RandomizedMachine.success {M S r : ℕ} (learner : task.RandomizedMachine M S r)
    (target : Bool) (inputs : Fin M → task.Sample) : ℝ :=
  ∑ seed, learner.weight seed *
    (if Machine.predict task (learner.machine seed) inputs = target then (1 : ℝ) else 0)

/-- The NOPE success probability, including encodings, data, situations, and learner coins. -/
def successProbability {M S r : ℕ} (learner : task.RandomizedMachine M S r)
    (o : task.Oracle) : ℝ :=
  (task.dataLaw o M).expect (fun draw =>
    RandomizedMachine.success task learner (task.property o.val) (task.transcript draw))

/-- Solving NOPE with at least the prescribed success probability on every promised oracle. -/
def SolvesWithSuccess {M S r : ℕ} (learner : task.RandomizedMachine M S r)
    (success : ℝ) : Prop :=
  ∀ o : task.Oracle, success ≤ NOPE.successProbability task learner o

/-- A randomized query algorithm solves the partial property with error at most `δ`. -/
def QuerySolvesWithError {q r : ℕ} (algorithm : RandDecisionTree (Fin N) r q)
    (δ : ℝ) : Prop :=
  ∀ o : task.Oracle, 1 - δ ≤ algorithm.correctProb task.property o.val

/-- `Q` lower-bounds the `δ`-error randomized query complexity on the promise. -/
def RandomizedQueryLowerBound (Q : ℕ) (δ : ℝ) : Prop :=
  ∀ {q r : ℕ} (algorithm : RandDecisionTree (Fin N) r q),
    task.QuerySolvesWithError algorithm δ → Q ≤ q

end NOPE

end
end
end QuantumMachineLearning.Papers.MassiveData26
