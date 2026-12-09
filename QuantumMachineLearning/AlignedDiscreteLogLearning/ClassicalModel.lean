module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.Hardness
public import Qatlib.Concepts.ClassicalTape.FairCoinTape

/-!

# Uniform randomized polynomial-time Boolean tape algorithms

One fixed pair of transition tables handles every Boolean input string.  The
machine reads independent fair coins and has a common explicit polynomial
budget on every coin path.  Its Boolean output law is the pushforward of the
uniform finite coin law.  This supplies execution semantics for the later
learning reduction; it does not yet supply canonical encodings of the group
family and learning transcripts, nor a Blum--Micali proof.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ClassicalTape.FairCoinTape
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The explicit integer polynomial `c*n^k+c` used as a tape-machine budget. -/
def tapePolyBudget (c k n : ℕ) : ℕ := c * n ^ k + c

/-- A uniform randomized Boolean tape algorithm with a proved common polynomial budget.
The two transition tables are selected by successive independent fair coins. -/
structure UniformRandomizedTape where
  states : ℕ
  machine : Bool → Turing.TM0.Machine (Option Bool) (Fin (states + 1))
  accept : Fin (states + 1) → Bool
  c : ℕ
  k : ℕ
  synchronized : ∀ ql γ, (machine false ql γ = none) ↔ (machine true ql γ = none)
  all_halt : ∀ (input : List Bool) (coins : Fin (tapePolyBudget c k input.length) → Bool),
    (coinTapeRun machine accept (input.map some) (List.ofFn coins)).1 ≠ none

namespace UniformRandomizedTape

/-- The polynomial coin and transition budget at an actual input string. -/
def budget (A : UniformRandomizedTape) (input : List Bool) : ℕ :=
  tapePolyBudget A.c A.k input.length

/-- Execute the algorithm on one full finite coin string. -/
def run (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) : Option Bool × ℕ :=
  coinTapeRun A.machine A.accept (input.map some) (List.ofFn coins)

/-- Complementing acceptance complements every returned bit without changing coin consumption. -/
theorem coinTapeRunAux_complement {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Bool → Turing.TM0.Machine Γ Λ) (accept : Λ → Bool) :
    ∀ (coins : List Bool) (cfg : Turing.TM0.Cfg Γ Λ),
      coinTapeRunAux M (fun q => !accept q) coins cfg =
        Prod.map (Option.map (fun b : Bool => !b)) id
          (coinTapeRunAux M accept coins cfg) := by
  intro coins
  induction coins with
  | nil =>
      intro cfg
      simp only [coinTapeRunAux]
      split <;> simp
  | cons c cs ih =>
      intro cfg
      by_cases hc : coinHalt M cfg = true
      · simp [coinTapeRunAux, hc]
      · cases hs : Turing.TM0.step (M c) cfg with
        | none => simp [coinTapeRunAux, hc, hs]
        | some cfg' => simp [coinTapeRunAux, hc, hs, Prod.map, ih]

/-- Complementing acceptance on a full input preserves the execution and flips its decision. -/
theorem coinTapeRun_complement {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Bool → Turing.TM0.Machine Γ Λ) (accept : Λ → Bool)
    (input : List Γ) (coins : List Bool) :
    coinTapeRun M (fun q => !accept q) input coins =
      Prod.map (Option.map (fun b : Bool => !b)) id
        (coinTapeRun M accept input coins) := by
  exact coinTapeRunAux_complement M accept coins (Turing.TM0.init input)

/-- The Boolean output, with an unreachable `none` fallback for totalization. -/
def decision (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) : Bool :=
  (A.run input coins).1.getD false

/-- Every budgeted execution returns a decision. -/
theorem run_isSome (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) : (A.run input coins).1 ≠ none := by
  exact A.all_halt input coins

/-- The unreachable fallback does not change the result of a budgeted execution. -/
theorem decision_eq_run_iff (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) (b : Bool) :
    A.decision input coins = b ↔ (A.run input coins).1 = some b := by
  have h := A.run_isSome input coins
  cases hr : (A.run input coins).1 with
  | none => exact (h hr).elim
  | some a => simp [decision, hr]

/-- The execution consumes at most the explicitly bounded number of coins. -/
theorem run_reads_le_budget (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) : (A.run input coins).2 ≤ A.budget input := by
  calc
    (A.run input coins).2 ≤ (List.ofFn coins).length :=
      coinTapeRunAux_snd_le A.machine A.accept (List.ofFn coins)
        (Turing.TM0.init (input.map some))
    _ = A.budget input := by simp

/-- Successful transition steps are bounded by the same polynomial budget. -/
theorem transitionCount_le_budget (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) :
    coinTapeTransitionCount A.machine (input.map some) (List.ofFn coins) ≤ A.budget input := by
  calc
    coinTapeTransitionCount A.machine (input.map some) (List.ofFn coins) ≤
        (A.run input coins).2 := by
      simpa only [run, coinTapeRun] using
        (coinTapeTransitionCount_le_reads A.machine A.accept (input.map some) (List.ofFn coins))
    _ ≤ A.budget input := A.run_reads_le_budget input coins

/-- The exact output law obtained from independent uniform budgeted coin strings. -/
def outcomeLaw (A : UniformRandomizedTape) (input : List Bool) : FinDist Bool :=
  pushforward (independentBlock fairBit (A.budget input)) (A.decision input)

/-- Output probabilities are probabilities of the corresponding finite coin event. -/
theorem outcomeLaw_event (A : UniformRandomizedTape) (input : List Bool)
    (E : Bool → Prop) [DecidablePred E] :
    eventMass (A.outcomeLaw input) E =
      eventMass (independentBlock fairBit (A.budget input))
        (fun coins => E (A.decision input coins)) := by
  exact eventMass_pushforward _ _ _

/-- The same uniform polynomial-time machine with its Boolean acceptance table complemented. -/
def complement (A : UniformRandomizedTape) : UniformRandomizedTape where
  states := A.states
  machine := A.machine
  accept := fun q => !A.accept q
  c := A.c
  k := A.k
  synchronized := A.synchronized
  all_halt := by
    intro input coins
    rw [coinTapeRun_complement]
    have h := A.all_halt input coins
    cases hr : (coinTapeRun A.machine A.accept (input.map some) (List.ofFn coins)).1 with
    | none => exact (h hr).elim
    | some b => simp [hr]

/-- Complementing a uniform machine flips its actual decision on every coin string. -/
theorem complement_decision (A : UniformRandomizedTape) (input : List Bool)
    (coins : Fin (A.budget input) → Bool) :
    (A.complement).decision input coins = !A.decision input coins := by
  apply ((A.complement).decision_eq_run_iff input coins _).mpr
  change (coinTapeRun A.machine (fun q => !A.accept q)
    (input.map some) (List.ofFn coins)).1 = some (!A.decision input coins)
  rw [coinTapeRun_complement]
  have h := (A.decision_eq_run_iff input coins (A.decision input coins)).mp rfl
  change (coinTapeRun A.machine A.accept (input.map some) (List.ofFn coins)).1 =
    some (A.decision input coins) at h
  simp [h]

/-- Complementing a uniform machine also complements its output-event law. -/
theorem complement_outcomeLaw_event (A : UniformRandomizedTape) (input : List Bool) (target : Bool) :
    eventMass (A.complement.outcomeLaw input) (fun output => output = target) =
      eventMass (A.outcomeLaw input) (fun output => (!output) = target) := by
  rw [outcomeLaw_event, outcomeLaw_event]
  apply eventMass_congr
  intro coins
  have hdecision : A.complement.decision input coins = !A.decision input coins :=
    complement_decision A input coins
  rw [hdecision]

/-- Use a coin string whose length is certified to equal the machine's input-dependent budget. -/
def decisionWithBudget (A : UniformRandomizedTape) (input : List Bool) {m : ℕ}
    (hm : A.budget input = m) (coins : Fin m → Bool) : Bool :=
  A.decision input (coins ∘ Fin.cast hm)

/-- Complementing a machine flips its decision after any certified budget cast. -/
theorem complement_decisionWithBudget (A : UniformRandomizedTape) (input : List Bool) {m : ℕ}
    (hm : A.budget input = m) (hm' : A.complement.budget input = m) (coins : Fin m → Bool) :
    A.complement.decisionWithBudget input hm' coins = !A.decisionWithBudget input hm coins := by
  exact complement_decision A input (coins ∘ Fin.cast hm)

/-- The uniform algorithm that halts immediately and returns a fixed Boolean value. -/
def constant (b : Bool) : UniformRandomizedTape where
  states := 0
  machine := fun _ _ _ => none
  accept := fun _ => b
  c := 0
  k := 0
  synchronized := by intros; rfl
  all_halt := by
    intro input coins
    have hlen : (List.ofFn coins).length = tapePolyBudget 0 0 input.length :=
      List.length_ofFn
    have hzero : tapePolyBudget 0 0 input.length = 0 := by simp [tapePolyBudget]
    have h : (List.ofFn coins : List Bool) = [] :=
      List.eq_nil_of_length_eq_zero (hlen.trans hzero)
    rw [h]
    simp [coinTapeRun, coinTapeRunAux, coinHalt]

/-- The constant algorithm computes its specified value on every coin string. -/
theorem constant_decision (b : Bool) (input : List Bool)
    (coins : Fin ((constant b).budget input) → Bool) : (constant b).decision input coins = b := by
  have hlen : (List.ofFn coins).length = (constant b).budget input := List.length_ofFn
  have hzero : (constant b).budget input = 0 := by simp [constant, budget, tapePolyBudget]
  have h : (List.ofFn coins : List Bool) = [] :=
    List.eq_nil_of_length_eq_zero (hlen.trans hzero)
  unfold decision run
  rw [h]
  simp [constant, coinTapeRun, coinTapeRunAux, coinHalt]

/-- The constant algorithm's own output value has probability one. -/
theorem constant_outcomeLaw_event (b : Bool) (input : List Bool) :
    eventMass ((constant b).outcomeLaw input) (fun output => output = b) = 1 := by
  rw [outcomeLaw_event]
  simp only [constant_decision]
  simpa [eventMass] using (independentBlock fairBit ((constant b).budget input)).sum_one

end UniformRandomizedTape
end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
