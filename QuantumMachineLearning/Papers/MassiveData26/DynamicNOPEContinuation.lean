module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEBlackboard
public import Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

/-!

# Optimal continuations of a blackboard protocol

Use the unnormalized mass of each player's compatibility set to define the
continuation value in E.4.4. At the player's own turn, the real next message
partitions this mass. At every other turn, the continuation chooses a message
as a function of the public prefix. The recurrence gives an actual policy
attaining the value, with the final guess determined by the signed label mass.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (expect_sum expect_const_mul)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace BlackboardProtocol

variable {L : ℕ} {X Message : Type} (π : BlackboardProtocol L X Message)

/-- A message written by the designated player fixes the corresponding local reply. -/
theorem compatible_next_self (n : ℕ) (board : List Message) (msg : Message) (x : X) :
    π.compatible (n + 1) (msg :: board) (π.speaker n) x ↔
      π.compatible n board (π.speaker n) x ∧ π.send n board x = msg := by
  simp only [compatible, true_implies]

/-- A message written by another player leaves this player's compatibility set unchanged. -/
theorem compatible_next_other (n : ℕ) (board : List Message) (msg : Message) (player : Fin L)
    (h : π.speaker n ≠ player) (x : X) :
    π.compatible (n + 1) (msg :: board) player x ↔ π.compatible n board player x := by
  simp [compatible, h]

/-- Partition a finite expectation by the actual value of one message. -/
theorem expect_partition_message {Y : Type} [Fintype Y] [DecidableEq Y] [Fintype Message]
    (p : FinDist Y) (accept : Y → Prop) [DecidablePred accept] (reply : Y → Message) (payoff : Message → Y → ℝ) :
    p.expect (fun x => if accept x then payoff (reply x) x else 0) =
      ∑ msg, p.expect (fun x => if accept x ∧ reply x = msg then payoff msg x else 0) := by
  rw [← expect_sum]
  apply congrArg p.expect
  funext x
  by_cases h : accept x
  · simp only [h, true_and, ite_true]
    rw [Finset.sum_eq_single (reply x)]
    · rw [ite_eq_left rfl]
    · intro msg _ hne
      exact ite_eq_right hne.symm
    · exact fun hfalse => (hfalse (Finset.mem_univ _)).elim
  · simp [h]

variable [Fintype X]

/-- Signed mass of the surviving labels for one player's private input. -/
def signedLabelMass (p : FinDist X) (label : X → Bool) (player : Fin L)
    (n : ℕ) (board : List Message) : ℝ :=
  p.expect (fun x => if π.compatible n board player x then xorBitSign (label x) else 0)

variable [Fintype Message] [Nonempty Message]

/-- Maximum signed correlation obtainable by the designated player from a public
prefix, weighted by that player's compatibility mass. -/
def continuationValue (p : FinDist X) (label : X → Bool) (player : Fin L) :
    ℕ → ℕ → List Message → ℝ
  | 0, n, board => |π.signedLabelMass p label player n board|
  | r + 1, n, board =>
    if π.speaker n = player then
      ∑ msg, continuationValue p label player r (n + 1) (msg :: board)
    else
      Finset.univ.sup' Finset.univ_nonempty
        (fun msg => continuationValue p label player r (n + 1) (msg :: board))

/-- Continuation values are nonnegative, including at zero-mass prefixes. -/
theorem continuationValue_nonneg (p : FinDist X) (label : X → Bool) (player : Fin L)
    (r n : ℕ) (board : List Message) : 0 ≤ π.continuationValue p label player r n board := by
  induction r generalizing n board with
  | zero => exact abs_nonneg _
  | succ r ih =>
    rw [continuationValue]
    split
    · exact Finset.sum_nonneg (fun msg _ => ih (n + 1) (msg :: board))
    · let msg : Message := Classical.arbitrary Message
      exact (ih (n + 1) (msg :: board)).trans (Finset.le_sup' (fun m : Message =>
        π.continuationValue p label player r (n + 1) (m :: board)) (Finset.mem_univ msg))

/-- When another player writes, each possible continuation value is bounded
by the value before the message. This is the mass-weighted form of Eq. (524). -/
theorem continuationValue_next_other (p : FinDist X) (label : X → Bool) (player : Fin L)
    (r n : ℕ) (board : List Message) (msg : Message) (h : π.speaker n ≠ player) :
    π.continuationValue p label player r (n + 1) (msg :: board) ≤
      π.continuationValue p label player (r + 1) n board := by
  rw [continuationValue, ite_eq_right h]
  exact Finset.le_sup' (fun m : Message => π.continuationValue p label player r
    (n + 1) (m :: board)) (Finset.mem_univ msg)

/-- Choose a maximizing public message on a turn not owned by the designated player.
The first counter is the number of turns remaining after this message. -/
def optimalOtherMessage (p : FinDist X) (label : X → Bool) (player : Fin L)
    (r n : ℕ) (board : List Message) : Message :=
  Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun msg =>
    π.continuationValue p label player r (n + 1) (msg :: board)))

/-- At termination, choose the more likely label in the current compatibility set. -/
def optimalGuess (p : FinDist X) (label : X → Bool) (player : Fin L)
    (n : ℕ) (board : List Message) : Bool :=
  decide (π.signedLabelMass p label player n board < 0)

/-- Run an adaptive continuation on one private input, with a prescribed
public-message policy for all other players. -/
def soloBoard (player : Fin L) (other : ℕ → ℕ → List Message → Message) (x : X) :
    ℕ → ℕ → List Message → List Message
  | 0, _, board => board
  | r + 1, n, board =>
    let msg := if π.speaker n = player then π.send n board x else other r n board
    soloBoard player other x r (n + 1) (msg :: board)

omit [Fintype Message] [Nonempty Message] in
private theorem optimalGuess_sign_mul (p : FinDist X) (label : X → Bool) (player : Fin L)
    (n : ℕ) (board : List Message) :
    xorBitSign (π.optimalGuess p label player n board) * π.signedLabelMass p label player n board =
      |π.signedLabelMass p label player n board| := by
  by_cases h : π.signedLabelMass p label player n board < 0
  · simp [optimalGuess, xorBitSign, h, abs_of_neg h]
  · simp [optimalGuess, xorBitSign, h, abs_of_nonneg (le_of_not_gt h)]

variable [DecidableEq X]

/-- The optimal continuation is attained by actual adaptive messages and an actual
final guess. The theorem also applies to impossible prefixes, whose weight is zero. -/
theorem optimalContinuation_attains (p : FinDist X) (label : X → Bool) (player : Fin L)
    (r n : ℕ) (board : List Message) :
    p.expect (fun x => if π.compatible n board player x then
      xorBitSign (π.optimalGuess p label player (n + r)
        (π.soloBoard player (π.optimalOtherMessage p label player) x r n board)) *
        xorBitSign (label x) else 0) =
      π.continuationValue p label player r n board := by
  induction r generalizing n board with
  | zero =>
    simp only [Nat.add_zero, soloBoard, continuationValue]
    rw [← optimalGuess_sign_mul π p label player n board, signedLabelMass, ← expect_const_mul]
    apply congrArg p.expect
    funext x
    split <;> simp_all
  | succ r ih =>
    have ht : n + (r + 1) = n + 1 + r := by omega
    rw [ht, continuationValue]
    by_cases hs : π.speaker n = player
    · simp only [soloBoard, hs, ite_true]
      rw [expect_partition_message p (fun x => π.compatible n board player x) (π.send n board)
        (fun msg x => xorBitSign (π.optimalGuess p label player (n + 1 + r)
          (π.soloBoard player (π.optimalOtherMessage p label player) x r (n + 1) (msg :: board))) *
          xorBitSign (label x))]
      apply Finset.sum_congr rfl
      intro msg _
      simpa only [← hs, π.compatible_next_self] using ih (n + 1) (msg :: board)
    · simp only [soloBoard, hs, ite_false]
      let msg := π.optimalOtherMessage p label player r n board
      have hm : Finset.univ.sup' Finset.univ_nonempty
          (fun m => π.continuationValue p label player r (n + 1) (m :: board)) =
          π.continuationValue p label player r (n + 1) (msg :: board) :=
        (Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun m => π.continuationValue p label player r (n + 1) (m :: board)))).2
      rw [hm]
      simpa only [π.compatible_next_other n board msg player hs] using ih (n + 1) (msg :: board)

end BlackboardProtocol
end
end
end QuantumMachineLearning.Papers.MassiveData26
