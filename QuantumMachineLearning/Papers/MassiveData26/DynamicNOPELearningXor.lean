module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEContinuationStream
public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEXor

/-!

# Learning XOR bounds for dynamic NOPE

The single-copy hypothesis is evaluated on the same labelled law used to build
the ordered and random streams. At the empty board the optimal continuation
runs as a genuine one-pass learner with the prescribed message-tape width.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N b A L S : ℕ} (task : NOPE N N b)

/-- Accuracy bound for a deterministic one-copy learner of the given width.
Applying it to every fixed tape gives the same bound for randomized learners. -/
def SingleCopyHard (p : Bool → FinDist task.Oracle) (A W : ℕ) (δ : ℝ) : Prop :=
  ∀ learner : StreamingBranchingProgram task.Sample (A * N) W,
    (task.dynamicCopyLaw p A).expect (fun z => if learner.predict z.2 = z.1 then 1 else 0) ≤
      1 / 2 + δ

private theorem soloBoard_label_eq (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (input : Fin (A * N) → task.Sample) (γ : Bool) (r n : ℕ) (board : List (BitString S)) :
    (task.orderedBlackboard hL learner).soloBoard player other (γ, input) r n board =
      (task.orderedBlackboard hL learner).soloBoard player other (false, input) r n board := by
  induction r generalizing n board with
  | zero => rfl
  | succ r ih =>
    simp only [BlackboardProtocol.soloBoard]
    exact ih (n + 1) _

/-- Every prescribed solo policy and final guess is bounded by one-copy
hardness, using the actual fixed-width continuation compiler. -/
theorem compiledSoloCorrelation_le (hL : 0 < L) (p : Bool → FinDist task.Oracle) (δ : ℝ)
    (hard : task.SingleCopyHard p A ((A * L) * S) δ)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S) (player : Fin L)
    (other : ℕ → ℕ → List (BitString S) → BitString S) (guess : List (BitString S) → Bool) :
    (task.dynamicCopyLaw p A).expect (fun x =>
      xorBitSign (guess ((task.orderedBlackboard hL learner).soloBoard player other x (A * L) 0 [])) *
        xorBitSign x.1) ≤ 2 * δ := by
  let μ := task.dynamicCopyLaw p A
  let π := task.orderedBlackboard hL learner
  let single := task.compileSoloContinuation learner player other guess
  have hsuccess := hard single
  rw [BlackboardProtocol.success_eq_signCorrelation] at hsuccess
  have hval :
      μ.expect (fun x => xorBitSign (single.predict x.2) * xorBitSign x.1) =
        μ.expect (fun x => xorBitSign (guess (π.soloBoard player other x (A * L) 0 [])) * xorBitSign x.1) := by
    apply congrArg μ.expect
    funext x
    rcases x with ⟨γ, input⟩
    simp only [single, task.compileSoloContinuation_predict hL learner player other guess input]
    simp only [π]
    rw [soloBoard_label_eq task hL learner player other input γ (A * L) 0 []]
  linarith only [hsuccess, hval]

/-- The empty-board instance of E.32, used for E.31. The maximizing policy and
guess compile into a single-copy stream learner of width `T₁*L*S`. -/
theorem emptyContinuationValue_le (hL : 0 < L) (p : Bool → FinDist task.Oracle) (δ : ℝ)
    (hard : task.SingleCopyHard p A ((A * L) * S) δ)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S) (player : Fin L) :
    (task.orderedBlackboard hL learner).continuationValue (task.dynamicCopyLaw p A)
      Prod.fst player (A * L) 0 [] ≤ 2 * δ := by
  let μ := task.dynamicCopyLaw p A
  let π := task.orderedBlackboard hL learner
  let other := π.optimalOtherMessage μ Prod.fst player
  let guess := π.optimalGuess μ Prod.fst player (A * L)
  have hsuccess := task.compiledSoloCorrelation_le hL p δ hard learner player other guess
  have hval :
      μ.expect (fun x => xorBitSign (guess (π.soloBoard player other x (A * L) 0 [])) * xorBitSign x.1) =
        π.continuationValue μ Prod.fst player (A * L) 0 [] := by
    simpa only [Nat.zero_add, BlackboardProtocol.compatible, ite_true] using
      π.optimalContinuation_attains μ Prod.fst player (A * L) 0 []
  exact hval ▸ hsuccess

private theorem expect_swap {X Y : Type} [Fintype X] [Fintype Y] (p : FinDist X) (q : FinDist Y)
    (f : X → Y → ℝ) :
    p.expect (fun x => q.expect (f x)) = q.expect (fun y => p.expect (fun x => f x y)) := by
  simp only [FinDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

/-- E.31. The ordered dynamic NOPE stream's XOR success is bounded by the
one-copy hardness at the message-tape space budget. -/
theorem lemmaE31 {Seed : Type} [Fintype Seed] (hL : 0 < L) (p : Bool → FinDist task.Oracle)
    (δ : ℝ) (hard : task.SingleCopyHard p A ((A * L) * S) δ)
    (learner : RandomizedStreamingProgram (task.DynamicSample L) ((A * L) * N) S Seed) :
    learner.success (task.dynamicOrderedBlockLaw p A L) ≤ 1 / 2 + (2 * δ) ^ L / 2 := by
  simp only [RandomizedStreamingProgram.success, dynamicOrderedBlockLaw, observe_expect]
  rw [expect_swap]
  rw [← FinDist.expect_const learner.seedLaw (1 / 2 + (2 * δ) ^ L / 2)]
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (learner.seedLaw.nonneg s)
  let π := task.orderedBlackboard hL (learner.program s)
  let μ := task.dynamicCopyLaw p A
  let guess (board : List (BitString S)) :=
    (learner.program s).answer (board.headD (learner.program s).initial)
  have hdet := π.paritySuccess_le_of_continuationValues (fun _ => μ) (fun _ => Prod.fst)
    guess (A * L) δ (task.emptyContinuationValue_le hL p δ hard (learner.program s))
  simpa only [guess, π, μ, dynamicBankLaw, task.orderedBlackboard_predict hL (learner.program s)] using! hdet

/-- E.29 in the nonuniform branching-program model. By E.30 the fixed tape
can specify the selected block at every layer, so the hypothesis only needs
the width `T₁*L*S` for the one-copy learner. -/
theorem lemmaE29 {Seed : Type} [Fintype Seed] (hL : 0 < L) (p : Bool → FinDist task.Oracle)
    (δ : ℝ) (hard : task.SingleCopyHard p A ((A * L) * S) δ)
    (learner : RandomizedStreamingProgram (task.DynamicSample L) (A * N) S Seed) :
    letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    learner.success (task.dynamicRandomBlockLaw p A L) ≤ 1 / 2 + (2 * δ) ^ L / 2 := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [← task.lemmaE30 p learner]
  exact task.lemmaE31 hL p δ hard (task.orderDynamicLearner learner)

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
