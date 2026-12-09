module

public import QuantumMachineLearning.Papers.MassiveData26.BlackboardConditionalContinuationBias
public import QuantumMachineLearning.Papers.MassiveData26.BlackboardContinuationAtPrefix
public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPELearningXor
public import QuantumMachineLearning.Papers.MassiveData26.StreamingBlockHybrid

/-!

# Single-copy hardness at an arbitrary blackboard prefix

With the exterior inputs fixed, replay the authentic prefix and then
switch to the optimal continuation. The compiled learner still reads
one copy and uses the same bounded tape. Averaging over the independent
exterior inputs bounds the optimal score on the actual blackboard law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist independentSampleLaw)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private theorem independent_expect_le_of_update {X : Type} [Fintype X] [DecidableEq X] {L : ℕ}
    (p : Fin L → FinDist X) (player : Fin L) (fallback : X) (payoff : (Fin L → X) → ℝ)
    (bound : ℝ) (h : ∀ fixed : Fin L → X,
      (p player).expect (fun x => payoff (Function.update fixed player x)) ≤ bound) :
    (independentSampleLaw p).expect payoff ≤ bound := by
  cases L with
  | zero => exact Fin.elim0 player
  | succ n =>
    rw [StreamingBranchingProgram.independent_expect_insertNth p player payoff]
    rw [← FinDist.expect_const (independentSampleLaw (fun j => p (player.succAbove j))) bound]
    apply Finset.sum_le_sum
    intro exterior _
    apply mul_le_mul_of_nonneg_left _ ((independentSampleLaw (fun j => p (player.succAbove j))).nonneg exterior)
    have hfixed := h (Fin.insertNth (α := fun _ => X) player fallback exterior)
    simpa only [Fin.update_insertNth] using! hfixed

namespace NOPE

variable {N b A L S : ℕ} (task : NOPE N N b)

/-- E.32 at every genuine partial or final blackboard, with expectation over
the independent input bank. The continuation bias is normalized by the
selected player's posterior compatibility mass. -/
theorem lemmaE32 (hL : 0 < L) (p : Bool → FinDist task.Oracle) (δ : ℝ)
    (hard : task.SingleCopyHard p A ((A * L) * S) δ)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (cut : ℕ) (hcut : cut ≤ A * L) :
    (task.dynamicBankLaw p A L).expect (fun bank =>
      let π := task.orderedBlackboard hL learner
      π.continuationBias (task.dynamicCopyLaw p A) Prod.fst player (A * L - cut) cut
        (π.transcript bank cut)) ≤ 2 * δ := by
  let π := task.orderedBlackboard hL learner
  let μ := task.dynamicCopyLaw p A
  let remaining := A * L - cut
  let payoff (bank : task.DynamicBank A L) :=
    π.optimalContinuationPayoff μ Prod.fst player remaining cut (π.transcript bank cut) (bank player)
  change (independentSampleLaw (fun _ : Fin L => μ)).expect (fun bank =>
    π.continuationBias μ Prod.fst player remaining cut (π.transcript bank cut)) ≤ _
  rw [← π.expect_optimalContinuationPayoff_eq_bias (fun _ => μ) Prod.fst player remaining cut]
  let fallback : Bool × (Fin (A * N) → task.Sample) := (false, fun _ => (⟨0, task.Npos⟩, fun _ => false, false))
  apply independent_expect_le_of_update (fun _ : Fin L => μ) player fallback payoff (2 * δ)
  intro fixed
  let other := π.optimalOtherMessage μ Prod.fst player
  let policy := π.replayOtherUntil fixed cut other
  let guess := π.optimalGuess μ Prod.fst player (A * L)
  have hbound := task.compiledSoloCorrelation_le hL p δ hard learner player policy guess
  have hpay :
      μ.expect (fun x => payoff (Function.update fixed player x)) =
      μ.expect (fun x => xorBitSign (guess (π.soloBoard player policy x (A * L) 0 [])) * xorBitSign x.1) := by
    apply congrArg μ.expect
    funext x
    simp only [payoff, BlackboardProtocol.optimalContinuationPayoff, Function.update_self,
      remaining, Nat.add_sub_of_le hcut, policy, guess, other]
    rw [π.replayOtherUntil_soloBoard player fixed x (π.optimalOtherMessage μ Prod.fst player)
      (A * L) cut hcut]
  rw [hpay]
  exact hbound

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
