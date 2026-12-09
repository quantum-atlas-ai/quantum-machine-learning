module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPELearningXor

/-!

# One-block hardness of dynamic NOPE

Connect the numbered-state NOPE simulation to the bit-state branching
program used by the continuation compiler. Under the explicit E.28 product
threshold, Eq. (541) follows for the actual random block.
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

variable {N T b A L S W : ℕ}

/-- The same `W` bits of state, indexed by `Fin (2^W)` for the E.24 simulator. -/
def numberedStreamingProgram (task : NOPE N T b) {M : ℕ}
    (learner : StreamingBranchingProgram task.Sample M W) : task.Machine M W :=
  let e : Fin (2 ^ W) ≃ BitString W := (Fintype.equivFinOfCardEq (by simp [BitString])).symm
  { initial := e.symm learner.initial
    next := fun i s z => e.symm (learner.step i (e s) z)
    answer := fun s => learner.answer (e s) }

/-- Numbering the states preserves the exact output on every input sequence. -/
theorem numberedStreamingProgram_predict (task : NOPE N T b) {M : ℕ}
    (learner : StreamingBranchingProgram task.Sample M W) (input : Fin M → task.Sample) :
    NOPE.Machine.predict task (task.numberedStreamingProgram learner) input =
      learner.predict input := by
  let e : Fin (2 ^ W) ≃ BitString W := (Fintype.equivFinOfCardEq (by simp [BitString])).symm
  change learner.answer (e ((List.finRange M).foldl
    (fun s i => e.symm (learner.step i (e s) (input i))) (e.symm learner.initial))) =
    learner.answer ((List.finRange M).foldl (fun s i => learner.step i s (input i)) learner.initial)
  rw [foldl_decode_tape e (fun state i => learner.step i state (input i)), Equiv.apply_symm_apply]

/-- View a deterministic streaming program as a one-seed randomized NOPE machine. -/
def oneSeedStreamingProgram (task : NOPE N T b) {M : ℕ}
    (learner : StreamingBranchingProgram task.Sample M W) : task.RandomizedMachine M W 1 where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  machine _ := task.numberedStreamingProgram learner

/-- Success against the class-labelled copy is exactly the E.28 average. -/
theorem oneSeedStreamingProgram_success (task : NOPE N N b) (p : Bool → FinDist task.Oracle)
    (learner : StreamingBranchingProgram task.Sample (A * N) W) :
    (∑ γ : Bool, (p γ).expect (fun o => (task.dataLaw o (A * N)).expect (fun draw =>
      NOPE.RandomizedMachine.success task (task.oneSeedStreamingProgram learner) γ (task.transcript draw)))) / 2 =
    (task.dynamicCopyLaw p A).expect (fun z => if learner.predict z.2 = z.1 then 1 else 0) := by
  simp only [dynamicCopyLaw, finiteMixtureLaw_expect, observe_expect, RandomizedMachine.success,
    Fin.sum_univ_one, oneSeedStreamingProgram, numberedStreamingProgram_predict, one_mul]
  simp [uniformLaw, FinDist.expect]
  ring

/-- E.28 supplies the genuine single-copy hardness whenever the message tape
and the number of samples are below the explicit product lower bound. -/
theorem singleCopyHard_of_lemmaE28 (task : NOPE N N b) (p : Bool → FinDist task.Oracle)
    (hp : ∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ)
    {Q : ℕ} (η error δ : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hQ : 2 * (34600 / η + 1) ≤ (Q : ℝ))
    (hhard : task.DistributionalQueryLowerBound (balancedOraclePrior p) Q error)
    (hsmall : (↑(A * N) : ℝ) * W < min 2 (1 / (2 * (34600 / η + 1))) * Q * N * b)
    (hacc : 1 - error + (2 : ℝ) ^ (-η * b / 8) ≤ 1 / 2 + δ) :
    task.SingleCopyHard p A W δ := by
  intro learner
  by_contra! hs
  have hlower := task.lemmaE28 p hp (task.oneSeedStreamingProgram learner) η error hη hη₂
    hN hg hwidth hQ hhard (by
      rw [task.oneSeedStreamingProgram_success p learner]
      exact hacc.trans hs.le)
  exact (not_le_of_gt hsmall) hlower

/-- The explicit one-block probability bound in E.26, Eq. (541),
for the round-robin simulation of the genuine random-block input. -/
theorem oneBlockSuccess_le {Seed : Type} [Fintype Seed] (task : NOPE N N b)
    (p : Bool → FinDist task.Oracle) (hp : ∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ)
    (hL : 0 < L) {Q : ℕ} (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hQ : 2 * (34600 / η + 1) ≤ (Q : ℝ))
    (hhard : task.DistributionalQueryLowerBound (balancedOraclePrior p) Q (1 / 3))
    (hsmall : (↑(A * N) : ℝ) * ((A * L) * S : ℕ) < min 2 (1 / (2 * (34600 / η + 1))) * Q * N * b)
    (hacc : (2 : ℝ) ^ (-η * b / 8) ≤ 1 / 6)
    (learner : RandomizedStreamingProgram (task.DynamicSample L) (A * N) S Seed) :
    letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    learner.success (task.dynamicRandomBlockLaw p A L) ≤ 1 / 2 + (2 / 3 : ℝ) ^ L / 2 := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hcopy : task.SingleCopyHard p A ((A * L) * S) (1 / 3) :=
    task.singleCopyHard_of_lemmaE28 p hp η (1 / 3) (1 / 3) hη hη₂ hN hg hwidth hQ hhard hsmall
      (by linarith only [hacc])
  have hresult := task.lemmaE29 hL p (1 / 3) hcopy learner
  norm_num at hresult
  exact hresult

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
