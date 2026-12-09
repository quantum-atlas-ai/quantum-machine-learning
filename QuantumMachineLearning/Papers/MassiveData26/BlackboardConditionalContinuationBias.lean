module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEContinuation

/-!

# Conditional continuation bias at a genuine transcript

Normalize the local continuation value by the mass of its compatibility
set. The transcript factorization makes this normalization exactly the
conditional expected score of the optimal continuation on the actual input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist independentSampleLaw independentSampleLaw_expect_coord)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (expect_const_mul)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private theorem classWeight_nonneg {X : Type} [Fintype X] (μ : FinDist X) (label : X → Bool) (x : X) :
    0 ≤ classWeight μ label true x := by
  unfold classWeight
  split
  · exact μ.nonneg x
  · exact le_rfl

private theorem expect_class_eq_mass_mul {X : Type} [Fintype X] (μ : FinDist X) (label : X → Bool)
    (h : 0 < classMass μ label true) (payoff : X → ℝ) :
    μ.expect (fun x => if label x = true then payoff x else 0) =
      classMass μ label true * (conditionOnLabel μ label true h).expect payoff := by
  simp only [FinDist.expect, Finset.mul_sum, conditionOnLabel]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : label x = true
  · simp only [classWeight, hx, ite_true]
    rw [← mul_assoc, mul_comm (classMass μ label true), div_mul_cancel₀ _ h.ne']
  · simp [classWeight, hx]

private theorem expect_class_eq_zero {X : Type} [Fintype X] (μ : FinDist X) (label : X → Bool)
    (h : classMass μ label true = 0) (payoff : X → ℝ) :
    μ.expect (fun x => if label x = true then payoff x else 0) = 0 := by
  have hweight (x : X) : classWeight μ label true x = 0 := by
    apply le_antisymm _ (classWeight_nonneg μ label x)
    have hb : classWeight μ label true x ≤ classMass μ label true :=
      Finset.single_le_sum (fun y _ => classWeight_nonneg μ label y) (Finset.mem_univ x)
    exact h ▸ hb
  unfold FinDist.expect
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : label x = true
  · have hxzero := hweight x
    simp only [classWeight, hx, ite_true] at hxzero
    simp only [hx, hxzero, ite_true, zero_mul]
  · simp [hx]

private theorem expect_sum_over_observed_fibres {X Y : Type} [Fintype X] [DecidableEq Y]
    (μ : FinDist X) (readout : X → Y) (payoff : X → ℝ) :
    μ.expect payoff = ∑ y ∈ Finset.univ.image readout,
      μ.expect (fun x => if readout x = y then payoff x else 0) := by
  unfold FinDist.expect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (readout x)]
  · simp
  · intro y _ hy
    simp only [hy.symm, ite_false, mul_zero]
  · exact fun h => (h (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)).elim

namespace BlackboardProtocol

variable {L : ℕ} {X Message : Type} [Fintype X] [Fintype Message] [Nonempty Message]
  (π : BlackboardProtocol L X Message)

/-- The player's continuation bias at a positive-mass prefix, with zero
assigned to an empty compatibility set. -/
def continuationBias (μ : FinDist X) (label : X → Bool) (player : Fin L) (r n : ℕ) (board : List Message) : ℝ :=
  π.continuationValue μ label player r n board /
    classMass μ (fun x => decide (π.compatible n board player x)) true

/-- Signed correctness of the maximizing continuation on a private input. -/
def optimalContinuationPayoff (μ : FinDist X) (label : X → Bool) (player : Fin L)
    (r n : ℕ) (board : List Message) (x : X) : ℝ :=
  xorBitSign (π.optimalGuess μ label player (n + r)
    (π.soloBoard player (π.optimalOtherMessage μ label player) x r n board)) * xorBitSign (label x)

variable [DecidableEq X]

/-- No other adaptive policy and final readout has higher restricted
correlation than the continuation value. -/
theorem soloCorrelation_le_continuationValue (μ : FinDist X) (label : X → Bool) (player : Fin L)
    (other : ℕ → ℕ → List Message → Message) (guess : List Message → Bool)
    (r n : ℕ) (board : List Message) :
    μ.expect (fun x => if π.compatible n board player x then
      xorBitSign (guess (π.soloBoard player other x r n board)) * xorBitSign (label x) else 0) ≤
      π.continuationValue μ label player r n board := by
  induction r generalizing n board with
  | zero =>
    simp only [soloBoard, continuationValue]
    have hfactor :
        μ.expect (fun x => if π.compatible n board player x then
          xorBitSign (guess board) * xorBitSign (label x) else 0) =
          xorBitSign (guess board) * π.signedLabelMass μ label player n board := by
      rw [signedLabelMass, ← expect_const_mul]
      apply congrArg μ.expect
      funext x
      split <;> simp_all
    rw [hfactor]
    cases guess board
    · simpa only [xorBitSign, Bool.false_eq_true, ite_false, one_mul] using
        le_abs_self (π.signedLabelMass μ label player n board)
    · simpa only [xorBitSign, ite_true, neg_mul, one_mul] using
        neg_le_abs (π.signedLabelMass μ label player n board)
  | succ r ih =>
    by_cases hs : π.speaker n = player
    · simp only [soloBoard, continuationValue, hs, ite_true]
      rw [expect_partition_message μ (fun x => π.compatible n board player x) (π.send n board)
        (fun msg x => xorBitSign (guess (π.soloBoard player other x r (n + 1) (msg :: board))) *
          xorBitSign (label x))]
      apply Finset.sum_le_sum
      intro msg _
      simpa only [← hs, π.compatible_next_self] using ih (n + 1) (msg :: board)
    · simp only [soloBoard, hs, ite_false]
      let msg := other r n board
      have hu :
          μ.expect (fun x => if π.compatible n board player x then
            xorBitSign (guess (π.soloBoard player other x r (n + 1) (msg :: board))) * xorBitSign (label x)
            else 0) ≤ π.continuationValue μ label player r (n + 1) (msg :: board) := by
        simpa only [π.compatible_next_other n board msg player hs] using ih (n + 1) (msg :: board)
      exact hu.trans (π.continuationValue_next_other μ label player r n board msg hs)

private theorem conditionalContinuationPayoff_eq_bias (p : Fin L → FinDist X)
    (label : X → Bool) (player : Fin L) (r n : ℕ) (board : List Message)
    (h : 0 < classMass (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true) :
    (conditionOnLabel (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true h).expect
      (fun bank => π.optimalContinuationPayoff (p player) label player r n board (bank player)) =
    π.continuationBias (p player) label player r n board := by
  let localLaw := p player
  let event (x : X) := decide (π.compatible n board player x)
  have hlocal : 0 < classMass localLaw event true := π.compatible_mass_pos p n board h player
  rw [π.lemmaE34]
  have hcoord := independentSampleLaw_expect_coord
    (fun i => conditionOnLabel (p i) (fun x => decide (π.compatible n board i x)) true
      (π.compatible_mass_pos p n board h i))
    player (π.optimalContinuationPayoff localLaw label player r n board)
  rw [hcoord]
  unfold continuationBias
  apply (eq_div_iff hlocal.ne').2
  rw [mul_comm]
  calc
    _ = localLaw.expect (fun x => if event x = true then
        π.optimalContinuationPayoff localLaw label player r n board x else 0) :=
      (expect_class_eq_mass_mul localLaw event hlocal _).symm
    _ = _ := by
      simpa only [event, decide_eq_true_eq, optimalContinuationPayoff] using
        π.optimalContinuation_attains localLaw label player r n board

/-- Averaging the optimal score on genuine prefixes recovers exactly their
average conditional continuation bias. -/
theorem expect_optimalContinuationPayoff_eq_bias (p : Fin L → FinDist X)
    (label : X → Bool) (player : Fin L) (r n : ℕ) :
    (independentSampleLaw p).expect (fun bank =>
      π.optimalContinuationPayoff (p player) label player r n (π.transcript bank n) (bank player)) =
    (independentSampleLaw p).expect (fun bank =>
      π.continuationBias (p player) label player r n (π.transcript bank n)) := by
  let prior := independentSampleLaw p
  let readout (bank : Fin L → X) := π.transcript bank n
  let payoff (board : List Message) (bank : Fin L → X) :=
    π.optimalContinuationPayoff (p player) label player r n board (bank player)
  let bias (board : List Message) := π.continuationBias (p player) label player r n board
  change prior.expect (fun bank => payoff (readout bank) bank) = prior.expect (fun bank => bias (readout bank))
  rw [expect_sum_over_observed_fibres prior readout (fun bank => payoff (readout bank) bank),
    expect_sum_over_observed_fibres prior readout (fun bank => bias (readout bank))]
  apply Finset.sum_congr rfl
  intro board _
  let event (bank : Fin L → X) := decide (readout bank = board)
  have hleft : prior.expect (fun bank =>
      if readout bank = board then payoff (readout bank) bank else 0) =
      prior.expect (fun bank => if event bank = true then payoff board bank else 0) := by
    apply congrArg prior.expect
    funext bank
    by_cases h : readout bank = board <;> simp [event, h]
  have hright : prior.expect (fun bank =>
      if readout bank = board then bias (readout bank) else 0) =
      prior.expect (fun bank => if event bank = true then bias board else 0) := by
    apply congrArg prior.expect
    funext bank
    by_cases h : readout bank = board <;> simp [event, h]
  change prior.expect (fun bank => if readout bank = board then payoff (readout bank) bank else 0) =
    prior.expect (fun bank => if readout bank = board then bias (readout bank) else 0)
  rw [hleft, hright]
  by_cases hpos : 0 < classMass prior event true
  · rw [expect_class_eq_mass_mul prior event hpos, expect_class_eq_mass_mul prior event hpos,
      FinDist.expect_const]
    congr 1
    exact conditionalContinuationPayoff_eq_bias π p label player r n board hpos
  · have hzero : classMass prior event true = 0 :=
      le_antisymm (le_of_not_gt hpos) (Finset.sum_nonneg fun x _ => classWeight_nonneg prior event x)
    rw [expect_class_eq_zero prior event hzero, expect_class_eq_zero prior event hzero]

end BlackboardProtocol
end
end
end QuantumMachineLearning.Papers.MassiveData26
