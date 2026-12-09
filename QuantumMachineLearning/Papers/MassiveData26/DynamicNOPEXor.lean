module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEContinuation

/-!

# The blackboard XOR bound

For an independent bank of private inputs, the terminal signed payoff factors
through the compatibility sets of the players. A message sums the sending
player's continuation values and can only decrease each other player's value.
This proves the product bound on the actual transcript payoff in E.4.4.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist independentSampleLaw independentSampleLaw_expect_prod)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (expect_const_mul)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace BlackboardProtocol

variable {L : ℕ} {X Message : Type} (π : BlackboardProtocol L X Message)

/-- Extend a public prefix by the next `r` messages of the true protocol. -/
def extendBoard (input : Fin L → X) : ℕ → ℕ → List Message → List Message
  | 0, _, board => board
  | r + 1, n, board =>
    extendBoard input r (n + 1) (π.send n board (input (π.speaker n)) :: board)

/-- Starting from a genuine prefix gives the genuine later transcript. -/
theorem extendBoard_transcript (input : Fin L → X) (r n : ℕ) :
    π.extendBoard input r n (π.transcript input n) = π.transcript input (n + r) := by
  induction r generalizing n with
  | zero => simp [extendBoard]
  | succ r ih =>
    change π.extendBoard input r (n + 1) (π.transcript input (n + 1)) = _
    rw [ih, show n + 1 + r = n + (r + 1) by omega]

private theorem compatible_all_next (input : Fin L → X) (n : ℕ) (board : List Message) (msg : Message) :
    (∀ i, π.compatible (n + 1) (msg :: board) i (input i)) ↔
    (∀ i, π.compatible n board i (input i)) ∧ π.send n board (input (π.speaker n)) = msg := by
  simp only [compatible]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, (h (π.speaker n)).2 rfl⟩
  · rintro ⟨hp, hm⟩ i
    exact ⟨hp i, fun h => h ▸ hm⟩

variable [Fintype X] [DecidableEq X]

/-- The final XOR guess's signed payoff, restricted to the current prefix cell. -/
def parityCorrelation (p : Fin L → FinDist X) (label : Fin L → X → Bool)
    (guess : List Message → Bool) (r n : ℕ) (board : List Message) : ℝ :=
  (independentSampleLaw p).expect (fun input =>
    if ∀ i, π.compatible n board i (input i) then
      xorBitSign (guess (π.extendBoard input r n board)) *
        xorBitSign (xorRecord (fun i => label i (input i)))
    else 0)

private theorem restrictedParitySign_eq_prod (p : Fin L → FinDist X)
    (label : Fin L → X → Bool) (n : ℕ) (board : List Message) :
    (independentSampleLaw p).expect (fun input =>
      if ∀ i, π.compatible n board i (input i) then
        xorBitSign (xorRecord (fun i => label i (input i))) else 0) =
    ∏ i, π.signedLabelMass (p i) (label i) i n board := by
  let f (i : Fin L) (x : X) := if π.compatible n board i x then xorBitSign (label i x) else 0
  have hpayoff (input : Fin L → X) :
      (if ∀ i, π.compatible n board i (input i) then
        xorBitSign (xorRecord (fun i => label i (input i))) else 0) = ∏ i, f i (input i) := by
    by_cases h : ∀ i, π.compatible n board i (input i)
    · rw [ite_eq_left h]
      simp only [f, h, ite_true, xorBitSign_record]
    · obtain ⟨i, hi⟩ : ∃ i, ¬π.compatible n board i (input i) := not_forall.mp h
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [f, hi, ite_false])).symm
  rw [funext hpayoff]
  exact independentSampleLaw_expect_prod p f

private theorem parityCorrelation_zero (p : Fin L → FinDist X) (label : Fin L → X → Bool)
    (guess : List Message → Bool) (n : ℕ) (board : List Message) :
    π.parityCorrelation p label guess 0 n board =
      xorBitSign (guess board) * ∏ i, π.signedLabelMass (p i) (label i) i n board := by
  rw [← restrictedParitySign_eq_prod π p label n board, ← expect_const_mul]
  unfold parityCorrelation
  apply congrArg (independentSampleLaw p).expect
  funext input
  split <;> simp_all [extendBoard]

variable [Fintype Message]

private theorem parityCorrelation_succ (p : Fin L → FinDist X) (label : Fin L → X → Bool)
    (guess : List Message → Bool) (r n : ℕ) (board : List Message) :
    π.parityCorrelation p label guess (r + 1) n board =
      ∑ msg, π.parityCorrelation p label guess r (n + 1) (msg :: board) := by
  let payoff (msg : Message) (input : Fin L → X) :=
    xorBitSign (guess (π.extendBoard input r (n + 1) (msg :: board))) *
      xorBitSign (xorRecord (fun i => label i (input i)))
  unfold parityCorrelation
  rw [show (fun input : Fin L → X =>
      if ∀ i, π.compatible n board i (input i) then
        xorBitSign (guess (π.extendBoard input (r + 1) n board)) *
          xorBitSign (xorRecord (fun i => label i (input i))) else 0) =
      (fun input => if ∀ i, π.compatible n board i (input i) then
        payoff (π.send n board (input (π.speaker n))) input else 0) from rfl]
  calc
    _ = ∑ msg, (independentSampleLaw p).expect (fun input =>
        if (∀ i, π.compatible n board i (input i)) ∧ π.send n board (input (π.speaker n)) = msg
        then payoff msg input else 0) :=
      expect_partition_message (independentSampleLaw p)
        (fun input => ∀ i, π.compatible n board i (input i))
        (fun input => π.send n board (input (π.speaker n))) payoff
    _ = _ := by
      apply Finset.sum_congr rfl
      intro msg _
      apply congrArg (independentSampleLaw p).expect
      funext input
      simp only [payoff, compatible_all_next π]

variable [Nonempty Message]

omit [DecidableEq X] in
private theorem sum_product_continuationValue (p : Fin L → FinDist X)
    (label : Fin L → X → Bool) (r n : ℕ) (board : List Message) :
    (∑ msg : Message, ∏ i, π.continuationValue (p i) (label i) i r (n + 1) (msg :: board)) ≤
      ∏ i, π.continuationValue (p i) (label i) i (r + 1) n board := by
  let before (i : Fin L) := π.continuationValue (p i) (label i) i (r + 1) n board
  let after (msg : Message) (i : Fin L) := π.continuationValue (p i) (label i) i r (n + 1) (msg :: board)
  let speaker := π.speaker n
  let rest := Finset.univ.erase speaker
  calc
    _ = ∑ msg, after msg speaker * ∏ i ∈ rest, after msg i := by
      apply Finset.sum_congr rfl
      intro msg _
      exact (Finset.mul_prod_erase Finset.univ (after msg) (Finset.mem_univ speaker)).symm
    _ ≤ ∑ msg, after msg speaker * ∏ i ∈ rest, before i := by
      apply Finset.sum_le_sum
      intro msg _
      apply mul_le_mul_of_nonneg_left _ (π.continuationValue_nonneg (p speaker) (label speaker)
        speaker r (n + 1) (msg :: board))
      apply Finset.prod_le_prod₀
      · exact fun i _ => π.continuationValue_nonneg (p i) (label i) i r (n + 1) (msg :: board)
      · intro i hi
        exact π.continuationValue_next_other (p i) (label i) i r n board msg
          (Finset.ne_of_mem_erase hi).symm
    _ = before speaker * ∏ i ∈ rest, before i := by
      rw [← Finset.sum_mul]
      congr 1
      simp only [before, after, speaker, continuationValue, ite_eq_left rfl]
    _ = _ := Finset.mul_prod_erase Finset.univ before (Finset.mem_univ speaker)

/-- The product of the local continuation values bounds the actual XOR
correlation after any number of genuine protocol steps. This gives the
iteration in E.4.4, including zero-mass transcripts. -/
theorem parityCorrelation_le_prod (p : Fin L → FinDist X) (label : Fin L → X → Bool)
    (guess : List Message → Bool) (r n : ℕ) (board : List Message) :
    π.parityCorrelation p label guess r n board ≤
      ∏ i, π.continuationValue (p i) (label i) i r n board := by
  induction r generalizing n board with
  | zero =>
    rw [parityCorrelation_zero π p label guess n board]
    refine (le_abs_self _).trans ?_
    simp only [abs_mul, Finset.abs_prod, continuationValue]
    cases guess board <;> simp [xorBitSign]
  | succ r ih =>
    rw [parityCorrelation_succ π p label guess r n board]
    exact (Finset.sum_le_sum fun msg _ => ih (n + 1) (msg :: board)).trans
      (sum_product_continuationValue π p label r n board)

/-- For two Boolean readouts on one input law, accuracy is half of one plus
the expected product of their signs. -/
theorem success_eq_signCorrelation {Y : Type} [Fintype Y] (p : FinDist Y)
    (guess label : Y → Bool) :
    p.expect (fun x => if guess x = label x then 1 else 0) =
      (1 + p.expect (fun x => xorBitSign (guess x) * xorBitSign (label x))) / 2 := by
  have hf (x : Y) : (if guess x = label x then (1 : ℝ) else 0) =
      (1 + xorBitSign (guess x) * xorBitSign (label x)) / 2 := by
    cases guess x <;> cases label x <;> norm_num [xorBitSign]
  simp only [hf, FinDist.expect, ← mul_div_assoc, ← Finset.sum_div,
    mul_add, Finset.sum_add_distrib, mul_one, p.sum_one]

/-- If each single-player optimum at the empty board is at most `2δ`, the
genuine blackboard protocol guesses the parity with probability at most
`1/2 + (2δ)^L/2`. -/
theorem paritySuccess_le_of_continuationValues (p : Fin L → FinDist X)
    (label : Fin L → X → Bool) (guess : List Message → Bool) (r : ℕ) (δ : ℝ)
    (h : ∀ i, π.continuationValue (p i) (label i) i r 0 [] ≤ 2 * δ) :
    (independentSampleLaw p).expect (fun input =>
      if guess (π.transcript input r) = xorRecord (fun i => label i (input i)) then 1 else 0) ≤
      1 / 2 + (2 * δ) ^ L / 2 := by
  rw [success_eq_signCorrelation]
  have hstart (input : Fin L → X) :
      π.extendBoard input r 0 [] = π.transcript input r := by
    simpa only [transcript, Nat.zero_add] using π.extendBoard_transcript input r 0
  have hcorr : π.parityCorrelation p label guess r 0 [] =
      (independentSampleLaw p).expect (fun input =>
        xorBitSign (guess (π.transcript input r)) * xorBitSign (xorRecord (fun i => label i (input i)))) := by
    simp [parityCorrelation, compatible, hstart]
  have hproduct := π.parityCorrelation_le_prod p label guess r 0 []
  have hbound : (∏ i, π.continuationValue (p i) (label i) i r 0 []) ≤ (2 * δ) ^ L := by
    rw [← show (∏ _ : Fin L, 2 * δ) = (2 * δ) ^ L by simp]
    exact Finset.prod_le_prod₀ (fun i _ => π.continuationValue_nonneg (p i) (label i) i r 0 []) (fun i _ => h i)
  rw [← hcorr]
  linarith only [hproduct.trans hbound]

end BlackboardProtocol
end
end
end QuantumMachineLearning.Papers.MassiveData26
