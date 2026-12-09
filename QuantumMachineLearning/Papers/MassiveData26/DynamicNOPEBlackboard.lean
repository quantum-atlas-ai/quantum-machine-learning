module

public import QuantumMachineLearning.Papers.MassiveData26.BalancedHardPrior
public import QuantumMachineLearning.Papers.MassiveData26.IndependentXor

/-!

# Conditional laws of blackboard protocols

For a deterministic schedule, a fixed prefix of the public blackboard restricts
each player only through messages sent by that player. Conditioning independent
inputs on that prefix leaves a product of their individual restricted laws.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist independentSampleLaw independentSampleLaw_expect_prod)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- A deterministic public transcript protocol with a fixed schedule. The send
rule sees the previous public messages and the scheduled speaker's private input. -/
structure BlackboardProtocol (L : ℕ) (X Message : Type) where
  speaker : ℕ → Fin L
  send : ℕ → List Message → X → Message

namespace BlackboardProtocol

variable {L : ℕ} {X Message : Type} (π : BlackboardProtocol L X Message)

/-- The public record after a prefix of the schedule, latest message first. -/
def transcript (input : Fin L → X) : ℕ → List Message
  | 0 => []
  | n + 1 =>
    let past := transcript input n
    π.send n past (input (π.speaker n)) :: past

/-- A private input is compatible with a public record if it predicts every
message that this player sent along that record. -/
def compatible : ℕ → List Message → Fin L → X → Prop
  | 0, board, _, _ => board = []
  | _ + 1, [], _, _ => False
  | n + 1, msg :: past, player, x =>
    compatible n past player x ∧ (π.speaker n = player → π.send n past x = msg)

/-- The preimage of any prefix transcript is the product of the individual
compatibility sets, including impossible or malformed records. -/
theorem transcript_eq_iff (input : Fin L → X) (n : ℕ) (board : List Message) :
    π.transcript input n = board ↔ ∀ player, π.compatible n board player (input player) := by
  induction n generalizing board with
  | zero =>
    constructor
    · intro h player
      exact h.symm
    · intro h
      exact (h (π.speaker 0)).symm
  | succ n ih =>
    cases board with
    | nil =>
      constructor
      · simp [transcript]
      · intro h
        exact (h (π.speaker n)).elim
    | cons msg past =>
      simp only [transcript, List.cons.injEq, compatible]
      constructor
      · rintro ⟨hsend, hmid⟩ player
        exact ⟨(ih past).mp hmid player, fun h => by rw [← h, ← hmid]; exact hsend⟩
      · intro h
        have hmid := (ih past).mpr fun player => (h player).1
        refine ⟨?_, hmid⟩
        rw [hmid]
        exact (h (π.speaker n)).2 rfl

variable [Fintype X] [DecidableEq X]

private theorem classWeight_transcript (p : Fin L → FinDist X) (n : ℕ) (board : List Message)
    (input : Fin L → X) :
    classWeight (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true input =
      ∏ i, classWeight (p i) (fun x => decide (π.compatible n board i x)) true (input i) := by
  by_cases h : π.transcript input n = board
  · have hsep := (π.transcript_eq_iff input n board).mp h
    simp only [classWeight, decide_eq_true_eq, h, hsep, ite_true]
    rfl
  · have hsome : ∃ i, ¬ π.compatible n board i (input i) := by
      by_contra! hsep
      exact h ((π.transcript_eq_iff input n board).mpr hsep)
    obtain ⟨i, hi⟩ := hsome
    simp only [classWeight, decide_eq_true_eq, h, ite_false]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hi, ite_false]

/-- The mass of a transcript is the product of the compatibility masses. -/
theorem transcript_mass_eq_prod (p : Fin L → FinDist X) (n : ℕ) (board : List Message) :
    classMass (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true =
      ∏ i, classMass (p i) (fun x => decide (π.compatible n board i x)) true := by
  simp only [classMass, classWeight_transcript π]
  let weight (i : Fin L) (x : X) := classWeight (p i) (fun y => decide (π.compatible n board i y)) true x
  calc
    _ = ∑ input ∈ Fintype.piFinset (fun _ : Fin L => (Finset.univ : Finset X)), ∏ i, weight i (input i) :=
      Finset.sum_congr rfl fun _ _ => rfl
    _ = _ := (Finset.prod_univ_sum (t := fun _ : Fin L => (Finset.univ : Finset X)) (f := weight)).symm

/-- Every coordinate compatibility set has positive mass when the whole
transcript has positive mass. -/
theorem compatible_mass_pos (p : Fin L → FinDist X) (n : ℕ) (board : List Message)
    (h : 0 < classMass (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true)
    (i : Fin L) : 0 < classMass (p i) (fun x => decide (π.compatible n board i x)) true := by
  rw [π.transcript_mass_eq_prod] at h
  have hne : classMass (p i) (fun x => decide (π.compatible n board i x)) true ≠ 0 :=
    fun hzero => h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ => ?_) hne.symm
  simp only [classWeight, decide_eq_true_eq]
  split
  · exact (p i).nonneg x
  · exact le_rfl

private theorem finDist_eq_of_prob {Y : Type} [Fintype Y] {p q : FinDist Y} (h : ∀ y, p.prob y = q.prob y) :
    p = q := by
  cases p
  cases q
  cases funext h
  rfl

/-- Lemma E.34 in product-law form. Given a positive-mass transcript, the whole
conditional input law factors into the independently conditioned player laws. -/
theorem lemmaE34 (p : Fin L → FinDist X) (n : ℕ) (board : List Message)
    (h : 0 < classMass (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true) :
    conditionOnLabel (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true h =
      independentSampleLaw (fun i => conditionOnLabel (p i)
        (fun x => decide (π.compatible n board i x)) true (compatible_mass_pos π p n board h i)) := by
  apply finDist_eq_of_prob
  intro input
  change classWeight (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true input /
      classMass (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true =
    ∏ i, (classWeight (p i) (fun x => decide (π.compatible n board i x)) true (input i) /
      classMass (p i) (fun x => decide (π.compatible n board i x)) true)
  rw [classWeight_transcript π, π.transcript_mass_eq_prod, Finset.prod_div_distrib]

/-- The final XOR bias in Eq. (521) is the product of the player biases
under the very same conditional input law. -/
theorem conditionalParityBias (p : Fin L → FinDist X) (n : ℕ) (board : List Message)
    (h : 0 < classMass (independentSampleLaw p) (fun xs => decide (π.transcript xs n = board)) true)
    (label : Fin L → X → Bool) :
    bitBias (conditionOnLabel (independentSampleLaw p)
      (fun xs => decide (π.transcript xs n = board)) true h)
      (fun input => xorRecord (fun i => label i (input i))) =
    ∏ i, bitBias (conditionOnLabel (p i)
      (fun x => decide (π.compatible n board i x)) true (compatible_mass_pos π p n board h i)) (label i) := by
  rw [π.lemmaE34]
  let q (i : Fin L) := conditionOnLabel (p i)
    (fun x => decide (π.compatible n board i x)) true (compatible_mass_pos π p n board h i)
  have hfactor : (independentSampleLaw q).expect (fun input => ∏ i, xorBitSign (label i (input i))) =
      ∏ i, (q i).expect (fun x => xorBitSign (label i x)) :=
    independentSampleLaw_expect_prod q (fun i x => xorBitSign (label i x))
  simpa only [bitBias, xorBitSign_record, Finset.abs_prod] using congrArg abs hfactor

end BlackboardProtocol
end
end
end QuantumMachineLearning.Papers.MassiveData26
