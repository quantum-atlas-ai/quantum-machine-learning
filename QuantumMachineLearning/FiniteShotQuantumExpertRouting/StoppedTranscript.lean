module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stopped Bernoulli transcripts

A finite decision tree queries one new bit at each internal vertex and returns an
expert at a leaf. A transcript stores the complete stopped word together with
that decision.

-/

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- A deterministic policy with a finite bound on its number of Bernoulli queries. -/
public inductive BernoulliPolicy where
  | answer (expert : Bool)
  | shot (onFalse onTrue : BernoulliPolicy)

namespace BernoulliPolicy

/-- The paths read by this policy together with the decisions it returns. -/
@[expose] public def transcripts : BernoulliPolicy → List (List Bool × Bool)
  | .answer b => [([], b)]
  | .shot l r =>
      l.transcripts.map (fun w => (false :: w.1, w.2)) ++
        r.transcripts.map (fun w => (true :: w.1, w.2))

/-- One fresh bit with success probability `p`. -/
@[expose] public def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Product mass of the bits in a stopped transcript. -/
@[expose] public def wordMass (p : ℝ) (bits : List Bool) : ℝ :=
  (bits.map (bitMass p)).prod

/-- Every transcript has positive mass for a Bernoulli mean in the open unit interval. -/
public theorem wordMass_pos (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (bits : List Bool) :
    0 < wordMass p bits := by
  induction bits with
  | nil => simp [wordMass]
  | cons b bits ih =>
    have hb : 0 < bitMass p b := by
      cases b <;> simp [bitMass, hp, hp1]
    exact mul_pos hb ih

/-- The stopped transcript list with product weights sums to one. -/
public theorem transcript_mass_sum (p : ℝ) (policy : BernoulliPolicy) :
    (policy.transcripts.map fun w => wordMass p w.1).sum = 1 := by
  induction policy with
  | answer b => simp [transcripts, wordMass]
  | shot l r hl hr =>
    simp only [transcripts, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    change (l.transcripts.map fun w => bitMass p false * wordMass p w.1).sum +
      (r.transcripts.map fun w => bitMass p true * wordMass p w.1).sum = 1
    rw [List.sum_map_mul_left, List.sum_map_mul_left, hl, hr]
    simp [bitMass]

/-- Expected number of measured bits under the Bernoulli transcript law. -/
@[expose] public def expectedCost (p : ℝ) (policy : BernoulliPolicy) : ℝ :=
  (policy.transcripts.map fun w => wordMass p w.1 * (w.1.length : ℝ)).sum

/-- The relative entropy of the actual stopped transcript weights. -/
@[expose] public noncomputable def transcriptKL (p q : ℝ) (policy : BernoulliPolicy) : ℝ :=
  (policy.transcripts.map fun w =>
    wordMass p w.1 * (Real.log (wordMass p w.1) - Real.log (wordMass q w.1))).sum

/-- Relative entropy of the two-outcome laws of one bit. -/
@[expose] public noncomputable def bitKL (p q : ℝ) : ℝ :=
  bitMass p false * (Real.log (bitMass p false) - Real.log (bitMass q false)) +
    bitMass p true * (Real.log (bitMass p true) - Real.log (bitMass q true))

/-- The expected cost on a branch includes the leading shot. -/
private theorem expectedCost_child (p : ℝ) (b : Bool) (t : BernoulliPolicy) :
    (t.transcripts.map fun w =>
      wordMass p (b :: w.1) * ((b :: w.1).length : ℝ)).sum =
      bitMass p b * (expectedCost p t + 1) := by
  calc
    _ = (t.transcripts.map fun w =>
        bitMass p b * (wordMass p w.1 * (w.1.length : ℝ) + wordMass p w.1)).sum := by
      congr 1
      apply List.map_congr_left
      intro w _
      have hh : wordMass p (b :: w.1) = bitMass p b * wordMass p w.1 := rfl
      rw [hh, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by
      rw [List.sum_map_mul_left, List.sum_map_add, transcript_mass_sum p t]
      rfl

/-- The exact stopping ledger for a shot and its two continuations. -/
public theorem expectedCost_shot (p : ℝ) (l r : BernoulliPolicy) :
    expectedCost p (.shot l r) =
      1 + bitMass p false * expectedCost p l + bitMass p true * expectedCost p r := by
  have h :
      expectedCost p (.shot l r) =
        bitMass p false * (expectedCost p l + 1) +
          bitMass p true * (expectedCost p r + 1) := by
    unfold expectedCost
    simp only [transcripts, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    exact congrArg₂ (· + ·) (expectedCost_child p false l) (expectedCost_child p true r)
  rw [h]
  simp [bitMass]
  ring

/-- A bit remaining attached to a leaf adds its own likelihood increment to the child's. -/
private theorem prefix_log_weight (p q : ℝ) (b : Bool) (bits : List Bool)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    Real.log (wordMass p (b :: bits)) - Real.log (wordMass q (b :: bits)) =
      (Real.log (bitMass p b) - Real.log (bitMass q b)) +
        (Real.log (wordMass p bits) - Real.log (wordMass q bits)) := by
  have hbp : 0 < bitMass p b := by cases b <;> simp [bitMass, hp, hp1]
  have hbq : 0 < bitMass q b := by cases b <;> simp [bitMass, hq, hq1]
  change Real.log (bitMass p b * wordMass p bits) -
      Real.log (bitMass q b * wordMass q bits) = _
  rw [Real.log_mul hbp.ne' (wordMass_pos p hp hp1 bits).ne',
    Real.log_mul hbq.ne' (wordMass_pos q hq hq1 bits).ne']
  ring

/-- The contribution of a branch to transcript entropy includes its mass and its prefix bit. -/
private theorem transcriptKL_child (p q : ℝ) (b : Bool) (t : BernoulliPolicy)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    (t.transcripts.map fun w =>
      wordMass p (b :: w.1) * (Real.log (wordMass p (b :: w.1)) -
        Real.log (wordMass q (b :: w.1)))).sum =
      bitMass p b * ((Real.log (bitMass p b) - Real.log (bitMass q b)) + transcriptKL p q t) := by
  calc
    _ = (t.transcripts.map fun w => bitMass p b *
        (wordMass p w.1 * (Real.log (bitMass p b) - Real.log (bitMass q b)) +
          wordMass p w.1 * (Real.log (wordMass p w.1) - Real.log (wordMass q w.1)))).sum := by
      congr 1
      apply List.map_congr_left
      intro w _
      rw [prefix_log_weight p q b w.1 hp hp1 hq hq1]
      have hh : wordMass p (b :: w.1) = bitMass p b * wordMass p w.1 := rfl
      rw [hh]
      ring
    _ = _ := by
      rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_right,
        transcript_mass_sum p t, one_mul]
      rfl

/-- Wald's information identity for the actual stopped transcript of any finite policy. -/
public theorem transcriptKL_eq_expectedCost (p q : ℝ) (t : BernoulliPolicy)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    transcriptKL p q t = bitKL p q * expectedCost p t := by
  induction t with
  | answer b => simp [transcripts, wordMass, transcriptKL, expectedCost]
  | shot l r hl hr =>
    have hs : transcriptKL p q (.shot l r) =
        bitKL p q + bitMass p false * transcriptKL p q l +
          bitMass p true * transcriptKL p q r := by
      have h' : transcriptKL p q (.shot l r) =
          bitMass p false * ((Real.log (bitMass p false) - Real.log (bitMass q false)) +
            transcriptKL p q l) +
          bitMass p true * ((Real.log (bitMass p true) - Real.log (bitMass q true)) +
            transcriptKL p q r) := by
        unfold transcriptKL
        simp only [transcripts, List.map_append, List.map_map, List.sum_append, Function.comp_def]
        exact congrArg₂ (· + ·) (transcriptKL_child p q false l hp hp1 hq hq1)
          (transcriptKL_child p q true r hp hp1 hq hq1)
      rw [h']
      unfold bitKL
      ring
    rw [hs, expectedCost_shot, hl, hr]
    ring

end BernoulliPolicy
end QuantumMachineLearning.FiniteShotQuantumExpertRouting
