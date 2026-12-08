module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.RegionalSignLower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators Classical
open QuantumMachineLearning.HybridExpertFusionSampleComplexity

/-- On any finite labelled sample, the shared-coordinate class attains the sum of absolute counts. -/
example {X A : Type} [Fintype A] [DecidableEq A] {N : ℕ} (hN : 0 < N)
    (address : X → A) (orient : X → Bool) (sample : Fin N → X) (label : Fin N → Bool) :
    ∃ parameter : A → Bool,
      (1 : ℝ) / 2 - empiricalLoss address orient parameter sample label =
        (∑ a, |signedCount address orient sample label a|) / (2 * (N : ℝ)) :=
  (finite_gap_attained hN address orient sample label).1

example (h : Unit → Bool) : pairedRoute h ((), false) = !(pairedRoute h ((), true)) :=
  pairedRoute_compl h ()

/-- Two identical positive labels cancel when the pair inputs have opposite orientations. -/
example : signedCount (X := Fin 2) (A := Unit) (fun _ => ()) (fun i => decide (i.val = 0))
    (fun i => i) (fun _ => true) () = 0 := by
  norm_num [signedCount, signValue, Fin.sum_univ_two]

#print axioms finite_gap_attained
#print axioms pairedRoute_compl

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The bound applies to the same signed count whose sign is selected by the empirical optimizer. -/
example {X A : Type} [Fintype X] [DecidableEq A] (p : FinDist X) (address : X → A)
    (orientation : X → Bool) (a : A) (n : ℕ) :
    let μ := (n : ℝ) * addressMass p address a
    let count (s : Fin n → X × Bool) :=
      signedCount address orientation (fun i => (s i).1) (fun i => (s i).2) a
    recordMean (fairLabelLaw p) (fun s => count s ^ 2) = μ ∧
      recordMean (fairLabelLaw p) (fun s => count s ^ 4) ≤ μ + 3 * μ ^ 2 :=
  signedCount_second_and_fourth p address orientation a n

#print axioms signedCount_second_and_fourth

/-- Shared coordinates are charged once in the global expected gap. -/
example {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    (p : FinDist X) (hn : 0 < n) (address : X → A) (orientation : X → Bool) :
    (∑ a, min ((n : ℝ) * addressMass p address a)
        (Real.sqrt ((n : ℝ) * addressMass p address a))) / (4 * (n : ℝ)) ≤
      recordMean (fairLabelLaw p) (sampleGap address orientation : (Fin n → X × Bool) → ℝ) :=
  expected_sampleGap_lower p hn address orientation

#print axioms expected_sampleGap_lower

/-- Confidence is for the attained gap on the very records used to build the optimizer. -/
example {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    (p : FinDist X) (hn : 0 < n) (address : X → A) (orient : X → Bool) :
    (1 : ℝ) / 20 ≤ (fairLabelLaw p).probEvent (fun s : Fin n → X × Bool =>
      saturationProfile p address n / 8 ≤ sampleGap address orient s) :=
  saturationProfile_prob_lower p hn address orient

#print axioms halfMean_prob_lower
#print axioms sampleGap_bounded_replacement
#print axioms saturationProfile_prob_lower

/-- Each region keeps its prescribed mass and pays its own capacity only within that region. -/
example {J : Type} [Fintype J] (p : FinDist J) (d : J → ℕ) (hd : ∀ j, 0 < d j)
    {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 20 ≤ (fairLabelLaw (regionalLaw p d hd)).probEvent
      (fun s : Fin n → (Σ j, Fin (d j)) × Bool =>
        (∑ j, min (p.prob j) (Real.sqrt (p.prob j * (d j : ℝ) / (n : ℝ)))) / 8 ≤
          sampleGap id (fun _ => true) s) :=
  regional_attainable_gap_lower p d hd hn

#print axioms regional_attainable_gap_lower
