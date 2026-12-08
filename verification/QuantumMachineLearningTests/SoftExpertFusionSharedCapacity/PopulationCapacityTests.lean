module

import QuantumMachineLearning.SoftExpertFusionSharedCapacity.PopulationCapacity
import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapProfile

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Classical
open QuantumMachineLearning.SoftExpertFusionSharedCapacity
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Actual finite population risk for a gate and paired experts jointly selected on the sample. -/
example {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    (p : FinDist X) {n : ℕ} (hn : 0 < n) (w : X → ℝ) (a b : S → X → ℝ)
    (hb : ∀ s x, |fused w a b s x| ≤ 1) (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hl : ∀ s x, loss x (fused w a b s x) ∈ Set.Icc 0 1)
    (hc : ∀ x u v, |loss x u-loss x v| ≤ L*|u-v|) (t : ℝ) (ht : 0 < t) :
    p.probEvent (fun s : Fin n → X => ∃ θ, 2*L*recordMean p
      (fun xs : Fin n → X => empiricalSignedComplexity (Set.range (fused w a b)) xs) + t <
      p.expect (fun x => loss x (fused w a b θ x)) -
        FinDist.avg (fun x => loss x (fused w a b θ x)) s) ≤ Real.exp (-2*(n:ℝ)*t^2) :=
  fused_population_upper p hn w a b hb loss L hL hl hc t ht

/-- The same finite class has a constant-probability lower bound on every input law. -/
example {X S : Type} [Fintype X] [Fintype S] [Nonempty S] (p : FinDist X) (f : S → X → ℝ)
    (hf : ∀ s x, |f s x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    let B := recordMean p (fun x : Fin n → X => empiricalSignedComplexity (Set.range f) x)
    (1:ℝ)/24 ≤ (fairLabelLaw p).probEvent (fun s : Fin n → X × Bool =>
      (B + 1/Real.sqrt n)/120 ≤ affineWorst f s) := affine_population_lower p f hf hn

/-- Every test of the two soft gate distributions agrees. -/
example {d : ℕ} (hd : 0 < d) (u v : ℝ) (φ : ℝ → ℝ) :
    (swapLaw d hd).expect (fun x => φ (swappedGate u v x)) =
    (swapLaw d hd).expect (fun x => φ (swappedGate v u x)) := gate_law_eq hd u v φ

/-- Both expected gap bounds involve the realized shared-expert class on the given finite law. -/
example {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (u v : ℝ) (hu : 0 ≤ 2*u-1) :
    let h (p : ℝ) := min ((n:ℝ)*p) (Real.sqrt ((n:ℝ)*p))
    let T := (h (1/2) + (2*u-1)*d*h (1/(2*d))) / (2*n)
    let D := recordMean (fairLabelLaw (swapLaw d hd)) (swapGap (n:=n) u v)
    T/2 ≤ D ∧ D ≤ T := swap_expected_profile hd hn u v hu

#print axioms affine_population_lower
#print axioms fused_population_upper
#print axioms gate_law_eq
#print axioms swapped_empirical_gap
#print axioms swap_expected_profile
