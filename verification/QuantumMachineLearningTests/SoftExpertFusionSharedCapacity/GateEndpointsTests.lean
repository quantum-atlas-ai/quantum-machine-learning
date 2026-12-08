import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapSeparation
import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateEndpoints

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The one-qubit Born output of both experts is used inside the optimized loss. -/
example {d n : ℕ} (hn : 0 < n) (u v : ℝ) (h : 0 ≤ 2*u-1)
    (xs : Fin n → Option (Fin d) × Bool) :
    sSup (Set.range fun s : Option (Fin d) → Bool =>
      1/2 - FinDist.avg (fun z : Option (Fin d) × Bool => signLoss
        (fused (swappedGate u v) (fun t x => signGateZ (t x)) secondZ s z.1) z.2) xs) =
    (|cellCount xs none|+(2*u-1)*∑ j : Fin d, |cellCount xs (some j)|)/(2*n) :=
  quantum_swap_gap hn u v h xs

/-- Ratio of actual mean loss gaps for a pair of strictly soft gates on the same law. -/
example {k n : ℕ} (hk : 2 ≤ k) (hd : k^2 ≤ n) :
    let low := 1/2+1/(4*(k:ℝ))
    let high := (3:ℝ)/4
    let p := fairLabelLaw (swapLaw (k^2) (by positivity))
    let Dₗ := recordMean p (swapGap (n:=n) low high)
    let Dₕ := recordMean p (swapGap (n:=n) high low)
    0 < low ∧ low < high ∧ high < 1 ∧ 0 < Dₗ ∧ (k:ℝ)/12*Dₗ ≤ Dₕ ∧ Dₕ ≤ k*Dₗ :=
  equal_law_gap_ratio hk hd

/-- Releasing the second expert's rare-address signs gives exactly the unit-amplitude
sample gap, with a fixed-confidence guarantee on the full dimension-dependent scale. -/
example {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (u v : ℝ) (hu : u ∈ Set.Icc 0 1) :
    (1:ℝ)/68 ≤ (fairLabelLaw (swapLaw d hd)).probEvent (fun xs : Fin n → Option (Fin d) × Bool =>
      (1/Real.sqrt n+min 1 (Real.sqrt ((d:ℝ)/n)))/16 ≤
      sSup (Set.range fun t : (Option (Fin d) → Bool) × (Fin d → Bool) =>
        signGain xs (fused (swappedGate u v) (fun q => addressedFirst q.1) releasedSecond t))) := by
  simp_rw [untied_gap u v hu]
  simpa only [show (2:ℝ)*1-1 = 1 by norm_num,one_mul] using
    swap_gap_const_probability hd hn 1 v (by norm_num) (by norm_num)

#print axioms quantum_swap_gap
#print axioms secondGate_unitary
#print axioms gate_marginal
#print axioms constant_gate_mean_gap
#print axioms hard_gate_pooled
#print axioms untied_gap
#print axioms swap_gap_const_probability
#print axioms equal_law_gap_ratio
