import QuantumMachineLearning.SoftExpertFusionSharedCapacity.SampleSaving

open QuantumMachineLearning.SoftExpertFusionSharedCapacity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- Actual probabilities under the same labeled law compare the tied and free sample
requirements at a common error tolerance and common confidence 1-1/136. -/
example {k n : ℕ} (hk : 2 ≤ k) (hd : k^2 ≤ n) (eps : ℝ) (he : 0 < eps) :
    let u := 1/2+1/(4*(k:ℝ))
    let v := (3:ℝ)/4
    let q := fairLabelLaw (swapLaw (k^2) (by positivity))
    let free (xs : Fin n → Option (Fin (k^2)) × Bool) := sSup (Set.range fun t =>
      signGain xs (fused (swappedGate u v) (fun q => addressedFirst q.1) releasedSecond t))
    ((102/eps)^2 ≤ (n:ℝ) → q.probEvent (fun xs : Fin n → Option (Fin (k^2)) × Bool =>
      eps < swapGap u v xs) ≤ 1/136) ∧
    (q.probEvent (fun xs => eps < free xs) ≤ 1/136 → ((1+k)/(16*eps))^2 ≤ (n:ℝ)) :=
  tied_saves_samples hk hd eps he

#print axioms tied_saves_samples
