import QuantumMachineLearning.SoftExpertFusionSharedCapacity.OptimalDensity

open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The same least integer controls the upper bound and is forced by one strictly
soft witness supported on a subfamily of the prescribed support. -/
example {d : ℕ} (E : Finset (Finset (Fin d))) (hE : E.Nonempty) (h : ∀ e ∈ E, e.Nonempty) :
    supportsLoad E (leastLoad E h) ∧
    ∃ F : Finset (Finset (Fin d)), F ⊆ E ∧ F.Nonempty ∧ ∃ z : Finset (Fin d) → ℝ,
      (∀ s x, |signedExpert F z s x| ≤ 1) ∧ ∀ {n : ℕ} (_hn : 0 < n) (x : Fin n → Bool),
        let H := (∑ e ∈ F, Real.sqrt (∑ i, (witnessAmplitude (x i)*z e/signingScale F)^2))/n
        let R := empiricalSignedComplexity (Set.range (fused witnessGate
          (signedExpert F z) (fun s y => -(signedExpert F z s y)))) x
        0 < R ∧ Real.sqrt (leastLoad E h)/4 ≤ H/R :=
  ⟨leastLoad_feasible E h,optimal_density_witness E hE h⟩

#print axioms leastLoad_feasible
#print axioms optimal_density_witness
