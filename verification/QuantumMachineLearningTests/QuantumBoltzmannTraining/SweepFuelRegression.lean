import QuantumMachineLearning.QuantumBoltzmannTraining.SweepFuel

/-! Strict consumer for the round-57 fuel bound (the research draft): the
abstract core `FuelMachine` (curvature `Λ`, band `R' - binf > 0`, potential budget `V₀`, move
magnitudes `mag` with the fuel bookkeeping `hfuel`), the per-sweep total movement `sweepMag`, the
total fuel bound `total_fuel`, the pigeonhole selection `exists_small_sweep`, the end-of-sweep
residual bound `residual_at_best_sweep`, and the abstract Theorem 57.3 (i)-(ii) `fuel_bound`. Each
`example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.SweepFuelRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example {m : ℕ} (Λ R' binf V₀ : ℝ) (hΛ : 0 < Λ) (hgap : 0 < R' - binf) (hV : 0 ≤ V₀)
    (mag : ℕ → ℕ → ℝ) (hmagnonneg : ∀ k j, 0 ≤ mag k j)
    (hfuel : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, ∑ j ∈ Finset.range m, mag k j * (R' - binf) / Λ) ≤ V₀) :
    FuelMachine m :=
  { Λ, R', binf, V₀, hΛ, hgap, hV, mag, hmagnonneg, hfuel }

example {m : ℕ} (h : FuelMachine m) (k : ℕ) :
    h.sweepMag k = ∑ j ∈ Finset.range m, h.mag k j := by
  simp only [FuelMachine.sweepMag]

example {m : ℕ} (h : FuelMachine m) (K : ℕ) :
    (∑ k ∈ Finset.range K, h.sweepMag k) ≤ h.Λ * h.V₀ / (h.R' - h.binf) :=
  h.total_fuel K

example {m : ℕ} (h : FuelMachine m) {K : ℕ} (hK : 0 < K) :
    ∃ k < K, h.sweepMag k ≤ h.Λ * h.V₀ / ((h.R' - h.binf) * K) :=
  h.exists_small_sweep hK

example {m : ℕ} (h : FuelMachine m) {Λ_off B : ℝ} (hΛoff : 0 ≤ Λ_off) {k : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j < m, |f j| ≤ B + h.mag k j + (Λ_off / h.Λ) * ∑ l ∈ Finset.range m, h.mag k l) :
    ∀ j < m, |f j| ≤ B + (1 + Λ_off / h.Λ) * h.sweepMag k :=
  h.residual_at_best_sweep hΛoff hf

example {m : ℕ} (h : FuelMachine m) {Λ_off B margin : ℝ} (hΛoff : 0 ≤ Λ_off)
    (hmargin : 0 < margin) {K : ℕ} (hK : 0 < K)
    (hKe : (1 + Λ_off / h.Λ) * (h.Λ * h.V₀ / (h.R' - h.binf)) / margin ≤ K)
    {f : ℕ → ℕ → ℝ}
    (hf : ∀ k < K, ∀ j < m, |f k j| ≤ B + h.mag k j + (Λ_off / h.Λ) * h.sweepMag k) :
    ∃ k < K, ∀ j < m, |f k j| ≤ B + margin :=
  h.fuel_bound hΛoff hmargin hK hKe hf

end QuantumMachineLearningTests.QuantumBoltzmannTraining.SweepFuelRegression
