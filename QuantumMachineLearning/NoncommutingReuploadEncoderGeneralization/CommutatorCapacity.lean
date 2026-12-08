module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredCommutator
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredRisk

set_option autoImplicit false
set_option warningAsError true

/-!
# A statistical cost for the bank that is moved

The empirical class here is the measured difference of the two physical
orders for the *same* trainable gate bank, upload schedule and encoder rows.
The commutator is computed on the actual upload coefficient maps. A zero
defect gives zero capacity, including for a nontrivial trainable bank.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped Classical
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}

/-- Each noncommutation coefficient inherits the actual upload schedule's
finite degree bound. No restriction on the marked gate's operator is needed. -/
public theorem defectAtoms_degree (state : A →ₗ[ℂ] ℂ) (B : A →ₗ[ℂ] A)
    (s : List (CircuitStep A m)) (o : A) (a : ℂ × (Fin m → ℤ))
    (ha : a ∈ defectAtoms state B (advanceMaps s [(LinearMap.id,0)]) o) :
    occurrenceDegree a.2 ≤ ((s.map stepDegree).sum : ℕ) := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  have hm : (u.1 (0:A),u.2) ∈ applyMaps (advanceMaps s [(LinearMap.id,0)]) (0:A) :=
    List.mem_map.mpr ⟨u,hu,rfl⟩
  rw [advanceMaps_apply] at hm
  have hm' : (state (u.1 0),u.2) ∈ measuredAtoms state s 0 :=
    List.mem_map.mpr ⟨_,hm,rfl⟩
  exact measuredAtoms_degree state s 0 (state (u.1 0),u.2) hm'

/-- Uniform signed complexity controlled by the actual marked operator
commutators. With a fixed circuit for each order and the data upload gates
grouped into one movable block, all parameter choices are simultaneous. -/
public theorem commutator_capacity [FiniteDimensional ℂ A] {X H Θ : Type} [Nonempty H] [Nonempty Θ]
    {n D : ℕ} (hn : 0<n) (x : Fin n → X) (v : X → H → ℝ) (row : Θ → Fin m → H)
    (s : Θ → List (CircuitStep A m)) (B : Θ → A →L[ℂ] A) (state : A →ₗ[ℂ] ℂ)
    (hs : ∀ u, ‖state u‖≤‖u‖) (o : A) {t M K : ℝ} (ht : 0<t) (hM : 0≤M) (hK : 0≤K)
    (hv : ∀ i h, |v (x i) h|≤M) (hd : ∀ θ, ((s θ).map stepDegree).sum ≤ D)
    (budget : ∀ θ, ((advanceMaps (s θ) [(LinearMap.id,0)]).map fun a =>
      Real.exp (t*occurrenceDegree a.2)*‖B θ*a.1.toContinuousLinearMap-a.1.toContinuousLinearMap*B θ‖).sum*‖o‖≤K) :
    let ρ := Real.exp (-t)
    let z := fun θ y j => v y (row θ j)
    empiricalSignedComplexity (Set.range (fun θ y =>
      (state (B θ (evaluateCircuit (z θ y) (s θ) o))).re -
      (state (evaluateCircuit (z θ y) (s θ) (B θ o))).re)) x ≤
      K*((1-ρ)⁻¹*Real.sqrt n + (ρ/(1-ρ)^2)*(4*absoluteWidth (fun i => v (x i))))/n := by
  intro ρ z
  let p := fun θ => defectAtoms state (B θ).toLinearMap (advanceMaps (s θ) [(LinearMap.id,0)]) o
  have hm (θ) : occurrenceMass t (p θ)≤K := (defectAtoms_mass state hs _ _ o t).trans (budget θ)
  have hd' (θ) a (ha : a ∈ p θ) :
      occurrenceDegree a.2 ≤ D := (defectAtoms_degree state _ _ o a ha).trans (by exact_mod_cast hd θ)
  have h := empirical_occurrence_nonlinear hn x v row p ht hK hM hv hm hd'
  simpa only [p,defectAtoms_exact,ρ,z,ContinuousLinearMap.coe_coe] using h

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
