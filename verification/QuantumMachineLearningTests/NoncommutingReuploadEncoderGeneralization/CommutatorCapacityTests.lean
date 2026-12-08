module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CommutatorCapacity
import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.PhysicalRisk

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped Matrix.Norms.L2Operator ComplexOrder Classical

/-- One actual trainable bank crosses two uses of one selected classical
function. Individual commutator norms are summed on the full register. -/
example {W X H Θ : Type} [Fintype W] [DecidableEq W] [Nonempty H] [Nonempty Θ]
    {n D : ℕ} (hn : 0<n) (x : Fin n → X) (v : X → H → ℝ) (row : Θ → H)
    (s : Θ → List (CircuitStep (WireMatrix W) 2)) (B : Θ → WireMatrix W →L[ℂ] WireMatrix W)
    (ρ o : WireMatrix W) (hp : ρ.PosSemidef) (hρ : ρ.trace=1)
    {t M K : ℝ} (ht : 0<t) (hM : 0≤M) (hK : 0≤K)
    (hv : ∀ i h, |v (x i) h|≤M) (hd : ∀ θ, ((s θ).map stepDegree).sum ≤ D)
    (budget : ∀ θ, ((advanceMaps (s θ) [(LinearMap.id,0)]).map fun a =>
      Real.exp (t*occurrenceDegree a.2)*‖B θ*a.1.toContinuousLinearMap-a.1.toContinuousLinearMap*B θ‖).sum*‖o‖≤K) :
    let a := Real.exp (-t)
    let z := fun θ y (_ : Fin 2) => v y (row θ)
    empiricalSignedComplexity (Set.range (fun θ y =>
      (stateTrace ρ (B θ (evaluateCircuit (z θ y) (s θ) o))).re -
      (stateTrace ρ (evaluateCircuit (z θ y) (s θ) (B θ o))).re)) x ≤
      K*((1-a)⁻¹*Real.sqrt n+(a/(1-a)^2)*(4*absoluteWidth (fun i => v (x i))))/n :=
  commutator_capacity hn x v (fun θ _ => row θ) s B (stateTrace ρ) (stateTrace_bound ρ hp hρ)
    o ht hM hK hv hd budget

#print axioms physical_upload_modes
#print axioms defectAtoms_exact
#print axioms defectAtoms_mass
#print axioms commutator_capacity

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
