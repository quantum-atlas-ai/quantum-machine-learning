module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.BornCapacity

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

/-- A repeated input angle can be uploaded twice on every actual chosen wire.
The exact complex Born trace uses the full coherent initial density. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (p : Fin m → ℝ) (w : Fin m → E) (js : List (Fin m)) (b : Bool) (x : E) :
    let gs := fun j => (⟨p j,w j,w j⟩ : ResetGate E)
    let θ := fun j => inner ℝ (if b then w j + w j else w j) x
    (Matrix.trace (preparedDensity θ * registerPullBank (addressSchedule gs js)
      (Matrix.diagonal fun i => (spinZ i.2 : ℂ)))).re = resetScore b x (js.map gs) :=
  registerBorn_eq_resetScore (fun j : Fin m => (⟨p j,w j,w j⟩ : ResetGate E)) js b x

/-- Both bounds now concern full measured circuits, uniformly in the chosen
gates and rows rather than an independent surrogate score. -/
example {ι : Type*} [Fintype ι] (m : ℕ) {B r : ℝ} (hB : 0≤B) (hr : Real.pi/2 ≤ r)
    {n : ℕ} (hn : 0<n) (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1)
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    let scores := bornOrderClass (EuclideanSpace ℝ ι) (m+1) B r
    QuantumMachineLearning.HybridNeuralEncoderGeneralization.empiricalSignedComplexity scores x ≤
      ((Real.exp (2*r)+Real.exp (2*(r+r)))*min 1 B) * Real.sqrt ((1-(2:ℝ)⁻¹^2)⁻¹)/Real.sqrt n ∧
    ((min 1 B/2)*Real.sqrt ((n:ℝ)/3))/n ≤
      QuantumMachineLearning.HybridNeuralEncoderGeneralization.empiricalSignedComplexity
        scores (fun _ : Fin n => u) :=
  bornOrderClass_bounds m hB hr (by norm_num : (1:ℝ)<2) hn x hx u hu

#print axioms bornOrderClass_bounds
#print axioms preparedDensity_psd
#print axioms registerPullBank_diagonal
#print axioms controlLaw_Z
#print axioms preparedDensity_trace
#print axioms registerBorn_eq_resetScore

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
