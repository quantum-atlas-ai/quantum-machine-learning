module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.RegisterReadout
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
set_option warningAsError true

/-!
# Product-state Born readout equals the reset recurrence

The initial density matrix is an outer product, with all coherent
off-diagonal amplitudes, on the rotated controls and the zero target.
Only the proved diagonal form of the final Heisenberg observable allows
its expectation to be computed from the single-wire occupation law.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

/-- Computational amplitude of all controls in a product of Y-rotated zero states. -/
@[expose] public noncomputable def controlAmplitude {m : ℕ} (θ : Fin m → ℝ) (u : Fin m → Bool) : ℝ :=
  ∏ j, if u j then Real.sin (θ j/2) else Real.cos (θ j/2)

/-- Full outer-product input density, including the target in zero and all
coherences between distinct control words. -/
@[expose] public noncomputable def preparedDensity {m : ℕ} (θ : Fin m → ℝ) :
    Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ := fun i j =>
  if !i.2 && !j.2 then ((controlAmplitude θ i.1 * controlAmplitude θ j.1 : ℝ) : ℂ) else 0

/-- Squaring the product amplitudes produces the product measurement law. -/
public theorem controlAmplitude_sq {m : ℕ} (θ : Fin m → ℝ) (u : Fin m → Bool) :
    controlAmplitude θ u ^ 2 = (independentSampleLaw fun j => controlLaw (θ j)).prob u := by
  unfold controlAmplitude
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  cases h : u j <;> simp [controlLaw]

/-- Actual trace expectation on the coherent input for any diagonal operator. -/
public theorem born_diagonal {m : ℕ} (θ : Fin m → ℝ) (z : (Fin m → Bool) × Bool → ℝ) :
    (Matrix.trace (preparedDensity θ * Matrix.diagonal (fun i => (z i:ℂ)))).re = preparedMean θ z := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
    Fintype.sum_prod_type]
  change (∑ u, ∑ b : Bool, ((preparedDensity θ (u,b) (u,b)) * (z (u,b) : ℂ)).re) = _
  simp [preparedDensity, ← Complex.ofReal_mul, ← sq, controlAmplitude_sq,
    preparedMean, FinDist.expect]

/-- The input density has trace one, including for an empty control register. -/
public theorem preparedDensity_trace {m : ℕ} (θ : Fin m → ℝ) :
    (Matrix.trace (preparedDensity θ)).re = 1 := by
  have h := born_diagonal θ (fun _ => 1)
  simpa [preparedMean, FinDist.expect, FinDist.sum_one] using h

/-- The declared schedule specifies the active control for each matrix channel.
Using a fresh wire per gate is one legal special case. -/
@[expose] public def addressSchedule {E : Type*} {m : ℕ} (gs : Fin m → ResetGate E) (js : List (Fin m)) :
    List (((Fin m → Bool) → Bool) × ResetGate E) :=
  js.map fun j => (fun u => u j, gs j)

/-- The full Born trace of either gate order on the product input equals the
same scalar recursion used in the statistical theorem, for any number of
wires, probabilities and linear encoder rows. -/
public theorem registerBorn_eq_resetScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (gs : Fin m → ResetGate E) (js : List (Fin m)) (b : Bool) (x : E) :
    let θ := fun j => inner ℝ (if b then (gs j).first + (gs j).second else (gs j).first) x
    (Matrix.trace (preparedDensity θ * registerPullBank (addressSchedule gs js)
      (Matrix.diagonal fun i => (spinZ i.2 : ℂ)))).re = resetScore b x (js.map gs) := by
  intro θ
  rw [registerPullBank_diagonal (addressSchedule gs js) (fun i => spinZ i.2), born_diagonal]
  have hi (a : ((Fin m → Bool) → Bool) × ResetGate E) (ha : a ∈ addressSchedule gs js) :
      preparedMean θ (fun i => spinZ (a.1 i.1)) =
        Real.cos (inner ℝ (if b then a.2.first + a.2.second else a.2.first) x) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact preparedMean_control θ j
  simpa [addressSchedule, Function.comp_def] using
    diagSchedule_readout (addressSchedule gs js) b x (preparedMean θ) (preparedMean_target θ) hi

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
