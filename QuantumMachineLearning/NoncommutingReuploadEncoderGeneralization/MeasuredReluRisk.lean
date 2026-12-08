module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredRisk
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ReluAngles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Explicit nonlinear risk for the measured two-upload model

Every selected row may be a finite ReLU network of a different width.
The upper bound contains its output-row budget and circuit Fourier mass,
but neither the encoder width nor the number of available angle rows.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

/-- The unit input-ball assumption controls the empirical scalar encoder
width by 2r times the root of the training sample count. -/
public theorem relu_ball_width {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) (hx : ∀ i, ‖x i‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    absoluteWidth (fun i => @reluValue E _ _ r (x i)) ≤ 2*r*Real.sqrt n := by
  apply (absoluteWidth_relu x hx hr).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => by gcongr; exact hx i)
    _ = _ := by simp

/-- Jointly fitted channels and nonlinear encoding rows on the same iid data.
The measured score inside the loss is a physical Heisenberg evaluation; the
gate-side certificate is its computed observable Fourier mass. -/
public theorem measured_relu_risk {X Θ A E : Type} [Fintype X] [DecidableEq X] [Nonempty Θ]
    [NormedRing A] [NormedAlgebra ℂ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m D : ℕ} (hn : 0<n) (law : FinDist X) (data : X → E) (hx : ∀ z, ‖data z‖ ≤ 1)
    {r t B : ℝ} (hr : 0≤r) (ht : 0<t) (hB : 0≤B) (row : Θ → Fin m → ReluAngle E r)
    (state : A →ₗ[ℂ] ℂ) (s : Θ → List (CircuitStep A m)) (o : A)
    (hm : ∀ θ, occurrenceMass t (measuredAtoms state (s θ) o) ≤ B)
    (hd : ∀ θ, ((s θ).map stepDegree).sum ≤ D)
    (loss : X → ℝ → ℝ) (hl : ∀ z q, loss z q ∈ Set.Icc 0 1)
    (hc : ∀ z q q', |loss z q - loss z q'| ≤ |q-q'|) (u : ℝ) (hu : 0<u) :
    let ρ := Real.exp (-t)
    let K := B*((1-ρ)⁻¹ + 8*r*ρ/(1-ρ)^2)/Real.sqrt n
    let f := fun θ z => loss z (state (evaluateCircuit
      (fun j => reluValue (data z) (row θ j)) (s θ) o)).re
    law.probEvent (fun x : Fin n → X => ∃ θ, 2*K+u < law.expect (f θ)-FinDist.avg (f θ) x) ≤
      Real.exp (-2*(n:ℝ)*u^2) := by
  let : Nonempty (ReluAngle E r) := ⟨⟨[], by simpa using hr⟩⟩
  let ρ := Real.exp (-t)
  have hh := measured_population_risk hn law (fun z => @reluValue E _ _ r (data z))
    row state s o ht hB hr (fun z h => reluValue_abs _ (hx z) h) hm hd
    (fun x : Fin n → X => relu_ball_width (fun i => data (x i)) (fun i => hx (x i)) hr)
    loss hl hc u hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have eqK : B*((1-ρ)⁻¹ * Real.sqrt n + (ρ/(1-ρ)^2)*(4*(2*r*Real.sqrt n)))/n =
      B*((1-ρ)⁻¹+8*r*ρ/(1-ρ)^2)/Real.sqrt n := by
    apply (div_eq_div_iff hn'.ne' hroot.ne').mpr
    conv_rhs => rw [← Real.sq_sqrt hn'.le]
    ring
  change law.probEvent (fun x : Fin n → X => ∃ θ, 2*(B*((1-ρ)⁻¹+8*r*ρ/(1-ρ)^2)/Real.sqrt n)+u <
    law.expect _ - FinDist.avg _ x) ≤ _
  rw [← eqK]
  exact hh

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
