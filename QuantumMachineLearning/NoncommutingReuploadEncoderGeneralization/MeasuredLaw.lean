module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredReluRisk
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.SeparableRisk

set_option autoImplicit false
set_option warningAsError true

/-!
# Width-independent measured-circuit risk on a general input law

Both the geometry of the encoder and the symbolic coefficient mass constrain
every finite subset of the training class. Separability and continuity of the
bounded losses lift the same confidence price to arbitrary parameter choices
on the original data law.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory
open scoped Classical

/-- The full Heisenberg-score class has a deterministic nonlinear Fourier
width bound on every record, including every finite restriction of the
potentially infinite set of trainable gates and encoders. -/
public theorem measured_record_bound {X Θ H A : Type} [Nonempty Θ] [Nonempty H]
    [NormedRing A] [NormedAlgebra ℂ A] {n m D : ℕ} (hn : 0<n) (x : Fin n → X)
    (v : X → H → ℝ) (row : Θ → Fin m → H) (state : A →ₗ[ℂ] ℂ)
    (s : Θ → List (CircuitStep A m)) (o : A) {M t B : ℝ}
    (ht : 0<t) (hB : 0≤B) (hM : 0≤M) (hv : ∀ i h, |v (x i) h| ≤ M)
    (hm : ∀ θ, occurrenceMass t (measuredAtoms state (s θ) o) ≤ B)
    (hd : ∀ θ, ((s θ).map stepDegree).sum ≤ D) :
    let ρ := Real.exp (-t)
    let f := fun θ z => (state (evaluateCircuit (fun j => v z (row θ j)) (s θ) o)).re
    empiricalSignedComplexity (Set.range f) x ≤
      B*((1-ρ)⁻¹*Real.sqrt n + (ρ/(1-ρ)^2)*(4*absoluteWidth (fun i => v (x i))))/n := by
  have hdeg (θ : Θ) (a : ℂ × (Fin m → ℤ)) (h : a ∈ measuredAtoms state (s θ) o) :
      occurrenceDegree a.2 ≤ D :=
    (measuredAtoms_degree state (s θ) o a h).trans (by exact_mod_cast hd θ)
  simpa only [measuredAtoms_exact] using empirical_occurrence_nonlinear hn x v row
    (fun θ => measuredAtoms state (s θ) o) ht hB hM hv hm hdeg

/-- For any probability law on a measurable labeled input space, training on
the same observations may choose all the ReLU rows and quantum gates. The
score is bounded expectation readout, the loss has the stated Lipschitz
constant, and the confidence penalty is independent of both widths. -/
public theorem measured_relu_general_law {X Θ A E : Type} [MeasurableSpace X]
    [PseudoMetricSpace Θ] [TopologicalSpace.SeparableSpace Θ] [Nonempty Θ]
    [NormedRing A] [NormedAlgebra ℂ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] {n m D : ℕ} (hn : 0<n)
    (data : X → E) (hx : ∀ z, ‖data z‖ ≤ 1) {r t B : ℝ}
    (hr : 0≤r) (ht : 0<t) (hB : 0≤B) (row : Θ → Fin m → ReluAngle E r)
    (state : A →ₗ[ℂ] ℂ) (s : Θ → List (CircuitStep A m)) (o : A)
    (hm : ∀ θ, occurrenceMass t (measuredAtoms state (s θ) o) ≤ B)
    (hd : ∀ θ, ((s θ).map stepDegree).sum ≤ D)
    (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0≤L) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => (state (evaluateCircuit (fun j => reluValue (data z) (row θ j)) (s θ) o)).re
    let g := fun θ z => loss z (f θ z)
    let ρ := Real.exp (-t)
    let K := B*((1-ρ)⁻¹ + 8*r*ρ/(1-ρ)^2)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ z, |f θ z| ≤ 1) →
    (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z a b, |loss z a - loss z b| ≤ L*|a-b|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*L*K+u <
      (∫ z, g θ z ∂μ)-FinDist.avg (g θ) x} ≤ Real.exp (-2*(n:ℝ)*u^2) := by
  intro f g ρ K hf fb hg hb hc lip
  let : Nonempty (ReluAngle E r) := ⟨⟨[], by simpa using hr⟩⟩
  apply separable_population_upper μ hn f hf fb loss L hL hg hb hc lip _ u hu
  intro k ids xs
  let v := fun z => @reluValue E _ _ r (data z)
  have h := measured_record_bound hn xs v (fun i => row (ids i)) state (fun i => s (ids i))
    o ht hB hr (fun j h => reluValue_abs _ (hx (xs j)) h) (fun i => hm (ids i)) (fun i => hd (ids i))
  have hW := relu_ball_width (fun i => data (xs i)) (fun i => hx (xs i)) hr
  have hρ : 0 ≤ ρ := (Real.exp_pos _).le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  refine h.trans ?_
  calc
    _ ≤ B*((1-ρ)⁻¹ * Real.sqrt n + (ρ/(1-ρ)^2)*(4*(2*r*Real.sqrt n)))/n := by
      gcongr
    _ = K := by
      apply (div_eq_div_iff hn'.ne' hs.ne').mpr
      conv_rhs => rw [← Real.sq_sqrt hn'.le]
      ring

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
