module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.PhysicalReadout

set_option autoImplicit false
set_option warningAsError true

/-!
# Local CPTP budgets imply population generalization after joint training

The quantum register, Kraus channels, input density, measured observable,
and nonlinear classical functions in the probability statement are the ones
used to compute the certificate. Wire count is used only for an intermediate
degree cutoff, which does not appear in the risk bound.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder Classical

variable {W : Type} [Fintype W] [DecidableEq W] {m k : ℕ}

/-- A finite intermediate degree cutoff is automatic on every finite-width
model with a bounded number of data layers. -/
public theorem physical_degree_cutoff (s : List (PhysicalStep W m k)) :
    ((physicalLayout s).map stepDegree).sum ≤ layerCount s * Fintype.card W := by
  induction s with
  | nil => simp [physicalLayout,layerCount]
  | cons g s ih =>
    cases g with
    | gate => simpa [physicalLayout,layerCount,stepDegree] using ih
    | upload b j ws hn =>
      have he (ls : List W) : ((uploadLayout b j ls).map stepDegree).sum = ls.length := by
        induction ls with
        | nil => rfl
        | cons a ls iw =>
          change 1 + ((uploadLayout b j ls).map stepDegree).sum = ls.length+1
          omega
      simp only [physicalLayout,List.map_append,List.sum_append,he,layerCount,Nat.add_mul,one_mul]
      have hlen := hn.length_le_card
      omega

/-- On a general input probability law with same-sample postselection of
all gates and ReLU rows, the Born risk certificate depends on arity k,
readout support S, upload depth L, local diamond budget B and row budget r.
All norm, support, density and degree estimates refer to the actual circuit. -/
public theorem local_cptp_population {X Θ E : Type} [MeasurableSpace X] [PseudoMetricSpace Θ]
    [TopologicalSpace.SeparableSpace Θ] [Nonempty Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0<n)
    (data : X → E) (hx : ∀ z, ‖data z‖ ≤ 1) {r t B : ℝ}
    (hr : 0≤r) (ht : 0<t) (row : Θ → Fin m → ReluAngle E r)
    (ρ o : WireMatrix W) (hp : ρ.PosSemidef) (hρ : ρ.trace=1) (S : Finset W)
    (ho : o ∈ onSupport S) (hone : ‖o‖≤1) (s : Θ → List (PhysicalStep W m k))
    (L : ℕ) (hl : ∀ θ, layerCount (s θ) ≤ L) (hb : ∀ θ, comparisonBudget (s θ) ≤ B)
    (loss : X → ℝ → ℝ) (lip : ℝ) (hL : 0≤lip) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => (stateTrace ρ (evaluateCircuit (fun j => reluValue (data z) (row θ j))
      (physicalLayout (s θ)) o)).re
    let g := fun θ z => loss z (f θ z)
    let C := 1+2*Real.exp t
    let M := (C^L)^S.card * Real.exp (((C^L)^(k-1))*B)
    let a := Real.exp (-t)
    let K := M*((1-a)⁻¹ + 8*r*a/(1-a)^2)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z v w, |loss z v - loss z w| ≤ lip*|v-w|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*lip*K+u <
      (∫ z, g θ z ∂μ)-FinDist.avg (g θ) x} ≤ Real.exp (-2*(n:ℝ)*u^2) := by
  intro f g C M a K hf hg hgb hc hlip
  have cm : 0≤M := by dsimp [M,C]; positivity
  have mass (θ) := local_born_mass (s θ) t ht.le ρ o hp hρ S ho hone L (hl θ) B (hb θ)
  have degree (θ) := (physical_degree_cutoff (s θ)).trans (Nat.mul_le_mul_right (Fintype.card W) (hl θ))
  exact measured_relu_general_law μ hn data hx hr ht cm row (stateTrace ρ) (fun θ => physicalLayout (s θ))
    o mass degree loss lip hL u hu hf (fun θ _ => physical_score_bounded (s θ) _ ρ o hp hρ hone)
    hg hgb hc hlip

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
