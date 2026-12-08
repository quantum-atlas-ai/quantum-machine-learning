module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.WholeResetScore

set_option autoImplicit false
set_option warningAsError true

/-!
# One jointly trainable experiment for risk, positive signal and state covering

Every control has an independently trainable slope reused in the two uploads.
One gate has an independently trainable reset-and-copy probability. Its wire
and the other control slots are fixed for every width. All comparisons use
the complete interleaved target Z score of this single model.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Matrix MeasureTheory
open scoped Classical

/-- Trainable channel probability and independent, twice-used scalar slopes. -/
public abbrev ResetSettings (m : ℕ) := Set.Icc (0:ℝ) 1 × (Fin m → Set.Icc (0:ℝ) (Real.pi/2))

/-- All physically labeled controls, with a common distinguished active slot. -/
@[expose] public noncomputable def allSlots {m : ℕ} (j : Fin m) : List (Fin m) :=
  j :: (Finset.univ.erase j).toList

variable {ι : Type} [Fintype ι]

/-- All rows vary independently in a shared fixed direction. The active
channel probability varies on [0,1]; each inactive operation is identity. -/
@[expose] public noncomputable def fittedBank {m : ℕ} (j : Fin m) (v : EuclideanSpace ℝ ι)
    (θ : ResetSettings m) (i : Fin m) : ResetGate (EuclideanSpace ℝ ι) :=
  ⟨if i=j then θ.1 else 0, (θ.2 i:ℝ) • v, (θ.2 i:ℝ) • v⟩

/-- The first layer of the actual fitted bank at the unit input. -/
@[expose] public noncomputable def firstDensity {m : ℕ} (j : Fin m) (v : EuclideanSpace ℝ ι)
    (θ : ResetSettings m) := preparedDensity (fun i => inner ℝ (fittedBank j v θ i).first v)

/-- One endpoint setting per word, at a common legal nonzero gate probability. -/
@[expose] public noncomputable def binarySetting {m : ℕ} (b : Fin m → Bool) : ResetSettings m :=
  (⟨1,by norm_num⟩,fun i => ⟨if b i then Real.pi/2 else 0,by cases b i <;> simp <;> positivity⟩)

/-- The endpoint preparations whose state cover is counted occur in the
same bank with the same declared active channel and hidden slopes. -/
public theorem firstDensity_binary {m : ℕ} (j : Fin m) (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (b : Fin m → Bool) : firstDensity j v (binarySetting b) = binaryPreparation b := by
  unfold firstDensity binaryPreparation
  congr 1
  funext i
  cases h : b i <;> simp [fittedBank,binarySetting,h,real_inner_smul_left,hv]

/-- A trace-norm cover of the actual trainable first layer pays for all its
independent slopes, on the same unit example where signal is tested. -/
public theorem fittedBank_cover {m : ℕ} {C : Type} [Fintype C] (j : Fin m)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (c : C → Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ)
    (cover : ∀ θ, ∃ a, (firstDensity j v θ-c a).traceNorm < 1/2) : 2^m ≤ Fintype.card C := by
  apply binary_cover_count c
  intro b
  simpa [firstDensity_binary j v hv b] using cover (binarySetting b)

/-- A fitted channel of probability one writes its own freshly prepared
control. Every width has the same positive change of the complete readout. -/
public theorem fittedBank_signal {m : ℕ} (j : Fin m) (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1) :
    let gs := fittedBank j v (binarySetting (fun _ => true))
    indexedBorn gs (allSlots j) 0 - indexedBorn gs (allSlots j) v = 1 := by
  intro gs
  simp [indexedBorn_score,allSlots,gs,resetScore,fittedBank,binarySetting,real_inner_smul_left,hv]

/-- In this same class every permitted channel and all slopes may be fitted
to the observations. Its complete-score risk bound on the true joint law
has a constant independent of the number m of labeled controls. -/
public theorem fittedBank_population {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n m : ℕ} (hn : 0<n) (j : Fin m)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (data : X → EuclideanSpace ℝ ι) (hx : ∀ z, ‖data z‖≤1)
    {R : ℝ} (hR : 1<R) (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0≤L) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => indexedBorn (fittedBank j v θ) (allSlots j) (data z)
    let g := fun θ z => loss z (f θ z)
    let K := Real.exp (R*(Real.pi/2))*Real.sqrt ((1-R⁻¹^2)⁻¹)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z a b, |loss z a-loss z b|≤L*|a-b|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*L*K+u<(∫ z, g θ z ∂μ)-FinDist.avg (g θ) x}
      ≤ Real.exp (-2*(n:ℝ)*u^2) := by
  let : Nonempty (ResetSettings m) := ⟨binarySetting (fun _ => false)⟩
  apply complete_reset_population μ hn data hx (fittedBank j v) (allSlots j)
    (r := Real.pi/2) (by positivity) hR _ loss L hL u hu
  intro θ i
  constructor
  · by_cases eq : i=j
    · simp [fittedBank,eq]
    · simp [fittedBank,eq]
  · simpa [fittedBank,norm_smul,hv,Real.norm_eq_abs,abs_of_nonneg (θ.2 i).property.1] using (θ.2 i).property.2

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
