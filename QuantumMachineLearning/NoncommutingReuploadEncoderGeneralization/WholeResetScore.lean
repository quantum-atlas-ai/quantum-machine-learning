module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.PreparationPacking
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.SeparableRisk

set_option autoImplicit false
set_option warningAsError true

/-!
# The complete interleaved Born score on the counted preparation class

The learner selects the allowed gates and encoder rows jointly. A convex
mixture of constant and cosine atoms yields the actual score, and gives a
general-law risk bound for the same register preparations used in the
width comparison.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An actual interleaved Born prediction on labeled control wires. -/
@[expose] public noncomputable def indexedBorn {m : ℕ} (gs : Fin m → ResetGate E)
    (order : List (Fin m)) (x : E) : ℝ :=
  (Matrix.trace (preparedDensity (fun i => inner ℝ (gs i).first x) *
    registerPullBank (addressSchedule gs order) (Matrix.diagonal fun i => (spinZ i.2 : ℂ)))).re

/-- Full physical score equals the before-upload recurrence on these same rows. -/
public theorem indexedBorn_score {m : ℕ} (gs : Fin m → ResetGate E) (order : List (Fin m)) (x : E) :
    indexedBorn gs order x = resetScore false x (order.map gs) :=
  registerBorn_eq_resetScore gs order false x

/-- Atoms of the *complete* score, including its initial target contribution. -/
@[expose] public noncomputable def completeAtoms : List (ResetGate E) → FourierAtoms E
  | [] => [(1,0)]
  | g::gs => ((g.probability:ℂ),g.first) :: scaleAtoms (1-g.probability) (completeAtoms gs)

/-- Pointwise identity before selecting any sample or training setting. -/
public theorem completeAtoms_eq (gs : List (ResetGate E)) (x : E) :
    (evalFourier (completeAtoms gs) x).re = resetScore false x gs := by
  induction gs with
  | nil => simp [completeAtoms,evalFourier,resetScore,rotationPhase]
  | cons g gs ih =>
    change (((g.probability:ℂ)*rotationPhase _ + evalFourier (scaleAtoms _ (completeAtoms gs)) x)).re = _
    rw [eval_scaleAtoms]
    simp [Complex.mul_re,rotationPhase,Complex.exp_re,ih,resetScore]
    ring

omit [InnerProductSpace ℝ E] in
/-- Convex Kraus weights keep the entire Fourier mass bounded at every width. -/
public theorem completeAtoms_mass (gs : List (ResetGate E)) {R r : ℝ} (hR : 0≤R) (hr : 0≤r)
    (h : ∀ g ∈ gs, g.probability ∈ Set.Icc 0 1 ∧ ‖g.first‖≤r) :
    fourierMass R (completeAtoms gs) ≤ Real.exp (R*r) := by
  induction gs with
  | nil => simpa [completeAtoms,fourierMass] using Real.one_le_exp (mul_nonneg hR hr)
  | cons g gs ih =>
    obtain ⟨⟨hp,hp'⟩,hw⟩ := h g (by simp)
    have htail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change ‖(g.probability:ℂ)‖*Real.exp (R*‖g.first‖) + fourierMass R (scaleAtoms _ _) ≤ _
    rw [mass_scaleAtoms _ _ (sub_nonneg.mpr hp'),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    have ham := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hR)
    calc
      _ ≤ g.probability*Real.exp (R*r)+(1-g.probability)*Real.exp (R*r) :=
        add_le_add (mul_le_mul_of_nonneg_left ham hp) (mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hp'))
      _ = _ := by ring

/-- The actual complete score is bounded on all inputs. -/
public theorem indexedBorn_abs {m : ℕ} (gs : Fin m → ResetGate E) (order : List (Fin m)) (x : E)
    (h : ∀ j, (gs j).probability ∈ Set.Icc 0 1) : |indexedBorn gs order x| ≤ 1 := by
  rw [indexedBorn_score]
  apply resetScore_range
  intro g hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
  exact h j

/-- Uniform risk of the full target expectation with arbitrary joint fitting,
arbitrary input law and fixed topology. Every finite trace used in the risk
is evaluated on the same binary-capable preparation model. -/
public theorem complete_reset_population {X Θ ι : Type} [MeasurableSpace X] [PseudoMetricSpace Θ]
    [TopologicalSpace.SeparableSpace Θ] [Nonempty Θ] [Fintype ι] (μ : Measure X) [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 0<n) (data : X → EuclideanSpace ℝ ι) (hx : ∀ z, ‖data z‖≤1)
    (gs : Θ → Fin m → ResetGate (EuclideanSpace ℝ ι)) (order : List (Fin m))
    {r R : ℝ} (hr : 0≤r) (hR : 1<R)
    (hgates : ∀ θ j, (gs θ j).probability ∈ Set.Icc 0 1 ∧ ‖(gs θ j).first‖≤r)
    (loss : X → ℝ → ℝ) (lip : ℝ) (hl : 0≤lip) (u : ℝ) (hu : 0<u) :
    let f := fun θ z => indexedBorn (gs θ) order (data z)
    let g := fun θ z => loss z (f θ z)
    let K := Real.exp (R*r)*Real.sqrt ((1-R⁻¹^2)⁻¹)/Real.sqrt n
    (∀ θ, Measurable (f θ)) → (∀ θ, Measurable (g θ)) → (∀ θ z, g θ z ∈ Set.Icc 0 1) →
    (∀ z, Continuous (fun θ => g θ z)) → (∀ z v w, |loss z v-loss z w|≤lip*|v-w|) →
    (Measure.pi (fun _ : Fin n => μ)).real {x | ∃ θ, 2*lip*K+u < (∫ z, g θ z ∂μ)-FinDist.avg (g θ) x}
      ≤ Real.exp (-2*(n:ℝ)*u^2) := by
  intro f g K hf hg hgb hc hlip
  apply separable_population_upper μ hn f hf (fun θ z => indexedBorn_abs _ _ _ (fun j => (hgates θ j).1))
    loss lip hl hg hgb hc hlip _ u hu
  intro k ids s
  let ff := fun j x => indexedBorn (gs (ids j)) order x
  have bound := empiricalSignedComplexity_fourier_le hn hR (Real.exp_pos (R*r)).le
    (Set.range ff) (Set.range_nonempty _) (data ∘ s) (fun i => hx _) (by
      rintro q ⟨j,rfl⟩
      let l := order.map (gs (ids j))
      have ha : ∀ x ∈ l, x.probability ∈ Set.Icc 0 1 ∧ ‖x.first‖≤r := by
        intro x hx'
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx'
        exact hgates _ _
      exact ⟨completeAtoms l,completeAtoms_mass l (zero_le_one.trans hR.le) hr ha,
        fun i => (indexedBorn_score _ _ _).trans (completeAtoms_eq l _).symm⟩)
  simpa only [empiricalSignedComplexity,← Set.range_comp,Function.comp_def,ff,f,K] using bound

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
