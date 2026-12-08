module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.LossContraction
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OccurrenceComplexity

set_option autoImplicit false
set_option warningAsError true

/-!
# A finite-population risk bound for trainable affine occurrence angles

The labeled observation determines a unit-ball feature vector. Only the loss
needs to see the full observation. The same coefficients, rows, and biases
are used on the entire population by each selectable model.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

/-- Composing every predictor with the same feature map evaluates its
empirical signed supremum on the transformed record, for any parameter class. -/
public theorem empirical_feature_map {Θ X Y : Type*} (f : Θ → Y → ℝ) (v : X → Y)
    {n : ℕ} (s : Fin n → X) :
    empiricalSignedComplexity (Set.range fun θ x => f θ (v x)) s =
      empiricalSignedComplexity (Set.range f) (fun i => v (s i)) := by
  unfold empiricalSignedComplexity
  simp only [← Set.range_comp, Function.comp_def]

/-- Jointly choosing the entire symbolic readout and all affine rows from
the training data obeys a single one-sided risk bound on each finite labeled
law. The score and the admissible loss are evaluated on the same observations. -/
public theorem affine_population_risk {X Θ ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [Nonempty Θ] {m n : ℕ} (hn : 0 < n) {A r R : ℝ}
    (hA : 0 ≤ A) (hR : 1 < R) (data : X → EuclideanSpace ℝ ι) (hx : ∀ x, ‖data x‖ ≤ 1)
    (p : FinDist X) (modes : Θ → OccurrenceAtoms m)
    (w : Θ → Fin m → EuclideanSpace ℝ ι) (bias : Θ → Fin m → ℝ)
    (hMass : ∀ θ, occurrenceMass (R*r) (modes θ) ≤ A)
    (hw : ∀ θ j, ‖w θ j‖ ≤ r)
    (loss : X → ℝ → ℝ) (hl : ∀ x q, loss x q ∈ Set.Icc 0 1)
    (hc : ∀ x q q', |loss x q - loss x q'| ≤ |q-q'|)
    (u : ℝ) (hu : 0 < u) :
    let score := fun θ y => occurrenceScore (modes θ) (fun j => inner ℝ (w θ j) y + bias θ j)
    let observed := fun θ x => loss x (score θ (data x))
    p.probEvent (fun s : Fin n → X => ∃ θ,
      2*(A * Real.sqrt ((1-R⁻¹^2)⁻¹) / Real.sqrt n) + u <
        p.expect (observed θ) - FinDist.avg (observed θ) s) ≤
      Real.exp (-2*(n:ℝ)*u^2) := by
  intro score observed
  have hr₀ := zero_le_one.trans hR.le
  have repr (θ : Θ) (y : EuclideanSpace ℝ ι) :
      score θ y = (evalFourier (affineAtoms (modes θ) (w θ) (bias θ)) y).re :=
    (affineAtoms_eval _ _ _ _).symm
  have hm (θ : Θ) : fourierMass R (affineAtoms (modes θ) (w θ) (bias θ)) ≤ A :=
    (affineAtoms_mass _ _ _ hr₀ (hw θ)).trans (hMass θ)
  have bound (atoms : FourierAtoms (EuclideanSpace ℝ ι)) (y : EuclideanSpace ℝ ι) :
      |(evalFourier atoms y).re| ≤ fourierMass R atoms := by
    refine (Complex.abs_re_le_norm _).trans ?_
    induction atoms with
    | nil => simp [evalFourier, fourierMass]
    | cons atom tail ih =>
      change ‖atom.1 * rotationPhase _ + evalFourier tail y‖ ≤
        ‖atom.1‖ * Real.exp _ + fourierMass R tail
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hphase (z : ℝ) : ‖rotationPhase z‖ = 1 := by
        simp [rotationPhase, Complex.norm_exp, Complex.mul_re]
      rw [hphase]
      exact Real.one_le_exp (by positivity)
  apply finite_score_risk_tail hn p (fun θ z => score θ (data z)) observed
      (M := A) _ (fun _ z => hl z _) (fun z _ _ => hc z _ _) _ u hu
  · intro θ z
    rw [repr]
    exact (bound _ _).trans (hm θ)
  · intro s
    rw [empirical_feature_map score data s]
    apply empiricalSignedComplexity_fourier_le hn hR hA _ (Set.range_nonempty _) _
      (fun i => hx (s i))
    rintro _ ⟨θ,rfl⟩
    exact ⟨_, hm θ, fun i => repr θ (data (s i))⟩

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
