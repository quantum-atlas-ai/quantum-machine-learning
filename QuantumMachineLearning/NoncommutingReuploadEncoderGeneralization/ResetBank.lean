module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.FourierScoreComplexity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Saturation of the paired readout in a dissipative circuit

A reset followed by a CNOT copies the current control Z expectation to the
target. The head of the gate list acts last. Both channel orders and their
statistical comparison use the same probabilities and encoder rows.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- Probability of the reset-and-copy branch, and the two linear data uploads. -/
public structure ResetGate (E : Type*) where
  probability : ℝ
  first : E
  second : E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The probability that no channel in this list writes the target. -/
@[expose] public noncomputable def noWrite (gates : List (ResetGate E)) : ℝ :=
  (gates.map fun g => 1 - g.probability).prod

/-- The sum of write probabilities, including gates sharing control parameters. -/
@[expose] public noncomputable def writeBudget (gates : List (ResetGate E)) : ℝ :=
  (gates.map ResetGate.probability).sum

/-- Exact target Z recurrence. The Boolean selects whether the bank acts after
both uploads; a reset reads a fresh control at its current angle. -/
@[expose] public noncomputable def resetScore (after : Bool) (x : E) : List (ResetGate E) → ℝ
  | [] => 1
  | g :: gs => (1 - g.probability) * resetScore after x gs +
      g.probability * Real.cos (inner ℝ (if after then g.first + g.second else g.first) x)

/-- The same weights and gates in the two possible upload orders. -/
@[expose] public noncomputable def resetDifference (gs : List (ResetGate E)) (x : E) : ℝ :=
  resetScore false x gs - resetScore true x gs

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The probability of at least one successful write is bounded by both one and
the total probability budget. -/
public theorem writeProbability_bounds (gs : List (ResetGate E))
    (h : ∀ g ∈ gs, g.probability ∈ Set.Icc 0 1) :
    0 ≤ 1 - noWrite gs ∧ 1 - noWrite gs ≤ min 1 (writeBudget gs) := by
  induction gs with
  | nil => norm_num [noWrite, writeBudget]
  | cons g gs ih =>
    obtain ⟨hp, hp'⟩ := h g (by simp)
    obtain ⟨hlo, hhi⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨ha, hb⟩ := le_min_iff.mp hhi
    change 0 ≤ 1 - (1 - g.probability) * noWrite gs ∧
      1 - (1 - g.probability) * noWrite gs ≤ min 1 (g.probability + writeBudget gs)
    have hn : 0 ≤ noWrite gs := by linarith
    constructor
    · nlinarith [mul_nonneg hp (show 0 ≤ noWrite gs by linarith)]
    · exact le_min (by nlinarith [mul_nonneg (sub_nonneg.mpr hp') hn])
        (by nlinarith [mul_nonneg hp hlo])

/-- Scaling a complex coefficient list by a real probability. -/
@[expose] public noncomputable def scaleAtoms (s : ℝ) (p : FourierAtoms E) : FourierAtoms E :=
  p.map fun a => ((s : ℂ) * a.1, a.2)

/-- Scaling all coefficients scales the evaluated expansion. -/
public theorem eval_scaleAtoms (s : ℝ) (p : FourierAtoms E) (x : E) :
    evalFourier (scaleAtoms s p) x = (s : ℂ) * evalFourier p x := by
  induction p with
  | nil => simp [scaleAtoms, evalFourier]
  | cons a p ih =>
    change _ + evalFourier (scaleAtoms s p) x = (s : ℂ) * (_ + evalFourier p x)
    rw [ih]
    ring

omit [InnerProductSpace ℝ E] in
/-- The exponential coefficient mass scales exactly for nonnegative weights. -/
public theorem mass_scaleAtoms (R s : ℝ) (hs : 0 ≤ s) (p : FourierAtoms E) :
    fourierMass R (scaleAtoms s p) = s * fourierMass R p := by
  induction p with
  | nil => simp [scaleAtoms, fourierMass]
  | cons a p ih =>
    change ‖(s : ℂ) * a.1‖ * _ + fourierMass R (scaleAtoms s p) =
      s * (‖a.1‖ * _ + fourierMass R p)
    rw [ih, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    ring

/-- Complex atoms whose real parts compute the difference between orders.
Each control contributes the two frequencies observed before and after upload. -/
@[expose] public noncomputable def resetAtoms : List (ResetGate E) → FourierAtoms E
  | [] => []
  | g :: gs => ((g.probability : ℂ), g.first) ::
      ((-(g.probability : ℂ)), g.first + g.second) ::
      scaleAtoms (1 - g.probability) (resetAtoms gs)

/-- The same coefficients simultaneously represent the physical target-score
difference at every input to both encoders. -/
public theorem resetAtoms_eval (gs : List (ResetGate E)) (x : E) :
    (evalFourier (resetAtoms gs) x).re = resetDifference gs x := by
  induction gs with
  | nil => simp [resetAtoms, evalFourier, resetDifference, resetScore]
  | cons g gs ih =>
    change (((g.probability : ℂ) * rotationPhase _ +
      (-(g.probability : ℂ) * rotationPhase _ + evalFourier (scaleAtoms (1-g.probability) (resetAtoms gs)) x))).re = _
    rw [eval_scaleAtoms]
    have phase (z : ℝ) : (rotationPhase z).re = Real.cos z := by
      simp [rotationPhase, Complex.exp_re]
    simp [Complex.mul_re, phase, ih, resetDifference, resetScore]
    ring

omit [InnerProductSpace ℝ E] in
/-- Uniform bound for the two frequencies added per surviving write, retaining
the total probability of at least one write rather than the number of gates. -/
public theorem resetAtoms_mass (gs : List (ResetGate E)) {R r : ℝ} (hR : 0 ≤ R)
    (h : ∀ g ∈ gs, g.probability ∈ Set.Icc 0 1 ∧ ‖g.first‖ ≤ r ∧ ‖g.second‖ ≤ r) :
    fourierMass R (resetAtoms gs) ≤
      (Real.exp (R*r) + Real.exp (R*(r+r))) * (1 - noWrite gs) := by
  induction gs with
  | nil => simp [resetAtoms, fourierMass, noWrite]
  | cons g gs ih =>
    obtain ⟨⟨hp, hp'⟩, hf, hs⟩ := h g (by simp)
    have hrest := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hsum := (norm_add_le g.first g.second).trans (add_le_add hf hs)
    change ‖(g.probability : ℂ)‖ * _ + (‖-(g.probability : ℂ)‖ * _ +
      fourierMass R (scaleAtoms (1-g.probability) (resetAtoms gs))) ≤ _ * (1 - (1 - g.probability) * noWrite gs)
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
      mass_scaleAtoms _ _ (sub_nonneg.mpr hp')]
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hf hR)) hp
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hsum hR)) hp
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hrest (sub_nonneg.mpr hp')]

/-- A deterministic unit-ball sample permits every gate and row to be trained
jointly. The complexity saturates at one in the total write budget. -/
public theorem empiricalSignedComplexity_reset_le {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 0 < n) {B R r : ℝ} (hB : 0 ≤ B) (hR : 1 < R)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1) :
    empiricalSignedComplexity
      {f | ∃ gs : List (ResetGate (EuclideanSpace ℝ ι)), writeBudget gs ≤ B ∧
        (∀ g ∈ gs, g.probability ∈ Set.Icc 0 1 ∧ ‖g.first‖ ≤ r ∧ ‖g.second‖ ≤ r) ∧
        f = resetDifference gs} x ≤
    ((Real.exp (R*r) + Real.exp (R*(r+r))) * min 1 B) *
       Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n := by
  apply empiricalSignedComplexity_fourier_le hn hR (mul_nonneg (by positivity)
    (le_min (by norm_num) hB))
  · exact ⟨resetDifference [], [], by simpa [writeBudget] using hB, by simp, rfl⟩
  · exact hx
  · rintro f ⟨gs, hb, ha, rfl⟩
    refine ⟨resetAtoms gs, (resetAtoms_mass gs (zero_le_one.trans hR.le) ha).trans ?_,
      fun i => (resetAtoms_eval gs (x i)).symm⟩
    exact mul_le_mul_of_nonneg_left
      ((writeProbability_bounds gs (fun g hg => (ha g hg).1)).2.trans (min_le_min_left 1 hb))
      (by positivity)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
