module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.BornRegister
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetCapacity
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.List.FinRange

set_option autoImplicit false
set_option warningAsError true

/-!
# Capacity of the concrete Born trace at every positive width

The optimized functions in the theorem evaluate the tensor-register input
density and the full register-sized channel matrices. The scalar readout
appears only after proving equality of the two function classes.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped ComplexOrder

/-- The prepared coherent input is a positive outer product. -/
public theorem preparedDensity_psd {m : ℕ} (θ : Fin m → ℝ) : Matrix.PosSemidef (preparedDensity θ) := by
  let v := fun i : (Fin m → Bool) × Bool =>
    if i.2 then (0:ℂ) else (controlAmplitude θ i.1 : ℂ)
  have h : preparedDensity θ = Matrix.vecMulVec v (star v) := by
    ext i j
    rcases i with ⟨u,a⟩
    rcases j with ⟨w,b⟩
    cases a <;> cases b <;> simp [v,preparedDensity,Matrix.vecMulVec,Complex.ofReal_mul]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The measured score uses distinct physical control wires for all entries,
including equal encoder rows. The list head is the last gate to write. -/
@[expose] public noncomputable def bornBankScore (gs : List (ResetGate E)) (b : Bool) (x : E) : ℝ :=
  let θ := fun j => inner ℝ (if b then (gs.get j).first + (gs.get j).second else (gs.get j).first) x
  (Matrix.trace (preparedDensity θ * registerPullBank
    (addressSchedule gs.get (List.finRange gs.length))
    (Matrix.diagonal fun i => (spinZ i.2 : ℂ)))).re

/-- Observable identity for every trainable choice, every width and both orders. -/
public theorem bornBankScore_eq (gs : List (ResetGate E)) (b : Bool) (x : E) :
    bornBankScore gs b x = resetScore b x gs := by
  exact (registerBorn_eq_resetScore gs.get (List.finRange gs.length) b x).trans
    (congrArg (resetScore b x) (List.map_get_finRange gs))

/-- Paired differences of two physical Born predictions on the same model. -/
@[expose] public def bornOrderClass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (B r : ℝ) : Set (E → ℝ) :=
  {f | ∃ gs : List (ResetGate E), gs.length = m ∧ writeBudget gs ≤ B ∧
    (∀ g ∈ gs, g.probability ∈ Set.Icc 0 1 ∧ ‖g.first‖ ≤ r ∧ ‖g.second‖ ≤ r) ∧
    f = fun x => bornBankScore gs false x - bornBankScore gs true x}

/-- Equality of actual predictor sets rather than just pointwise domination
or an assumed approximation to the score. -/
public theorem bornOrderClass_eq (m : ℕ) (B r : ℝ) :
    bornOrderClass E m B r = fixedResetClass E m B r := by
  ext f
  simp only [bornOrderClass,fixedResetClass,Set.mem_ofPred_eq,bornBankScore_eq]
  rfl

/-- Width-independent saturation upper and lower bounds on exactly the same
physical Born-score class, for all dimensions, widths, budgets and sample sizes. -/
public theorem bornOrderClass_bounds {ι : Type*} [Fintype ι] (m : ℕ)
    {B r R : ℝ} (hB : 0 ≤ B) (hr : Real.pi/2 ≤ r) (hR : 1 < R) {n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1)
    (x₀ : EuclideanSpace ℝ ι) (hunit : ‖x₀‖ = 1) :
    empiricalSignedComplexity (bornOrderClass (EuclideanSpace ℝ ι) (m+1) B r) x ≤
      ((Real.exp (R*r) + Real.exp (R*(r+r))) * min 1 B) *
        Real.sqrt ((1-R⁻¹^2)⁻¹) / Real.sqrt n ∧
    ((min 1 B/2) * Real.sqrt ((n : ℝ)/3)) / n ≤
      empiricalSignedComplexity (bornOrderClass (EuclideanSpace ℝ ι) (m+1) B r)
        (fun _ : Fin n => x₀) := by
  rw [bornOrderClass_eq]
  exact fixedResetClass_bounds m hB hr hR hn x hx x₀ hunit

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
