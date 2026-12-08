module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.RegisterCopy
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetBank
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Exact output of a bank of reset-and-copy channels

The Heisenberg action is applied to matrices indexed by the full classical
basis of all qubits. All off-diagonal terms are retained until the observable
has been proved diagonal. Its expectation on the product input is then an
average over the Born probabilities of the control rotations.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pullback on the real diagonal after the matrix identity for one gate. -/
@[expose] public def diagPull (p : ℝ) (slot : C → Bool) : (C × Bool → ℝ) →ₗ[ℝ] (C × Bool → ℝ) where
  toFun z i := (1-p)*z i + p*z (i.1,slot i.1)
  map_add' f g := by ext i; simp; ring
  map_smul' r f := by ext i; simp; ring

/-- Ordered Heisenberg pullback on the full matrix. The head gate executes
last on the state. -/
@[expose] public noncomputable def registerPullBank :
    List ((C → Bool) × ResetGate E) → Matrix (C × Bool) (C × Bool) ℂ →
      Matrix (C × Bool) (C × Bool) ℂ
  | [], z => z
  | (j,g) :: gs, z => registerPullBank gs
      (((1-g.probability : ℝ) : ℂ) • z + (g.probability : ℂ) • registerCopy j z)

/-- The induced diagonal pullback of precisely the same schedule. -/
@[expose] public noncomputable def diagSchedule :
    List ((C → Bool) × ResetGate E) → (C × Bool → ℝ) →ₗ[ℝ] (C × Bool → ℝ)
  | [] => LinearMap.id
  | (j,g) :: gs => (diagSchedule gs).comp (diagPull g.probability j)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The entire register observable equals its diagonal recursion before taking
any expectation or assuming a product input. -/
public theorem registerPullBank_diagonal (gs : List ((C → Bool) × ResetGate E)) (z : C × Bool → ℝ) :
    registerPullBank gs (Matrix.diagonal fun i => (z i : ℂ)) =
      Matrix.diagonal (fun i => (diagSchedule gs z i : ℂ)) := by
  induction gs generalizing z with
  | nil => rfl
  | cons a gs ih =>
    rcases a with ⟨j,g⟩
    rw [registerPullBank, registerMixed_diagonal]
    convert ih (diagPull g.probability j z) using 1
    · simp [diagPull, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    · rfl

/-- Z eigenvalue of one computational-basis outcome. -/
@[expose] public def spinZ (b : Bool) : ℝ := if b then -1 else 1

omit [Fintype C] [DecidableEq C] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Observables depending only on the controls remain unchanged, even when
the same target has already received writes from other wires. -/
public theorem diagSchedule_control (gs : List ((C → Bool) × ResetGate E)) (z : C → ℝ) :
    diagSchedule gs (fun i => z i.1) = fun i => z i.1 := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    rcases a with ⟨j,g⟩
    have h : diagPull g.probability j (fun i => z i.1) = fun i => z i.1 := by
      funext i
      change (1-g.probability)*_ + g.probability*_ = _
      ring
    change diagSchedule gs (diagPull g.probability j _) = _
    rw [h,ih]

omit [Fintype C] [DecidableEq C] in
/-- Each selected control has a prescribed initial Z expectation. Only these
one-wire marginals are needed to evaluate the full target after all writes. -/
public theorem diagSchedule_readout (gs : List ((C → Bool) × ResetGate E)) (b : Bool) (x : E)
    (L : (C × Bool → ℝ) →ₗ[ℝ] ℝ) (start : L (fun i => spinZ i.2) = 1)
    (init : ∀ a ∈ gs, L (fun i => spinZ (a.1 i.1)) =
      Real.cos (inner ℝ (if b then a.2.first + a.2.second else a.2.first) x)) :
    L (diagSchedule gs (fun i => spinZ i.2)) = resetScore b x (gs.map Prod.snd) := by
  induction gs with
  | nil => exact start
  | cons a gs ih =>
    rcases a with ⟨j,g⟩
    have h : diagPull g.probability j (fun i => spinZ i.2) =
        (1-g.probability) • (fun i : C × Bool => spinZ i.2) +
        g.probability • (fun i : C × Bool => spinZ (j i.1)) := rfl
    change L (diagSchedule gs (diagPull _ _ _)) = _
    rw [h, map_add, map_smul, map_smul, map_add, map_smul, map_smul, diagSchedule_control gs (fun u => spinZ (j u)),
      ih (fun a ha => init a (List.mem_cons_of_mem _ ha))]
    have hc := init (j,g) (by simp)
    simp [resetScore, hc]

/-- The outcome probabilities obtained by preparing R_y(theta)|0>. -/
@[expose] public noncomputable def controlLaw (θ : ℝ) : FinDist Bool where
  prob b := if b then Real.sin (θ/2)^2 else Real.cos (θ/2)^2
  nonneg b := by cases b <;> simp <;> positivity
  sum_one := by simp [Real.sin_sq_add_cos_sq]

/-- The prepared-control Born law has the exact Z moment needed by the bank. -/
public theorem controlLaw_Z (θ : ℝ) : (controlLaw θ).expect spinZ = Real.cos θ := by
  simp [FinDist.expect, controlLaw, spinZ]
  conv_rhs => rw [show θ = 2*(θ/2) by ring, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (θ/2)]

/-- Initial expectation functional on a product of rotated controls and a
target prepared in zero. Its occupation probabilities are computational-basis
Born probabilities; the measured observable is proved diagonal independently. -/
@[expose] public noncomputable def preparedMean {m : ℕ} (θ : Fin m → ℝ) :
    (((Fin m → Bool) × Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun z := (independentSampleLaw fun j => controlLaw (θ j)).expect (fun u => z (u,false))
  map_add' f g := by simp [FinDist.expect, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by simp [FinDist.expect, ← Finset.mul_sum, mul_left_comm]

/-- Rotation marginals on each actual control of the full product register. -/
public theorem preparedMean_control {m : ℕ} (θ : Fin m → ℝ) (j : Fin m) :
    preparedMean θ (fun i => spinZ (i.1 j)) = Real.cos (θ j) :=
  (independentSampleLaw_expect_coord (fun i => controlLaw (θ i)) j spinZ).trans (controlLaw_Z _)

/-- The fixed target preparation gives unit Z before any channel acts. -/
public theorem preparedMean_target {m : ℕ} (θ : Fin m → ℝ) :
    preparedMean θ (fun i => spinZ i.2) = 1 := by
  simp [preparedMean, FinDist.expect, spinZ, FinDist.sum_one]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
