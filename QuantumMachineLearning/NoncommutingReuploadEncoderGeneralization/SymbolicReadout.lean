module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.UploadModes
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OccurrenceComplexity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Actual Heisenberg readout of a channel circuit as a polynomial in occurrences

Input-independent gates may be arbitrary linear adjoints on the register.
Each data upload applies the two spectral factors of a Pauli rotation. The
operator terms are collected only after applying the actual state functional.
This algebraic identity precedes any sufficient bound on the Fourier mass.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}

/-- Backward operations: a channel adjoint, or a Pauli-angle upload with two
fixed complementary spectral bands at a declared angular coordinate. -/
public inductive CircuitStep (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (m : ℕ) where
  | gate (dual : A →ₗ[ℂ] A)
  | rotate (j : Fin m) (p q : A)

/-- Dot product of the integer frequency and the full occurrence-angle input. -/
@[expose] public noncomputable def dotAngle {m : ℕ} (ν : Fin m → ℤ) (z : Fin m → ℝ) : ℝ :=
  ∑ j, (ν j : ℝ) * z j

/-- Shift one frequency by a signed unit when a rotation is pulled backwards. -/
@[expose] public def shiftFrequency {m : ℕ} (ν : Fin m → ℤ) (j : Fin m) (s : ℤ) :
    Fin m → ℤ := fun i => ν i + if i=j then s else 0

/-- A local frequency shift changes the whole phase by precisely one angle. -/
private theorem dot_shift (ν : Fin m → ℤ) (z : Fin m → ℝ) (j : Fin m) (s : ℤ) :
    dotAngle (shiftFrequency ν j s) z = dotAngle ν z + (s : ℝ)*z j := by
  simp [dotAngle, shiftFrequency, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The phase of an angle sum equals the product of the two phases. -/
private theorem wave_add (u v : ℝ) : rotationPhase (u+v) = rotationPhase u * rotationPhase v := by
  simp [rotationPhase,add_mul,Complex.exp_add]

/-- The actual adjoint action of a backward step, including the two
half-angle spectral factors on the left and right of the observable. -/
@[expose] public noncomputable def action (z : Fin m → ℝ) : CircuitStep A m → A →ₗ[ℂ] A
  | .gate dual => dual
  | .rotate j p q =>
    let a := rotationPhase (z j/2)
    let b := rotationPhase (-(z j/2))
    { toFun := fun x => (a • p + b • q) * x * (b • p + a • q)
      map_add' := fun x y => by simp only [mul_add,add_mul]; abel
      map_smul' := fun c x => by simp }

/-- Each uncollected Fourier term carries a full register operator. -/
public abbrev OpAtoms (A : Type*) (m : ℕ) := List (A × (Fin m → ℤ))

/-- Evaluation of an operator Fourier expansion. -/
@[expose] public noncomputable def opValue (z : Fin m → ℝ) (atoms : OpAtoms A m) : A :=
  (atoms.map fun a => rotationPhase (dotAngle a.2 z) • a.1).sum

/-- The three exact local branches of an upload and the single branch of a
data-independent gate are applied before any measurement is taken. -/
@[expose] public noncomputable def expandAtom (step : CircuitStep A m)
    (a : A × (Fin m → ℤ)) : OpAtoms A m :=
  match step with
  | .gate dual => [(dual a.1,a.2)]
  | .rotate j p q => [(zeroMode p q a.1,a.2),
      (p*a.1*q,shiftFrequency a.2 j 1),(q*a.1*p,shiftFrequency a.2 j (-1))]

/-- One symbolic step agrees with the actual channel adjoint on a single term. -/
public theorem expandAtom_exact (s : CircuitStep A m) (a : A × (Fin m → ℤ)) (z : Fin m → ℝ) :
    opValue z (expandAtom s a) = action z s (rotationPhase (dotAngle a.2 z) • a.1) := by
  cases s with
  | gate dual => simp [opValue,expandAtom,action]
  | rotate j p q =>
    let u := rotationPhase (z j/2)
    let v := rotationPhase (-(z j/2))
    have huv : u*v = 1 := by
      change rotationPhase (z j/2)*rotationPhase (-(z j/2)) = 1
      rw [← wave_add,add_neg_cancel]
      simp [rotationPhase]
    have hu : u*u = rotationPhase (z j) := by rw [← wave_add, show z j/2 + z j/2 = z j by ring]
    have hv : v*v = rotationPhase (-z j) := by rw [← wave_add, show -(z j/2) + -(z j/2) = -z j by ring]
    rw [map_smul]
    change _ = rotationPhase _ • ((u • p + v • q)*a.1*(v • p + u • q))
    rw [upload_three_modes u v huv,hu,hv]
    simp [opValue,expandAtom,dot_shift,wave_add,smul_add,smul_smul]
    abel

/-- The exact expansion commutes with the adjoint on arbitrary sums of terms. -/
public theorem expand_exact (s : CircuitStep A m) (atoms : OpAtoms A m) (z : Fin m → ℝ) :
    opValue z (atoms.flatMap (expandAtom s)) = action z s (opValue z atoms) := by
  induction atoms with
  | nil => simp [opValue]
  | cons a atoms ih =>
    have ha (v w : OpAtoms A m) : opValue z (v++w) = opValue z v + opValue z w := by
      simp [opValue]
    rw [List.flatMap_cons,ha,expandAtom_exact,ih]
    change _ = action z s (rotationPhase _ • a.1 + opValue z atoms)
    rw [map_add]

/-- Apply a fixed backward layout to a sum of symbolic terms. -/
@[expose] public noncomputable def expandCircuit : List (CircuitStep A m) → OpAtoms A m → OpAtoms A m
  | [], a => a
  | g :: gs, a => expandCircuit gs (a.flatMap (expandAtom g))

/-- Apply the same gates to an actual observable at fixed encoder angles. -/
@[expose] public noncomputable def evaluateCircuit (z : Fin m → ℝ) :
    List (CircuitStep A m) → A → A
  | [], x => x
  | g :: gs, x => evaluateCircuit z gs (action z g x)

/-- Register-valued equality of the symbolic and actual circuits, including
repeated coordinates and arbitrary noncommuting intermediate adjoints. -/
public theorem expandCircuit_exact (s : List (CircuitStep A m)) (a : OpAtoms A m) (z : Fin m → ℝ) :
    opValue z (expandCircuit s a) = evaluateCircuit z s (opValue z a) := by
  induction s generalizing a with
  | nil => rfl
  | cons g s ih => rw [expandCircuit,ih,expand_exact,evaluateCircuit]

/-- Real measured score coefficients obtained by applying the chosen state
functional to the circuit's actual operator expansion. -/
@[expose] public noncomputable def measuredAtoms (state : A →ₗ[ℂ] ℂ)
    (s : List (CircuitStep A m)) (o : A) : OccurrenceAtoms m :=
  (expandCircuit s [(o,0)]).map fun a => (state a.1,a.2)

/-- An actual measured expectation has exactly the symbolic readout required
by the statistical theorem, for every choice of all occurrence angles. -/
public theorem measuredAtoms_exact (state : A →ₗ[ℂ] ℂ)
    (s : List (CircuitStep A m)) (o : A) (z : Fin m → ℝ) :
    occurrenceScore (measuredAtoms state s o) z = (state (evaluateCircuit z s o)).re := by
  have heval (p : OpAtoms A m) : occurrenceScore (p.map fun a => (state a.1,a.2)) z =
      (state (opValue z p)).re := by
    induction p with
    | nil => simp [occurrenceScore,opValue]
    | cons a p ih =>
      change (_ + _ : ℂ).re = (state (rotationPhase _ • a.1 + opValue z p)).re
      simp only [Complex.add_re,map_add,map_smul,smul_eq_mul]
      rw [← ih]
      rw [mul_comm (state a.1)]
      rfl
  rw [measuredAtoms,heval,expandCircuit_exact]
  simp [opValue,dotAngle,rotationPhase]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
