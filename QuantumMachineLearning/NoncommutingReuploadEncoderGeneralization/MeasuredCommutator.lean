module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.UploadOperators
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.GateOrder
public import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option warningAsError true

/-!
# Actual measured difference between moving two banks past one another

The upload coefficients are extracted from its layout. A separate bank of
input-independent gates acts before or after it. Their paired Born
observable has a finite polynomial whose mass is bounded by the weighted
commutators of the actual linear operators on the full register.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped Classical
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}

/-- The measured coefficients of the difference for a single bank map and
the actual list of upload coefficient maps, before any parameter tying. -/
@[expose] public noncomputable def defectAtoms (state : A →ₗ[ℂ] ℂ) (B : A →ₗ[ℂ] A)
    (p : MapAtoms A m) (o : A) : OccurrenceAtoms m :=
  p.map fun a => (state (B (a.1 o)-a.1 (B o)),a.2)

/-- The measured commutator polynomial represents the difference of the
two individually evaluated Heisenberg orders at the same angles. -/
public theorem defectAtoms_exact (state : A →ₗ[ℂ] ℂ) (B : A →ₗ[ℂ] A)
    (s : List (CircuitStep A m)) (z : Fin m → ℝ) (o : A) :
    occurrenceScore (defectAtoms state B (advanceMaps s [(LinearMap.id,0)]) o) z =
    (state (B (evaluateCircuit z s o))).re - (state (evaluateCircuit z s (B o))).re := by
  have aux (p : MapAtoms A m) : occurrenceScore (defectAtoms state B p o) z =
      (state (B (opValue z (applyMaps p o)))).re - (state (opValue z (applyMaps p (B o)))).re := by
    induction p with
    | nil => simp [occurrenceScore,defectAtoms,applyMaps,opValue]
    | cons a p ih =>
      change (_ + _ : ℂ).re = (state (B (rotationPhase _ • a.1 o+opValue z (applyMaps p o)))).re -
        (state (rotationPhase _ • a.1 (B o)+opValue z (applyMaps p (B o)))).re
      rw [Complex.add_re]
      change (state (B (a.1 o)-a.1 (B o))*rotationPhase (dotAngle a.2 z)).re +
        occurrenceScore (defectAtoms state B p o) z = _
      rw [ih,mul_comm (state _)]
      simp only [map_add,map_smul,smul_eq_mul,map_sub,mul_sub,Complex.add_re,Complex.sub_re]
      ring
  rw [aux,physical_upload_modes,physical_upload_modes]

/-- On a finite register the total weighted operator commutator controls
the actual Born coefficient mass. Every coefficient map is the one
extracted by the symbolic register circuit. -/
public theorem defectAtoms_mass [FiniteDimensional ℂ A]
    (state : A →ₗ[ℂ] ℂ) (hs : ∀ x, ‖state x‖≤‖x‖) (B : A →L[ℂ] A)
    (p : MapAtoms A m) (o : A) (t : ℝ) :
    occurrenceMass t (defectAtoms state B.toLinearMap p o) ≤
      (p.map fun a => Real.exp (t*occurrenceDegree a.2) *
        ‖B*a.1.toContinuousLinearMap-a.1.toContinuousLinearMap*B‖).sum*‖o‖ := by
  induction p with
  | nil => simp [occurrenceMass,defectAtoms]
  | cons a p ih =>
    let K := B*a.1.toContinuousLinearMap-a.1.toContinuousLinearMap*B
    have h := (hs (K o)).trans (K.le_opNorm o)
    change ‖state (K o)‖*Real.exp _ + occurrenceMass t (defectAtoms state B.toLinearMap p o) ≤ _
    simp only [List.map_cons,List.sum_cons,add_mul]
    refine add_le_add ?_ ih
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    dsimp only [K]
    ring

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
