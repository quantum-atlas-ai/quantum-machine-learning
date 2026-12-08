module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.SymbolicReadout

set_option autoImplicit false
set_option warningAsError true

/-!
# Fourier operators extracted from the actual ordered gates

The layout is expanded once with the incoming observable left symbolic.
Applying the resulting linear maps to any register operator gives exactly
the operator coefficients of the native circuit expansion.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}

/-- Multiplication by the two (possibly different) spectral projections. -/
@[expose] public noncomputable def bandMap (p q : A) : A →ₗ[ℂ] A where
  toFun x := p*x*q
  map_add' x y := by simp [mul_add,add_mul]
  map_smul' c x := by simp

/-- A register-independent frequency and a linear operator acting on the
incoming observable. -/
public abbrev MapAtoms (A : Type) [NormedRing A] [NormedAlgebra ℂ A] (m : ℕ) :=
  List ((A →ₗ[ℂ] A) × (Fin m → ℤ))

/-- Compose the actual gate adjoints or the three single-wire spectral
bands with the preceding coefficient map. -/
@[expose] public noncomputable def advanceMap (s : CircuitStep A m)
    (a : (A →ₗ[ℂ] A) × (Fin m → ℤ)) : MapAtoms A m :=
  match s with
  | .gate g => [(g.comp a.1,a.2)]
  | .rotate j p q => [(((bandMap p p + bandMap q q).comp a.1),a.2),
      ((bandMap p q).comp a.1,shiftFrequency a.2 j 1),
      ((bandMap q p).comp a.1,shiftFrequency a.2 j (-1))]

/-- Extract the linear Fourier coefficients over the whole designated upload
bank, allowing shared coordinates and intermediate arbitrary adjoints. -/
@[expose] public noncomputable def advanceMaps : List (CircuitStep A m) → MapAtoms A m → MapAtoms A m
  | [], a => a
  | g::gs, a => advanceMaps gs (a.flatMap (advanceMap g))

/-- Apply all symbolic maps to the same observable. -/
@[expose] public noncomputable def applyMaps (p : MapAtoms A m) (o : A) : OpAtoms A m :=
  p.map fun a => (a.1 o,a.2)

/-- The extracted operator maps give the circuit's native expansion on
every operator, including non-Hermitian coefficients. -/
public theorem advanceMaps_apply (s : List (CircuitStep A m)) (p : MapAtoms A m) (o : A) :
    applyMaps (advanceMaps s p) o = expandCircuit s (applyMaps p o) := by
  have step (g : CircuitStep A m) (a : (A →ₗ[ℂ] A) × (Fin m → ℤ)) :
      applyMaps (advanceMap g a) o = expandAtom g (a.1 o,a.2) := by
    cases g <;> rfl
  induction s generalizing p with
  | nil => rfl
  | cons g gs ih =>
    rw [advanceMaps,ih,expandCircuit]
    congr 1
    induction p with
    | nil => rfl
    | cons a p ip =>
      simpa [applyMaps,List.flatMap_cons] using congrArg₂ List.append (step g a) ip

/-- Register operator evaluated as a finite phase-weighted sum of the actual
maps, at the given angle record and on any incoming operator. -/
public theorem physical_upload_modes (s : List (CircuitStep A m)) (z : Fin m → ℝ) (o : A) :
    opValue z (applyMaps (advanceMaps s [(LinearMap.id,0)]) o) = evaluateCircuit z s o := by
  rw [advanceMaps_apply,expandCircuit_exact]
  simp [applyMaps,opValue,dotAngle,
    QuantumMachineLearning.HybridNeuralEncoderGeneralization.rotationPhase]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
