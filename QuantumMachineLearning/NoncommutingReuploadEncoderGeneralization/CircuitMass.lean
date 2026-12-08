module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.UploadLayer

set_option autoImplicit false
set_option warningAsError true

/-!
# Exact cost of propagating a coefficient through a fixed layout

The Fourier frequencies and their branch positions do not depend on the
incoming operator. At a fixed initial frequency the weighted mass of
the complete remaining circuit is therefore subadditive in that operator.
This permits splitting a channel about a product reference at an
intermediate step while bounding the original circuit's actual coefficients.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open scoped Matrix.Norms.L2Operator Classical
variable {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}

/-- Exact weighted terminal mass starting with one operator at one frequency. -/
@[expose] public noncomputable def circuitCost (t : ℝ) :
    List (CircuitStep (WireMatrix W) m) → WireMatrix W × (Fin m → ℤ) → ℝ
  | [], a => opWeight t a
  | g::gs, a => ((expandAtom g a).map (circuitCost t gs)).sum

/-- Expanding the actual schedule and taking the mass is equivalent to
summing the terminal costs of its input atoms. -/
public theorem opMass_circuit (t : ℝ) (gs : List (CircuitStep (WireMatrix W) m))
    (p : OpAtoms (WireMatrix W) m) :
    opMass t (expandCircuit gs p) = (p.map (circuitCost t gs)).sum := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    rw [expandCircuit, ih]
    induction p with
    | nil => simp
    | cons a p ip => simp [List.flatMap_cons,circuitCost,ip]

/-- Splitting a fixed schedule at a layer boundary gives its actual prefix
terms, each weighted by its exact cost in the suffix. -/
public theorem circuitCost_append (t : ℝ) (gs hs : List (CircuitStep (WireMatrix W) m))
    (a : WireMatrix W × (Fin m → ℤ)) : circuitCost t (gs++hs) a =
      ((expandCircuit gs [a]).map (circuitCost t hs)).sum := by
  have append (p : OpAtoms (WireMatrix W) m) :
      expandCircuit (gs++hs) p = expandCircuit hs (expandCircuit gs p) := by
    induction gs generalizing p with
    | nil => rfl
    | cons g gs ih => exact ih _
  have h := opMass_circuit t (gs++hs) [a]
  rw [append,opMass_circuit] at h
  simpa using h.symm

/-- Zero operators cost zero even when the exact layout emits several
symbolic copies, or cancels a frequency shift. -/
public theorem circuitCost_zero (t : ℝ) (gs : List (CircuitStep (WireMatrix W) m))
    (ν : Fin m → ℤ) : circuitCost t gs (0,ν) = 0 := by
  induction gs generalizing ν with
  | nil => simp [circuitCost,opWeight]
  | cons g gs ih => cases g <;> simp [circuitCost,expandAtom,zeroMode,ih]

/-- The cost is subadditive on complex input coefficients at the same
frequency, throughout the original physical circuit. -/
public theorem circuitCost_add (t : ℝ) (gs : List (CircuitStep (WireMatrix W) m))
    (u v : WireMatrix W) (ν : Fin m → ℤ) :
    circuitCost t gs (u+v,ν) ≤ circuitCost t gs (u,ν) + circuitCost t gs (v,ν) := by
  induction gs generalizing u v ν with
  | nil =>
    simpa [circuitCost,opWeight,add_mul] using
      mul_le_mul_of_nonneg_right (norm_add_le u v) (Real.exp_pos (t*occurrenceDegree ν)).le
  | cons g gs ih =>
    cases g with
    | gate dual => simpa [circuitCost,expandAtom] using ih (dual u) (dual v) ν
    | rotate j p q =>
      have hz : zeroMode p q (u+v) = zeroMode p q u + zeroMode p q v := by
        simp only [zeroMode,mul_add,add_mul]; abel
      simp only [circuitCost,expandAtom,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
        add_zero,hz,mul_add,add_mul]
      linarith [ih (zeroMode p q u) (zeroMode p q v) ν,
        ih (p*u*q) (p*v*q) (shiftFrequency ν j 1),
        ih (q*u*p) (q*v*p) (shiftFrequency ν j (-1))]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
