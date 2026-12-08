module

public import Init.Data.Fin.Fold
public import Init.Data.Rat.Lemmas
import Lean.Elab.Tactic.Omega

/-!
# Exact certificates for a strict suboptimal stationary point

The integer matrices are the unscaled three-qubit generators in the research
draft. The analytic Gibbs and partial-trace expansion reduces the local
curvature to their signed second moments.
-/

@[expose] public section

namespace QbmStationaryRisk

/-- Integer matrix on the visible qubit and its two hidden qubits. -/
abbrev Matrix8 := Fin 8 → Fin 8 → Int

/-- Integer energy of one basis state under the unscaled diagonal generator. -/
def firstEnergy (i : Fin 8) : Int :=
  if i.val = 0 then -3 else if i.val < 4 then 1 else if i.val < 6 then -2 else 2

/-- The diagonal, unscaled first generator of the three-qubit example. -/
def firstMatrix : Matrix8 :=
  fun i j => if i = j then firstEnergy i else 0

/-- The off-diagonal, unscaled second generator of the three-qubit example. -/
def secondMatrix : Matrix8 :=
  fun i j =>
    if i.val % 2 = j.val % 2 ∧ i.val % 4 / 2 ≠ j.val % 4 / 2 ∧
      (i.val / 4 ≠ j.val / 4 ∨ i.val / 4 = 1) then 1 else 0

/-- Matrix multiplication with exact integer entries. -/
def mul (a b : Matrix8) : Matrix8 :=
  fun i j => Fin.foldl 8 (fun total k => total + a i k * b k j) 0

/-- Trace against the visible Pauli Z tensored with the hidden identity. -/
def signedTrace (a : Matrix8) : Int :=
  Fin.foldl 8 (fun total i => total + (if i.val < 4 then a i i else -a i i)) 0

/-- The visible matrix entry after summing over the hidden register. -/
def partialTrace (a : Matrix8) (i j : Fin 2) : Int :=
  Fin.foldl 4
    (fun total h => total + a ⟨4 * i.val + h.val, by omega⟩ ⟨4 * j.val + h.val, by omega⟩)
    0

/-- Both literal generators have zero hidden partial trace at the expansion point. -/
theorem firstMoments :
    (∀ i j, partialTrace firstMatrix i j = 0) ∧
    (∀ i j, partialTrace secondMatrix i j = 0) := by decide

/-- A literal entry witnesses noncommutation of the two generators. -/
theorem noncommutation :
    mul firstMatrix secondMatrix 0 6 ≠ mul secondMatrix firstMatrix 0 6 := by decide

/-- The mixed quadratic term in the square of a linear combination of the generators. -/
def mixed : Matrix8 :=
  fun i j => mul firstMatrix secondMatrix i j + mul secondMatrix firstMatrix i j

/-- The signed integer second moments determine the three Hessian entries. -/
theorem secondMoments :
    signedTrace (mul firstMatrix firstMatrix) = -4 ∧
    signedTrace mixed = 0 ∧
    signedTrace (mul secondMatrix secondMatrix) = -4 := by
  decide

/-- Exact Boltzmann weight of one basis state at the fitted parameter. -/
def firstWeight (i : Fin 8) : Rat :=
  (2 : Rat) ^ (-firstEnergy i)

/-- Exact probability of visible label zero in the fitted Gibbs state. -/
def fitProbability : Rat :=
  Fin.foldl 4 (fun total i => total + firstWeight ⟨i.val, by omega⟩) 0 /
    Fin.foldl 8 (fun total i => total + firstWeight i) 0

/-- The literal Boltzmann weights give a full-rank fitted visible mass 19/36, away from 1/2. -/
theorem fitProbabilityExact :
    fitProbability = 19 / 36 ∧ 1 / 2 < fitProbability ∧ fitProbability < 1 := by
  decide +kernel

/-- Reduced Hessian coefficient from a signed second moment and its normalization. -/
def hessianCoefficient (moment : Int) (denominator : Rat) : Rat :=
  -(moment : Rat) * (2 * fitProbability - 1) / denominator

/-- The exact diagonal coefficients are strictly positive and the mixed coefficient vanishes. -/
theorem curvatureCertificate :
    hessianCoefficient (signedTrace (mul firstMatrix firstMatrix)) 72 = 1 / 324 ∧
    hessianCoefficient (signedTrace mixed) 48 = 0 ∧
    hessianCoefficient (signedTrace (mul secondMatrix secondMatrix)) 32 = 1 / 144 ∧
    (0 : Rat) < 1 / 324 ∧ (0 : Rat) < 1 / 144 := by
  decide +kernel

end QbmStationaryRisk
