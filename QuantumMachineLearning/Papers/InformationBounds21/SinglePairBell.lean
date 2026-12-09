module

public import QuantumMachineLearning.Papers.InformationBounds21.TwoCopyReadout
public import Qatlib.Concepts.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The four Bell outcomes for one qubit pair

The row labels follow the order `I, X, Y, Z` from Appendix E.1(a)
of arXiv:2101.02464v2. The same measurement is used in Appendix D.2
of arXiv:2112.00778v1. The two Bell outcome bits encode the signs of
the tensor products of X and Z. The sign of the tensor product of Y
is the negative product of those signs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.ChannelTheory.Stinespring
open scoped BigOperators Matrix Kronecker

noncomputable section
@[expose] public section

/-- The one-qubit operators in the order identity, X, Y, Z. -/
def bellPauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then 1 else if a = 1 then pauliX else if a = 2 then pauliY else pauliZ

/-- The unnormalized real Bell vector. The second bit chooses the parity of the two
computational labels and the first bit chooses the relative sign. -/
def bellAmplitude (o : Bool × Bool) (i : Fin 2 × Fin 2) : ℂ :=
  if (i.1 ≠ i.2 ↔ o.2 = true) then
    if i.1 = 1 ∧ o.1 = true then -1 else 1
  else 0

/-- Each Bell vector has squared norm two, so its outer product is divided by two. -/
def bellEffect (o : Bool × Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => bellAmplitude o i * bellAmplitude o j / 2

/-- The real score of a Bell outcome for the requested Pauli observable. -/
def bellScore (a : Fin 4) (o : Bool × Bool) : ℝ :=
  let sx : ℝ := if o.1 then -1 else 1
  let sz : ℝ := if o.2 then -1 else 1
  if a = 0 then 1 else if a = 1 then sx else if a = 2 then -(sx * sz) else sz

/-- The score is a sign for each observable and outcome. -/
theorem abs_bellScore (a : Fin 4) (o : Bool × Bool) : |bellScore a o| = 1 := by
  rcases o with ⟨sx, sz⟩
  fin_cases a <;> cases sx <;> cases sz <;> norm_num [bellScore]

/-- Each local Pauli matrix is Hermitian. -/
theorem bellPauli_conjTranspose (a : Fin 4) : (bellPauli a)ᴴ = bellPauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [bellPauli, pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.conjTranspose_apply]

/-- Bell amplitudes have real entries, even for the Bell vector with odd parity and odd phase. -/
theorem star_bellAmplitude (o : Bool × Bool) (i : Fin 2 × Fin 2) :
    star (bellAmplitude o i) = bellAmplitude o i := by
  unfold bellAmplitude
  split
  · split <;> simp
  · simp

/-- The four Bell effects resolve the identity. -/
theorem sum_bellEffect : (∑ o, bellEffect o) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [Matrix.sum_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      bellEffect, bellAmplitude]

/-- The same four effects resolve all four doubled Pauli operators with outcome-dependent signs. -/
theorem bellEffect_signed_resolution (a : Fin 4) :
    (∑ o, (bellScore a o : ℂ) • bellEffect o) = bellPauli a ⊗ₖ bellPauli a := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases a <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, bellScore, bellEffect, bellAmplitude,
      bellPauli, pauliX, pauliY, pauliZ, Complex.I_mul_I]

/-- For one qubit, the actual four Bell effects give the two-copy signed mean of Eq. (E8). -/
theorem singlePairBell_signed_mean (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 4) :
    (∑ o, (bellScore a o : ℂ) * twoCopyWeight ρ (bellEffect o)) =
      Matrix.trace (bellPauli a * ρ) ^ 2 :=
  twoCopyWeight_signed_sum ρ (bellPauli a) bellEffect (bellScore a)
    (bellEffect_signed_resolution a)

end
end
end QuantumMachineLearning.Papers.InformationBounds21
