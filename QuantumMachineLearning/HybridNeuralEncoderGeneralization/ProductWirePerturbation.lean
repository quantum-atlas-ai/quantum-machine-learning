module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ProductEncoding
public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Trace-norm price of one encoded wire

When only one wire changes, tensoring its local difference with the density
operator on all other wires preserves the local trace norm exactly.

-/

open scoped MatrixOrder ComplexOrder Kronecker

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- A positive semidefinite trace-one spectator preserves an arbitrary matrix's
trace norm when tensored with that matrix. -/
public theorem traceNorm_tensor_unit_trace {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (hB : B.PosSemidef) (ht : B.trace = 1) :
    (A ⊗ₖ B).traceNorm = A.traceNorm := by
  let R := CFC.sqrt (A.conjTranspose * A)
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : CFC.sqrt ((A ⊗ₖ B).conjTranspose * (A ⊗ₖ B)) = R ⊗ₖ B := by
    apply CFC.sqrt_unique _ (hR.kronecker hB).nonneg
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hB.isHermitian]
    have hR' : R * R = A.conjTranspose * A :=
      CFC.sqrt_mul_sqrt_self _ A.posSemidef_conjTranspose_mul_self.nonneg
    rw [hR']
  unfold Matrix.traceNorm
  change (CFC.sqrt ((A ⊗ₖ B).conjTranspose * (A ⊗ₖ B))).trace.re = R.trace.re
  rw [hs, Matrix.trace_kronecker, ht, mul_one]

/-- The full encoded-state distance for a one-wire change is precisely its local trace distance. -/
public theorem productEncoding_oneWire_traceNorm {I : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (ρ σ : ∀ i, Matrix (B i) (B i) ℂ) (j : I)
    (hsame : ∀ i, i ≠ j → ρ i = σ i)
    (hp : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1) :
    (productEncoding ρ - productEncoding σ).traceNorm = (ρ j - σ j).traceNorm := by
  let e := Equiv.piSplitAt j B
  let τ := productEncoding (fun i : {i // i ≠ j} => ρ i)
  have hτ : τ.PosSemidef := productEncoding_posSemidef _ (fun i => hp i)
  have htr : τ.trace = 1 := by
    unfold τ
    rw [productEncoding_trace]
    simp [ht]
  have hrest : (fun i : {i // i ≠ j} => σ (i : I)) = (fun i : {i // i ≠ j} => ρ (i : I)) := by
    funext i
    exact (hsame i i.2).symm
  rw [← Qatlib.Concepts.SchattenDiamond.DiamondNorm.diamond_traceNorm_reindex
    e (productEncoding ρ - productEncoding σ)]
  change (Matrix.reindex (Equiv.piSplitAt j B) (Equiv.piSplitAt j B) (productEncoding ρ) -
    Matrix.reindex (Equiv.piSplitAt j B) (Equiv.piSplitAt j B) (productEncoding σ)).traceNorm = _
  rw [productEncoding_split, productEncoding_split, hrest]
  change (ρ j ⊗ₖ τ - σ j ⊗ₖ τ).traceNorm = _
  have hdiff : ρ j ⊗ₖ τ - σ j ⊗ₖ τ = (ρ j - σ j) ⊗ₖ τ := by
    apply Matrix.ext
    intro x y
    rcases x with ⟨i, a⟩
    rcases y with ⟨k, b⟩
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, sub_mul]
  rw [hdiff, traceNorm_tensor_unit_trace _ _ hτ htr]

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
