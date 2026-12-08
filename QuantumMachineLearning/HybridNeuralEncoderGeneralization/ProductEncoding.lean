module

public import Qatlib.Foundations.PureStateMath.MixedState
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-!
# Physical product encodings and isolated wire differences

A product preparation is represented by its matrix entries on the full
computational basis. Normalization is derived from the local states. Splitting
out a wire reindexes the full matrix to its exact Kronecker form.

-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Qatlib.Foundations.PureStateMath

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The tensor product of an indexed family of local preparation matrices. -/
@[expose] public def productEncoding {I : Type*} [Fintype I] {B : I → Type*}
    (ρ : ∀ i, Matrix (B i) (B i) ℂ) : Matrix ((i : I) → B i) ((i : I) → B i) ℂ :=
  fun a b => ∏ i, ρ i (a i) (b i)

/-- The tensor product preserves positivity, by factoring all local matrices into Gram forms. -/
public theorem productEncoding_posSemidef {I : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
    [∀ i, Fintype (B i)] (ρ : ∀ i, Matrix (B i) (B i) ℂ) (hρ : ∀ i, (ρ i).PosSemidef) :
    (productEncoding ρ).PosSemidef := by
  classical
  choose a ha using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hρ i).nonneg
  have h : productEncoding ρ = (productEncoding a).conjTranspose * productEncoding a := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productEncoding, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : I) (k : B i) => star (a i k (x i)) * a i k (y i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [ha i]
    change ((a i).conjTranspose * a i) (x i) (y i) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The trace of the physical product matrix is the product of the local traces. -/
public theorem productEncoding_trace {I : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
    [∀ i, Fintype (B i)] (ρ : ∀ i, Matrix (B i) (B i) ℂ) :
    (productEncoding ρ).trace = ∏ i, (ρ i).trace := by
  classical
  unfold Matrix.trace productEncoding
  exact (Fintype.prod_sum (fun i j => ρ i j j)).symm

/-- Reindexing the normalized product by a finite system basis gives a density operator. -/
public theorem productEncoding_density {I : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
    [∀ i, Fintype (B i)] {D : ℕ} (e : ((i : I) → B i) ≃ Fin D)
    (ρ : ∀ i, Matrix (B i) (B i) ℂ) (hp : ∀ i, (ρ i).PosSemidef)
    (ht : ∀ i, (ρ i).trace = 1) : IsDensityOperator (Matrix.reindex e e (productEncoding ρ)) := by
  refine ⟨(productEncoding_posSemidef ρ hp).submatrix e.symm, ?_⟩
  calc
    _ = (productEncoding ρ).trace := e.symm.sum_comp (fun a => productEncoding ρ a a)
    _ = 1 := by simp [productEncoding_trace, ht]

/-- Switching to a wire-first basis identifies that wire and the rest of the product exactly. -/
public theorem productEncoding_split {I : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
    (ρ : ∀ i, Matrix (B i) (B i) ℂ) (j : I) :
    Matrix.reindex (Equiv.piSplitAt j B) (Equiv.piSplitAt j B) (productEncoding ρ) =
      (ρ j) ⊗ₖ productEncoding (fun i : {i // i ≠ j} => ρ i) := by
  ext x y
  let u := (Equiv.piSplitAt j B).symm x
  let v := (Equiv.piSplitAt j B).symm y
  have hx := (Equiv.piSplitAt j B).apply_symm_apply x
  have hy := (Equiv.piSplitAt j B).apply_symm_apply y
  change (∏ i, ρ i (u i) (v i)) =
    ρ j x.1 y.1 * ∏ i : {i // i ≠ j}, ρ i (x.2 i) (y.2 i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hjx : u j = x.1 := congrArg Prod.fst hx
  have hjy : v j = y.1 := congrArg Prod.fst hy
  rw [hjx, hjy]
  congr 1
  have hfilter : (Finset.univ : Finset I).erase j = Finset.univ.filter (fun i => i ≠ j) := by
    ext i
    simp
  rw [hfilter, ← Finset.prod_subtype_eq_prod_filter]
  have hfull : (Finset.univ : Finset I).subtype (fun i => i ≠ j) = Finset.univ := by
    ext i
    simp
  rw [hfull]
  apply Finset.prod_congr rfl
  intro i _
  have hix : u i = x.2 i := congrFun (congrArg Prod.snd hx) i
  have hiy : v i = y.2 i := congrFun (congrArg Prod.snd hy) i
  rw [hix, hiy]

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
