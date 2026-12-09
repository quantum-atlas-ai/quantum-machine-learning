module

public import QuantumMachineLearning.Papers.MassiveData26.WeightedDiscrepancy
public import QuantumMachineLearning.Papers.MassiveData26.IndependentXor
import Mathlib.Logic.Equiv.Fin.Basic

/-!

# Parity bounds for blocks of the actual inner-product gadget

Corollaries E.12 and E.13 of arXiv:2604.07639v2 concern the parity of a
selected set of gadget outputs. For the inner-product gadget of E.40,
that parity is the ordinary inner-product gadget on the concatenated
bits. The two sides are independent and may each be internally correlated.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The alphabet of m blocks, each of width b. -/
abbrev BlockBits (m b : ℕ) := Fin m → BitString b

/-- Flatten blocks in row-major order on the finite register. -/
def flattenBlocks (m b : ℕ) : BlockBits m b ≃ BitString (m * b) :=
  (Equiv.curry (Fin m) (Fin b) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

/-- XOR the gadget bit from every block. -/
def innerProductBlockParity {m b : ℕ} (u v : BlockBits m b) : Bool :=
  xorRecord (fun i => innerProductNoise (u i) (v i))

/-- The sign of the parity is the Walsh kernel on the flattened blocks. -/
theorem innerProductBlockParity_sign {m b : ℕ} (u v : BlockBits m b) :
    xorBitSign (innerProductBlockParity u v) = walshKernel (flattenBlocks m b u) (flattenBlocks m b v) := by
  rw [innerProductBlockParity, xorBitSign_record]
  simp only [xorBitSign, sign_innerProductNoise, walshKernel]
  rw [← Fintype.prod_prod_type' (fun i j => if u i j && v i j then (-1 : ℝ) else 1)]
  refine Fintype.prod_equiv finProdFinEquiv _ _ (fun i => ?_)
  have h (x : BlockBits m b) :
      flattenBlocks m b x (finProdFinEquiv i) = x i.1 i.2 := by
    change x (finProdFinEquiv.symm (finProdFinEquiv i)).1
      (finProdFinEquiv.symm (finProdFinEquiv i)).2 = _
    rw [Equiv.symm_apply_apply]
  rw [h u, h v]

/-- The signed sum over an arbitrary rectangle of inner-product blocks. -/
theorem innerProductBlockParity_rectangle {m b : ℕ} (S T : Finset (BlockBits m b)) :
    |∑ u ∈ S, ∑ v ∈ T, xorBitSign (innerProductBlockParity u v)| ≤
      (1 / Real.sqrt ((2 : ℝ) ^ (m * b))) * ((2 : ℝ) ^ (m * b)) ^ 2 := by
  let f := (flattenBlocks m b).toEmbedding
  have h := innerProduct_discrepancyAtMost (m * b) (S.map f) (T.map f)
  apply (le_trans _ ((div_le_iff₀ (by positivity)).mp h))
  simp only [Finset.sum_map, xorBitSign, sign_innerProductNoise] at *
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact innerProductBlockParity_sign u v

/-- The E.12 parity bias bound for the actual inner-product blocks, in
terms of the maximum point masses on the two input sides. -/
theorem innerProductBlockParity_bias_le {m b : ℕ} (p q : FinDist (BlockBits m b))
    (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : ∀ u, p.prob u ≤ P)
    (hq : ∀ v, q.prob v ≤ Q) :
    |p.expect (fun u => q.expect (fun v => xorBitSign (innerProductBlockParity u v)))| ≤
      P * Q * ((1 / Real.sqrt ((2 : ℝ) ^ (m * b))) * ((2 : ℝ) ^ (m * b)) ^ 2) :=
  weightedRectangle_bias_le _ _ innerProductBlockParity_rectangle p.prob q.prob P Q hP hQ
    p.nonneg hp q.nonneg hq

/-- The E.13 probability estimate for a first-side input whose conditional
parity bias exceeds the given threshold. -/
theorem innerProductBlockParity_bad_rows_le {m b : ℕ} (p q : FinDist (BlockBits m b))
    (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : ∀ u, p.prob u ≤ P)
    (hq : ∀ v, q.prob v ≤ Q) (ε : ℝ) (hε : 0 < ε) :
    (∑ u ∈ Finset.univ.filter (fun u => ε < bitBias q (fun v => innerProductBlockParity u v)),
      p.prob u) ≤ 2 * (P * Q * ((1 / Real.sqrt ((2 : ℝ) ^ (m * b))) *
        ((2 : ℝ) ^ (m * b)) ^ 2)) / ε :=
  weightedRectangle_bad_row_mass_le _ _ innerProductBlockParity_rectangle p q P Q hP hQ hp hq ε hε

end
end
end QuantumMachineLearning.Papers.MassiveData26
