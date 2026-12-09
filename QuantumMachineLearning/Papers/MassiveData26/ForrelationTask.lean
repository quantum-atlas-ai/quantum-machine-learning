module

public import QuantumMachineLearning.Papers.MassiveData26.Model
public import Qatlib.Papers.KForrelation20.MainResults.InputDistribution
import Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!

# Forrelation as a concrete NOPE oracle property

The oracle has K blocks of length 2^n, the transform is the normalized
Walsh matrix, and the two promise classes are the Bansal–Sinha classes
used in Lemma E.39 of arXiv:2604.07639v2. The inner-product encoding is
surjective on each entry, as required by the NOPE data law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Papers.KForrelation20.MainResults (forrK)
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel)
open scoped BigOperators Classical Matrix

noncomputable section
@[expose] public section

/-- Reindex the Walsh transform onto the numbered address register. -/
def forrelationAddressEquiv (n : ℕ) : Fin (2 ^ n) ≃ BitString n :=
  (Fintype.equivFinOfCardEq (by simp [BitString])).symm

/-- The normalized real Hadamard used by the Forrelation statistic. -/
def forrelationHadamard (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  (innerProductMatrix n).submatrix (forrelationAddressEquiv n) (forrelationAddressEquiv n)

theorem forrelationHadamard_orthogonal (n : ℕ) :
    (forrelationHadamard n)ᵀ * forrelationHadamard n = 1 := by
  rw [forrelationHadamard, transpose_submatrix, submatrix_mul_equiv,
    innerProductMatrix_transpose_mul_self]
  ext i j
  simp [Matrix.one_apply]

/-- Every entry of the normalized Walsh matrix has square `1 / 2^n`. -/
theorem forrelationHadamard_entry_sq (n : ℕ) (i j : Fin (2 ^ n)) :
    forrelationHadamard n i j ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  simp only [forrelationHadamard, Matrix.submatrix_apply, innerProductMatrix, div_pow, Nat.cast_pow,
    Nat.cast_ofNat, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) ^ n), ← one_div]
  congr 1
  unfold walshKernel
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> norm_num

/-- The numbered oracle is read by the source Forrelation statistic as
K blocks of N Boolean values. -/
def forrelationOracleScore (n k : ℕ) (oracle : Fin (k * 2 ^ n) → Bool) : ℝ :=
  forrK k (forrelationHadamard n) (fun i j => oracle (finProdFinEquiv (i, j)))

/-- The actual promise admits large positive Forrelation and small
absolute Forrelation as its two alternatives. -/
def forrelationOraclePromise (n k : ℕ) (δ : ℝ) : Set (Fin (k * 2 ^ n) → Bool) :=
  {o | δ ≤ forrelationOracleScore n k o ∨ |forrelationOracleScore n k o| ≤ δ / 2}

/-- Return the high-promise label when the Forrelation score is large. -/
def forrelationOracleLabel (n k : ℕ) (δ : ℝ) (o : Fin (k * 2 ^ n) → Bool) : Bool :=
  decide (δ ≤ forrelationOracleScore n k o)

theorem forrelationOracleLabel_low_iff (n k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {o : Fin (k * 2 ^ n) → Bool} (ho : o ∈ forrelationOraclePromise n k δ) :
    forrelationOracleLabel n k δ o = false ↔ |forrelationOracleScore n k o| ≤ δ / 2 := by
  change (δ ≤ forrelationOracleScore n k o ∨ |forrelationOracleScore n k o| ≤ δ / 2) at ho
  rw [forrelationOracleLabel, decide_eq_false_iff_not]
  refine ⟨fun h => ho.resolve_left h, ?_⟩
  intro hsmall hlarge
  linarith [le_abs_self (forrelationOracleScore n k o)]

/-- Any desired Boolean oracle bit is encoded using the first coordinate. -/
theorem innerProductNoise_surjective {b : ℕ} (hb : 0 < b) (value : Bool) :
    ∃ u v : BitString b, innerProductNoise u v = value := by
  let i₀ : Fin b := ⟨0, hb⟩
  let u : BitString b := fun i => decide (i = i₀)
  let v : BitString b := fun i => value && decide (i = i₀)
  refine ⟨u, v, ?_⟩
  cases value
  · simp [innerProductNoise, v]
  · have h : Finset.univ.filter (fun i => u i && v i) = {i₀} := by ext i; simp [u, v]
    rw [innerProductNoise, h]
    simp

/-- The concrete NOPE task for the Forrelation oracle, with exact
encoding fibers and a finite product of sampled addresses. -/
def forrelationNOPE (n k T b : ℕ) (hk : 0 < k) (hT : 0 < T) (hb : 0 < b) (δ : ℝ) :
    NOPE (k * 2 ^ n) T b where
  Npos := Nat.mul_pos hk (by positivity)
  Tpos := hT
  bpos := hb
  promise := forrelationOraclePromise n k δ
  property := forrelationOracleLabel n k δ
  encoding := innerProductNoise
  encoding_nonempty o := by
    choose left right h using fun i => innerProductNoise_surjective hb (o i)
    exact ⟨fun s => if s then right else left, h⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
