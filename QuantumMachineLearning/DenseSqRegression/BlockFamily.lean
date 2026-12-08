module

public import Init.Omega

/-!

# Exact integer parameters for two cited SQ regression monomials

Primary source: Mande–Shao, arXiv:2402.15686v3, Section 4, “Linear regression”,
equation (3) and Propositions 12–13.  The two algorithms cited there for the
same task are Bakshi–Tang (reference [4]) and Shao–Montanaro (reference [5]).

This module checks the integer arithmetic of those citations on two families
extracted from the source.  It does not reconstruct the complex matrices, prove
the communication reduction, or close the \(\kappa_F^2\) versus \(\kappa_F^4\) gap.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.DenseSqRegression

/-- Squared Frobenius norm of the Proposition 12 block family: one block of
squared scale `betaSq` and `k - 1` unit-norm blocks.  The source states this
count as `β_A² + k - 1` once each `|t_j⟩` is a unit vector. -/
def blockFrobeniusSq (betaSq k : Nat) : Nat :=
  betaSq + (k - 1)

/-- Smallest squared singular value of that block family.  The source's Gram
matrix is diagonal with entries `β_A², 1, …, 1`, so the minimum is `min(β_A², 1)`. -/
def blockSigmaMinSq (betaSq : Nat) : Nat :=
  min betaSq 1

/-- Largest squared singular value of the same diagonal Gram matrix. -/
def blockSigmaMaxSq (betaSq : Nat) : Nat :=
  max betaSq 1

/-- `κ² = σ_max² / σ_min²` from equation (3).  For `betaSq ≥ 1` the denominator
is `1`, so the quotient is exact. -/
def blockKappaSq (betaSq : Nat) : Nat :=
  blockSigmaMaxSq betaSq / blockSigmaMinSq betaSq

/-- `κ_F² = ‖A‖_F² / σ_min²` from equation (3), with the same exact denominator. -/
def blockKappaFSq (betaSq k : Nat) : Nat :=
  blockFrobeniusSq betaSq k / blockSigmaMinSq betaSq

/-- The source states that the Proposition 12 matrix has row sparsity `1`. -/
def blockRowSparsity : Nat := 1

/-- Numerator `β_b² + c` of the source's overlap ratio, where `c` stands for
`n²` times the sum of squared block inner products. -/
def blockOverlapNum (betaBSq overlapSq : Nat) : Nat :=
  betaBSq + overlapSq

/-- Denominator `β_b² + (k - 1) n²` of the same overlap ratio. -/
def blockOverlapDen (betaBSq k n : Nat) : Nat :=
  betaBSq + (k - 1) * n ^ 2

/-- Dimension of the Proposition 13 family `D_f H^{⊗ n}` when every diagonal
entry of `D_f` has absolute value `1`.  The source states `κ_F² = 2^n`. -/
def hadamardFamilyDim (n : Nat) : Nat :=
  2 ^ n

/-- `κ_F²` claimed for that family.  All singular values are stated to be `1`,
so this equals the squared Frobenius norm and the dimension. -/
def hadamardFamilyKappaFSq (n : Nat) : Nat :=
  2 ^ n

/-- `κ² = 1` claimed for the same family. -/
def hadamardFamilyKappaSq : Nat := 1

/-- `γ² = 1` claimed for the normalized right-hand side `|g⟩`. -/
def hadamardFamilyGammaSq : Nat := 1

/-- Every row of `H^{⊗ n}` is nonzero in all `2^n` coordinates. -/
def hadamardFamilyRowSparsity (n : Nat) : Nat :=
  2 ^ n

/-- Polynomial part of the Bakshi–Tang bound quoted by the source:
`κ_F⁴ κ¹⁰ / (ε² γ²)`.  Inputs are the squared parameters of equation (3);
`kappaSq ^ 5 = (κ²)^5 = κ¹⁰`, and the last two factors are the reciprocal
squares.  Polylogarithmic factors omitted by the source are not represented. -/
def bakshiTangMonomial (kappaFSq kappaSq epsSqDen gammaSqDen : Nat) : Nat :=
  kappaFSq ^ 2 * kappaSq ^ 5 * epsSqDen * gammaSqDen

/-- Polynomial part `s κ_F²` of the Shao–Montanaro row-sparse bound quoted by
the source.  The factor `log(1/ε)` and the hypothesis `γ = Θ(1)` are not
encoded; a caller must supply them separately. -/
def shaoMontanaroMonomial (sparsity kappaFSq : Nat) : Nat :=
  sparsity * kappaFSq

/-- Sampling lower-bound monomial `κ_F²` from Proposition 13, again with the
source's polylogarithmic factors omitted. -/
def denseSamplingLowerMonomial (kappaFSq : Nat) : Nat :=
  kappaFSq

/-- For every positive block scale, the smaller squared singular value is `1`. -/
theorem blockSigmaMinSq_of_one_le {betaSq : Nat} (hβ : 1 ≤ betaSq) :
    blockSigmaMinSq betaSq = 1 := by
  simpa [blockSigmaMinSq] using Nat.min_eq_right hβ

/-- For every positive block scale, the larger squared singular value is the scale. -/
theorem blockSigmaMaxSq_of_one_le {betaSq : Nat} (hβ : 1 ≤ betaSq) :
    blockSigmaMaxSq betaSq = betaSq := by
  simpa [blockSigmaMaxSq] using Nat.max_eq_left hβ

/-- Equation (3) gives `κ² = β_A²` whenever `β_A² ≥ 1`, because `σ_max² = β_A²`
and `σ_min² = 1`. -/
theorem blockKappaSq_of_one_le {betaSq : Nat} (hβ : 1 ≤ betaSq) :
    blockKappaSq betaSq = betaSq := by
  unfold blockKappaSq
  rw [blockSigmaMaxSq_of_one_le hβ, blockSigmaMinSq_of_one_le hβ, Nat.div_one]

/-- At the source's unit normalization `β_A² = 1` and for `k ≥ 1`,
`‖A‖_F² = k`. -/
theorem blockFrobeniusSq_unit {k : Nat} (hk : 1 ≤ k) :
    blockFrobeniusSq 1 k = k := by
  unfold blockFrobeniusSq
  omega

/-- At that same unit normalization, equation (3) gives `κ_F² = k` exactly,
not merely up to a `Θ` factor. -/
theorem blockKappaFSq_unit {k : Nat} (hk : 1 ≤ k) :
    blockKappaFSq 1 k = k := by
  unfold blockKappaFSq
  rw [blockFrobeniusSq_unit hk, blockSigmaMinSq_of_one_le (by omega : 1 ≤ 1), Nat.div_one]

/-- At the source's matched normalization `β_A² = k ≥ 1`, equation (3) gives
`κ_F² = 2k - 1`.  The source only writes `κ_F² = Θ(k)` for this choice. -/
theorem blockKappaFSq_matched {k : Nat} (hk : 1 ≤ k) :
    blockKappaFSq k k = 2 * k - 1 := by
  unfold blockKappaFSq blockFrobeniusSq
  rw [blockSigmaMinSq_of_one_le hk, Nat.div_one]
  omega

/-- The matched normalization therefore satisfies `κ_F² = 2κ² - 1`, so the two
condition numbers are not the same integer. -/
theorem matched_kappaFSq_from_kappaSq {k : Nat} (hk : 1 ≤ k) :
    blockKappaFSq k k = 2 * blockKappaSq k - 1 := by
  rw [blockKappaFSq_matched hk, blockKappaSq_of_one_le hk]

/-- On a disjoint Proposition 12 instance the overlap constant vanishes, so the
numerator at `β_b² = 1` is exactly `1`. -/
theorem unit_disjoint_overlap_num :
    blockOverlapNum 1 0 = 1 := rfl

/-- The corresponding denominator is `1 + (k - 1) n²`. -/
theorem unit_disjoint_overlap_den {k n : Nat} :
    blockOverlapDen 1 k n = 1 + (k - 1) * n ^ 2 := by
  simp [blockOverlapDen]

/-- For every disjoint instance with at least two players and a positive
coordinate length, this denominator is strictly larger than the numerator `1`.
The quoted Shao–Montanaro hypothesis `γ = Θ(1)` is therefore not an exact
`γ² = 1` statement on that family. -/
theorem unit_disjoint_overlap_den_gt_one {k n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    1 < blockOverlapDen 1 k n := by
  rw [unit_disjoint_overlap_den]
  have hk1 : 1 ≤ k - 1 := by omega
  have hn2 : 1 ≤ n ^ 2 := by
    have hmul : 1 ≤ n * n := by
      calc
        1 = 1 * 1 := by omega
        _ ≤ n * n := Nat.mul_le_mul hn hn
    simpa [Nat.pow_two] using hmul
  have hprod : 1 ≤ (k - 1) * n ^ 2 := by
    calc
      1 = 1 * 1 := by omega
      _ ≤ (k - 1) * n ^ 2 := Nat.mul_le_mul hk1 hn2
  omega

/-- The same denominator is unbounded as the instance grows, while the disjoint
numerator stays `1`.  No positive constant lower bound on `γ²` holds for the
whole unit-normalized disjoint family. -/
theorem unit_disjoint_overlap_unbounded (N : Nat) :
    ∃ k n : Nat, 2 ≤ k ∧ 1 ≤ n ∧ N < blockOverlapDen 1 k n ∧ blockOverlapNum 1 0 = 1 := by
  refine ⟨2, N + 1, by omega, by omega, ?_, rfl⟩
  rw [unit_disjoint_overlap_den]
  have hsq : N + 1 ≤ (N + 1) ^ 2 := by
    have h1 : 1 ≤ N + 1 := by omega
    have hmul : (N + 1) * 1 ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_left (N + 1) h1
    simpa [Nat.pow_two, Nat.mul_one] using hmul
  omega

/-- The source's claimed parameters of the Hadamard family identify `κ_F²`
with the dimension `2^n`. -/
theorem hadamardFamily_kappaF_eq_dim (n : Nat) :
    hadamardFamilyKappaFSq n = hadamardFamilyDim n := rfl

/-- On that family the row sparsity equals `κ_F²`. -/
theorem hadamardFamily_rowSparsity_eq_kappaF (n : Nat) :
    hadamardFamilyRowSparsity n = hadamardFamilyKappaFSq n := rfl

/-- Substituting the Hadamard parameters `κ_F² = 2^n`, `κ² = γ² = ε² = 1` into
the quoted Bakshi–Tang polynomial produces `2^{2n}`. -/
theorem hadamard_bakshiTang_eq_pow (n : Nat) :
    bakshiTangMonomial (hadamardFamilyKappaFSq n) hadamardFamilyKappaSq
        hadamardFamilyGammaSq hadamardFamilyGammaSq
      = 2 ^ (2 * n) := by
  unfold bakshiTangMonomial hadamardFamilyKappaFSq hadamardFamilyKappaSq hadamardFamilyGammaSq
  rw [Nat.one_pow]
  simp [Nat.mul_one]
  exact (Nat.pow_mul' 2 2 n).symm

/-- Substituting the same family's sparsity `s = 2^n` into the quoted
Shao–Montanaro polynomial `s κ_F²` produces the same `2^{2n}`.  This is a
substitution identity; it does not remove the citation's `log(1/ε)` factor. -/
theorem hadamard_shaoMontanaro_eq_pow (n : Nat) :
    shaoMontanaroMonomial (hadamardFamilyRowSparsity n) (hadamardFamilyKappaFSq n)
      = 2 ^ (2 * n) := by
  unfold shaoMontanaroMonomial hadamardFamilyRowSparsity hadamardFamilyKappaFSq
  exact ((Nat.pow_two (2 ^ n)).symm).trans (Nat.pow_mul' 2 2 n).symm

/-- At the fixed Hadamard normalization, the two cited polynomial parts agree. -/
theorem cited_upper_monomials_agree (n : Nat) :
    shaoMontanaroMonomial (hadamardFamilyRowSparsity n) (hadamardFamilyKappaFSq n)
      = bakshiTangMonomial (hadamardFamilyKappaFSq n) hadamardFamilyKappaSq
          hadamardFamilyGammaSq hadamardFamilyGammaSq := by
  rw [hadamard_shaoMontanaro_eq_pow, hadamard_bakshiTang_eq_pow]

/-- On that family the Bakshi–Tang polynomial is the sampling lower monomial
times another factor `κ_F²`.  The quartic-versus-quadratic gap is exactly this
integer factor. -/
theorem hadamard_quartic_gap (n : Nat) :
    bakshiTangMonomial (hadamardFamilyKappaFSq n) hadamardFamilyKappaSq
        hadamardFamilyGammaSq hadamardFamilyGammaSq
      = denseSamplingLowerMonomial (hadamardFamilyKappaFSq n) *
          hadamardFamilyKappaFSq n := by
  rw [hadamard_bakshiTang_eq_pow, denseSamplingLowerMonomial, hadamardFamilyKappaFSq]
  exact (Nat.pow_mul' 2 2 n).trans (Nat.pow_two (2 ^ n))

/-- At unit block normalization the same quartic-versus-quadratic identity holds
with `κ_F² = k` and `κ² = 1`.  The factors `1/ε²` and `1/γ²` are set to `1`
here only as a polynomial comparison; `unit_disjoint_overlap_den_gt_one` shows
that the family's disjoint overlap is not `γ² = 1`. -/
theorem unit_block_monomial_gap {k : Nat} (hk : 1 ≤ k) :
    bakshiTangMonomial (blockKappaFSq 1 k) (blockKappaSq 1) 1 1
      = denseSamplingLowerMonomial (blockKappaFSq 1 k) * blockKappaFSq 1 k := by
  have hF : blockKappaFSq 1 k = k := blockKappaFSq_unit hk
  have hκ : blockKappaSq 1 = 1 := blockKappaSq_of_one_le (by omega)
  unfold bakshiTangMonomial denseSamplingLowerMonomial
  rw [hF, hκ, Nat.one_pow, Nat.pow_two]
  simp [Nat.mul_one]

/-- Substituting the block family's row sparsity `1` makes the Shao–Montanaro
polynomial equal to the quadratic sampling monomial.  The citation's hypothesis
`γ = Θ(1)` is not supplied by this equality. -/
theorem unit_block_sparse_monomial_eq_lower {k : Nat} (hk : 1 ≤ k) :
    shaoMontanaroMonomial blockRowSparsity (blockKappaFSq 1 k)
      = denseSamplingLowerMonomial (blockKappaFSq 1 k) := by
  unfold shaoMontanaroMonomial denseSamplingLowerMonomial blockRowSparsity
  rw [blockKappaFSq_unit hk]
  exact Nat.one_mul k

end QuantumMachineLearning.DenseSqRegression
