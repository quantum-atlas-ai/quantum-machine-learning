module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPositive
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianMultilinearInterpolation
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Factorization of the interpolated Forrelation characters

A character of the chained coordinatewise product first factors
pointwise into two-block characters, one for each link. Fubini over
the actual independent Gaussian rows gives the expectation
factorization in arXiv:2008.07003v3, (5.14).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (toSign)

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- The character evaluated on a family of real block coordinates. -/
def forrelationChainCharacter {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (w : Fin (k + 1) → Fin N → ℝ) : ℝ :=
  ∏ j, ∏ i ∈ S j, w j i

/-- A character of the chained Hadamard product factors over its links. -/
theorem forrelation_chain_character_factor {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (left right : Fin k → Fin N → ℝ) :
    forrelationChainCharacter S (forrelationChainedMeans left right) =
      ∏ j : Fin k, (∏ i ∈ S j.castSucc, left j i) * ∏ i ∈ S j.succ, right j i := by
  let L (j : Fin (k + 1)) : ℝ := if h : j.val < k then ∏ i ∈ S j, left ⟨j.val, h⟩ i else 1
  let R (j : Fin (k + 1)) : ℝ := if h : 0 < j.val then ∏ i ∈ S j, right ⟨j.val - 1, by omega⟩ i else 1
  have hblock (j : Fin (k + 1)) : (∏ i ∈ S j, forrelationChainedMeans left right j i) = L j * R j := by
    simp only [forrelationChainedMeans, L, R, Finset.prod_mul_distrib]
    congr 1
    · by_cases h : j.val < k
      · simp only [dite_eq_left h]
      · simp only [dite_eq_right h, Finset.prod_const_one]
    · by_cases h : 0 < j.val
      · simp only [dite_eq_left h]
      · simp only [dite_eq_right h, Finset.prod_const_one]
  have hlast : L (Fin.last k) = 1 := by
    exact dite_eq_right (Nat.lt_irrefl k)
  have hfirst : R 0 = 1 := by
    exact dite_eq_right (Nat.lt_irrefl 0)
  have hL (j : Fin k) : L j.castSucc = ∏ i ∈ S j.castSucc, left j i := by
    dsimp only [L]
    rw [dite_eq_left (show j.castSucc.val < k from j.isLt)]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun a => left a i) (Fin.ext rfl)
  have hR (j : Fin k) : R j.succ = ∏ i ∈ S j.succ, right j i := by
    dsimp only [R]
    rw [dite_eq_left (show 0 < j.succ.val from Nat.succ_pos j.val)]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun a => right a i) (Fin.ext (Nat.succ_sub_one j.val))
  unfold forrelationChainCharacter
  simp_rw [hblock, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_castSucc L, Fin.prod_univ_succ R, hlast, hfirst, mul_one, one_mul]
  simp only [hL, hR]

/-- Scale the Gaussian row of link `j` by the square root of its own variance parameter. -/
def forrelationScaledRows {N k : ℕ} (t : Fin k → ℝ) (record : Fin k → Row (Fin N)) :
    Fin k → Row (Fin N) :=
  fun j => Real.sqrt (t j) • record j

/-- The same pointwise factorization on the actual smoothed Gaussian rows. -/
theorem forrelation_gaussian_chain_character_factor {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (S : Fin (k + 1) → Finset (Fin N))
    (record : Fin k → Row (Fin N)) :
    forrelationChainCharacter S (forrelationGaussianMeans H record) =
      ∏ j : Fin k, forrelationSmoothedBlockCharacter H (S j.castSucc) (S j.succ) (record j) :=
  forrelation_chain_character_factor S
    (fun j i => forrelationGaussianPhi (record j i))
    (fun j i => forrelationGaussianPhi (forrelationGaussianRight H (record j) i))

/-- The expectation of the chain character at independently chosen variances. -/
def forrelationGaussianChainCharacterMean {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) : ℝ :=
  ∫ record : Fin k → Row (Fin N),
    forrelationChainCharacter S (forrelationGaussianMeans H (forrelationScaledRows t record))
    ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N)))

/-- The single-link expectation of the two-block character. -/
def forrelationGaussianLinkMean {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) (t : ℝ) : ℝ :=
  ∫ x, forrelationSmoothedBlockCharacter H (S j.castSucc) (S j.succ) (Real.sqrt t • x)
    ∂(stdGaussian (Row (Fin N)))

/-- The expectation factorizes over the independent Gaussian links, as in (5.14). -/
theorem forrelation_gaussian_chain_character_mean_factor {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) :
    forrelationGaussianChainCharacterMean H S t = ∏ j, forrelationGaussianLinkMean H S j (t j) := by
  unfold forrelationGaussianChainCharacterMean
  simp_rw [forrelation_gaussian_chain_character_factor]
  exact integral_fintype_prod_eq_prod (fun j x =>
    forrelationSmoothedBlockCharacter H (S j.castSucc) (S j.succ) (Real.sqrt (t j) • x))


private theorem round_expect_chain_character {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (w : Fin (k + 1) → Fin N → ℝ) (hw : ∀ j i, |w j i| ≤ 1) :
    (forrelationRound w hw).expect (fun z => forrelationChainCharacter S (fun j i => toSign (z j i))) =
      forrelationChainCharacter S w := by
  let p (j : Fin (k + 1)) (i : Fin N) := forrelationRoundSign (w j i) (hw j i)
  let g (j : Fin (k + 1)) (z : Fin N → Bool) := ∏ i ∈ S j, toSign (z i)
  change (independentSampleLaw fun j => independentSampleLaw (p j)).expect (fun z => ∏ j, g j (z j)) =
    ∏ j, ∏ i ∈ S j, w j i
  rw [independentSampleLaw_expect_prod]
  apply Finset.prod_congr rfl
  intro j _
  let f (i : Fin N) (b : Bool) : ℝ := if i ∈ S j then toSign b else 1
  have hfilter : Finset.univ.filter (fun i => i ∈ S j) = S j := by ext i; simp
  have hg (z : Fin N → Bool) : g j z = ∏ i, f i (z i) := by
    simp only [g, f, ← Finset.prod_filter, hfilter]
  have hf (i : Fin N) : (p j i).expect (f i) = if i ∈ S j then w j i else 1 := by
    by_cases hi : i ∈ S j
    · simp only [f, ite_eq_left hi, p, forrelationRoundSign_expect]
    · simp only [f, ite_eq_right hi, FinDist.expect_const]
  calc
    _ = ∏ i, (p j i).expect (f i) :=
      (congrArg (independentSampleLaw (p j)).expect (funext hg)).trans (independentSampleLaw_expect_prod (p j) f)
    _ = _ := by simp only [hf, ← Finset.prod_filter, hfilter]

/-- At the all-ones variance, the interpolated character equals the
expectation of the character under the rounded positive law in Figure 1. -/
theorem forrelation_gaussian_chain_character_endpoint {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) :
    (forrelationGaussianPositive H k).expect (fun z => forrelationChainCharacter S (fun j i => toSign (z j i))) =
      forrelationGaussianChainCharacterMean H S (fun _ => 1) := by
  unfold forrelationGaussianPositive forrelationGaussianChainCharacterMean
  rw [forrelation_measure_round_expect_apply]
  refine integral_congr_ae (ae_of_all _ fun record => ?_)
  change (forrelationRound (forrelationGaussianMeans H record) (forrelationGaussianMeans_bound H record)).expect
      (fun z => forrelationChainCharacter S (fun j i => toSign (z j i))) =
    forrelationChainCharacter S (forrelationGaussianMeans H (forrelationScaledRows (fun _ => 1) record))
  have hscale : forrelationScaledRows (fun _ => 1) record = record := by
    funext j
    change Real.sqrt (1 : ℝ) • record j = record j
    rw [Real.sqrt_one, one_smul]
  rw [round_expect_chain_character, hscale]
end
end
end QuantumMachineLearning.Papers.MassiveData26
