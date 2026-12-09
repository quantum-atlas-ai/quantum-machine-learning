module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianFourierBound
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationPromiseGap
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTask
import Qatlib.Concepts.QueryComplexity.DegreeMethod.DegreeVariableDependence

/-!
# The Forrelation interpolation estimate on the numbered Boolean oracle

The block support, product sign laws, and Boolean Fourier expansion use
the same numbering as the Forrelation task. The estimate therefore
applies to the actual acceptance function of a query tree.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (toSign forrK)
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree transcript)
open Qatlib.Concepts.QueryComplexity.DegreeMethod.DegreeVariableDependence
open Qatlib.Concepts.ShadowModels.BooleanCubeFourier (cubeChar)
open scoped Classical

noncomputable section
@[expose] public section

/-- The coordinate numbering used by the Forrelation oracle. -/
def forrelationCoordinateEquiv (N k : ℕ) :
    (Σ _ : Fin (k + 1), Fin N) ≃ Fin ((k + 1) * N) :=
  (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv

/-- The correspondence between block inputs and the numbered Boolean oracle. -/
def forrelationBooleanInputEquiv (N k : ℕ) :
    (Fin (k + 1) → Fin N → Bool) ≃ (Fin ((k + 1) * N) → Bool) where
  toFun z p := z ((forrelationCoordinateEquiv N k).symm p).1 ((forrelationCoordinateEquiv N k).symm p).2
  invFun x j i := x (forrelationCoordinateEquiv N k ⟨j, i⟩)
  left_inv z := by funext j i; simp
  right_inv x := by funext p; simp

private def blockSupportEquiv (N k : ℕ) :
    (Fin (k + 1) → Finset (Fin N)) ≃ Finset (Σ _ : Fin (k + 1), Fin N) where
  toFun := forrelationBlockSupport
  invFun T j := Finset.univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin (k + 1), Fin N) ∈ T
  left_inv J := by funext j; ext i; simp [forrelationBlockSupport, Finset.mem_sigma]
  right_inv T := by
    ext a
    cases a
    simp [forrelationBlockSupport, Finset.mem_sigma]

private def numberedSupportEquiv (N k : ℕ) :
    (Fin (k + 1) → Finset (Fin N)) ≃ Finset (Fin ((k + 1) * N)) :=
  (blockSupportEquiv N k).trans (forrelationCoordinateEquiv N k).finsetCongr

private theorem numberedSupport_card {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N)) :
    (numberedSupportEquiv N k J).card = ∑ j, (J j).card := by
  simp [numberedSupportEquiv, blockSupportEquiv, forrelationBlockSupport, Finset.card_sigma]

private theorem block_character_numbered {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N))
    (z : Fin (k + 1) → Fin N → ℝ) :
    forrelationChainCharacter J z =
      ∏ p ∈ numberedSupportEquiv N k J,
        z ((forrelationCoordinateEquiv N k).symm p).1 ((forrelationCoordinateEquiv N k).symm p).2 := by
  simp [numberedSupportEquiv, blockSupportEquiv, forrelationBlockSupport,
    Finset.prod_map, Finset.prod_sigma, forrelationChainCharacter]

/-- Renaming coordinates preserves the biased coefficient, including the
product input masses and the centered normalized character. -/
theorem forrelation_product_fourier_coefficient_reindex {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (μ : ι → ℝ) (hμ : ∀ i, |μ i| < 1)
    (f : (ι → Bool) → ℝ) (J : Finset ι) :
    forrelationProductFourierCoefficient μ hμ f J =
      forrelationProductFourierCoefficient (fun j => μ (e.symm j)) (fun j => hμ (e.symm j))
        (fun y => f (fun i => y (e i))) (e.finsetCongr J) := by
  let E : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let q (j : κ) := forrelationRoundSign (μ (e.symm j)) (hμ (e.symm j)).le
  let g (y : κ → Bool) :=
    (∏ j, (q j).prob (y j)) *
      (f (fun i => y (e i)) *
        ∏ j, forrelationFourierFactor (μ (e.symm j)) (j ∈ e.finsetCongr J) (y j))
  change _ = ∑ y, g y
  rw [← E.sum_comp g]
  unfold forrelationProductFourierCoefficient
  apply Finset.sum_congr rfl
  intro x _
  have hp := e.prod_comp (fun j => (q j).prob (E x j))
  have hc := e.prod_comp (fun j =>
    forrelationFourierFactor (μ (e.symm j)) (j ∈ e.finsetCongr J) (E x j))
  have hprob : (∏ j, (q j).prob (E x j)) = ∏ i, (forrelationRoundSign (μ i) (hμ i).le).prob (x i) := by
    simpa [E, q, Equiv.arrowCongr] using hp.symm
  have hchar : (∏ j, forrelationFourierFactor (μ (e.symm j)) (j ∈ e.finsetCongr J) (E x j)) =
      ∏ i, forrelationFourierFactor (μ i) (i ∈ J) (x i) := by
    rw [← hc]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ J <;> simp [E, Equiv.arrowCongr, hi, forrelationFourierFactor]
  change _ = (∏ j, (q j).prob (E x j)) *
    (f (fun i => E x (e i)) *
      ∏ j, forrelationFourierFactor (μ (e.symm j)) (j ∈ e.finsetCongr J) (E x j))
  rw [hprob, hchar]
  simp [E, Equiv.arrowCongr]

private theorem chain_weight_numbered {N k L : ℕ}
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ)
    (μ : Fin (k + 1) → Fin N → ℝ) (hμ : ∀ j i, |μ j i| < 1) (l : ℕ) :
    forrelationChainBiasedFourierWeight S w μ hμ l =
      forrelationFourierWeight
        (fun p => μ ((forrelationCoordinateEquiv N k).symm p).1 ((forrelationCoordinateEquiv N k).symm p).2)
        (fun _ => hμ _ _)
        (fun x => forrelationChainPolynomial S w
          (fun j i => toSign (x (forrelationCoordinateEquiv N k ⟨j, i⟩)))) l := by
  let e := forrelationCoordinateEquiv N k
  let T := numberedSupportEquiv N k
  let F (x : Fin ((k + 1) * N) → Bool) :=
    forrelationChainPolynomial S w (fun j i => toSign (x (e ⟨j, i⟩)))
  let a (K : Finset (Fin ((k + 1) * N))) :=
    if K.card = l then |forrelationFourierCoefficient (fun p => μ (e.symm p).1 (e.symm p).2)
      (fun _ => hμ _ _) F K| else 0
  unfold forrelationChainBiasedFourierWeight forrelationFourierWeight
  simp only [Finset.sum_filter]
  change _ = ∑ K, a K
  rw [← T.sum_comp a]
  apply Finset.sum_congr rfl
  intro J _
  have hc := forrelation_product_fourier_coefficient_reindex e
    (fun p => μ p.1 p.2) (fun p => hμ p.1 p.2)
    (fun x => forrelationChainPolynomial S w (fun j i => toSign (x ⟨j, i⟩)))
    (forrelationBlockSupport J)
  change forrelationChainBiasedFourierCoefficient S w J μ hμ =
    forrelationFourierCoefficient (fun p => μ (e.symm p).1 (e.symm p).2) (fun _ => hμ _ _) F (T J) at hc
  simp only [a, T, numberedSupport_card, hc]

private def numberedFourierIndex (N k : ℕ) :
    Fin (Fintype.card (Finset (Fin ((k + 1) * N)))) ≃ Finset (Fin ((k + 1) * N)) :=
  (Fintype.equivFin _).symm

private theorem uniform_coeff_empty_eq {N k : ℕ} (f : (Fin ((k + 1) * N) → Bool) → ℝ) :
    uniformFourierCoeff ∅ f =
      (uniformLaw (Fin (k + 1) → Fin N → Bool)).expect (fun z => f (forrelationBooleanInputEquiv N k z)) := by
  let E := forrelationBooleanInputEquiv N k
  have hcard : Fintype.card (Fin (k + 1) → Fin N → Bool) = 2 ^ ((k + 1) * N) := by
    rw [Fintype.card_congr E]
    simp
  unfold uniformFourierCoeff FinDist.expect
  simp only [cubeChar, Finset.prod_empty, one_mul, uniformLaw, hcard, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.mul_sum]
  rw [E.sum_comp f]

private theorem boolean_expansion {N k : ℕ} (f : (Fin ((k + 1) * N) → Bool) → ℝ) :
    let I := numberedFourierIndex N k
    let S := fun i => (numberedSupportEquiv N k).symm (I i)
    let w := fun i => uniformFourierCoeff (I i) f
    (∀ z, forrelationChainPolynomial S w (fun j i => toSign (z j i)) = f (forrelationBooleanInputEquiv N k z)) ∧
      forrelationChainPolynomial S w (fun _ _ => 0) =
        (uniformLaw (Fin (k + 1) → Fin N → Bool)).expect (fun z => f (forrelationBooleanInputEquiv N k z)) := by
  dsimp only
  let I := numberedFourierIndex N k
  let T := numberedSupportEquiv N k
  let E := forrelationBooleanInputEquiv N k
  let S := fun i => T.symm (I i)
  let w := fun i => uniformFourierCoeff (I i) f
  refine ⟨fun z => ?_, ?_⟩
  · change forrelationChainPolynomial S w (fun j i => toSign (z j i)) = f (E z)
    unfold forrelationChainPolynomial
    simp only [block_character_numbered, S, T, Equiv.apply_symm_apply]
    change (∑ j, uniformFourierCoeff (I j) f * cubeChar (I j) (E z)) = f (E z)
    rw [I.sum_comp (fun K => uniformFourierCoeff K f * cubeChar K (E z))]
    exact (uniform_fourier_inversion f (E z)).symm
  · change forrelationChainPolynomial S w (fun _ _ => 0) = _
    unfold forrelationChainPolynomial
    simp only [block_character_numbered, S, T, Equiv.apply_symm_apply]
    have hc (K : Finset (Fin ((k + 1) * N))) : (∏ p ∈ K, (0 : ℝ)) = if K = ∅ then 1 else 0 := by
      by_cases hK : K = ∅
      · simp [hK]
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hK
        simp [hK, Finset.prod_eq_zero hp (f := fun _ => (0 : ℝ)) rfl]
    simp only [hc, w, mul_ite, mul_one, mul_zero]
    rw [I.sum_comp (fun K => if K = ∅ then uniformFourierCoeff K f else 0)]
    simpa using uniform_coeff_empty_eq (N := N) (k := k) f

/-- The Forrelation acceptance gap for any function of the numbered Boolean
oracle, bounded by its biased Fourier levels on the half-bias cube. -/
theorem forrelation_boolean_gap_le_fourier_weight {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (f : (Fin ((k + 1) * N) → Bool) → ℝ) (B : ℝ)
    (hB : ∀ (μ : Fin ((k + 1) * N) → ℝ) (hμ : ∀ i, |μ i| ≤ 1 / 2),
      (∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor N k l *
        forrelationFourierWeight μ (fun i => (hμ i).trans_lt (by norm_num)) f l) ≤ B) :
    |(forrelationGaussianPositive H k).expect (fun z => f (forrelationBooleanInputEquiv N k z)) -
      (uniformLaw (Fin (k + 1) → Fin N → Bool)).expect (fun z => f (forrelationBooleanInputEquiv N k z))| ≤ B := by
  let I := numberedFourierIndex N k
  let S := fun i => (numberedSupportEquiv N k).symm (I i)
  let w := fun i => uniformFourierCoeff (I i) f
  obtain ⟨hf, hzero⟩ := boolean_expansion (N := N) (k := k) f
  rw [← hzero, ← funext hf]
  apply forrelation_gaussian_positive_gap_le_fourier_weight hN hk H horth hflat S w B
  intro μ hμ
  let e := forrelationCoordinateEquiv N k
  let ν (p : Fin ((k + 1) * N)) := μ (e.symm p).1 (e.symm p).2
  have hν (p : Fin ((k + 1) * N)) : |ν p| ≤ 1 / 2 := hμ _ _
  have hF : (fun x => forrelationChainPolynomial S w (fun j i => toSign (x (e ⟨j, i⟩)))) = f := by
    funext x
    exact (hf ((forrelationBooleanInputEquiv N k).symm x)).trans
      (congrArg f ((forrelationBooleanInputEquiv N k).apply_symm_apply x))
  simpa only [chain_weight_numbered, ← hF] using hB ν hν

/-- Convert raw replies into the replies seen by a tree on the pinned oracle. -/
def forrelationRestrictedAnswerHistory {σ : Type} (ρ : σ → Option Bool) (q : List Bool → σ)
    (answers : List Bool) : List Bool :=
  answers.foldl (fun seen answer => seen ++ [(ρ (q seen)).getD answer]) []

/-- A tree on a restricted oracle can be evaluated at the original depth.
Pinned queries may read the same address and discard its actual answer. -/
def forrelationRestrictedTree {σ : Type} [DecidableEq σ] {r d : ℕ}
    (A : RandDecisionTree σ r d) (ρ : σ → Option Bool) : RandDecisionTree σ r d where
  weight := A.weight
  weight_nonneg := A.weight_nonneg
  weight_sum := A.weight_sum
  query s answers := A.query s (forrelationRestrictedAnswerHistory ρ (A.query s) answers)
  output s answers := A.output s (forrelationRestrictedAnswerHistory ρ (A.query s) answers)

private theorem restricted_history_eq {σ : Type} [DecidableEq σ] {r d : ℕ}
    (A : RandDecisionTree σ r d) (ρ : σ → Option Bool) (s : Fin r) (x : σ → Bool) (n : ℕ) :
    forrelationRestrictedAnswerHistory ρ (A.query s) (transcript (forrelationRestrictedTree A ρ) s x n) =
      transcript A s (fun i => (ρ i).getD (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [transcript, forrelationRestrictedAnswerHistory, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change forrelationRestrictedAnswerHistory ρ (A.query s) (transcript (forrelationRestrictedTree A ρ) s x n) ++
      [(ρ (A.query s (forrelationRestrictedAnswerHistory ρ (A.query s)
        (transcript (forrelationRestrictedTree A ρ) s x n)))).getD
          (x (A.query s (forrelationRestrictedAnswerHistory ρ (A.query s)
            (transcript (forrelationRestrictedTree A ρ) s x n))))] = _
    rw [ih]

/-- The restricted tree has exactly the original acceptance probability
on the oracle filled with the pinned bits. -/
theorem forrelation_restricted_tree_acceptProb {m r d : ℕ}
    (A : RandDecisionTree (Fin m) r d) (ρ : Fin m → Option Bool) (x : Fin m → Bool) :
    (forrelationRestrictedTree A ρ).acceptProb x = A.acceptProb (restrictForrelationInput ρ x) := by
  unfold RandDecisionTree.acceptProb
  apply Finset.sum_congr rfl
  intro s _
  change A.weight s * (if A.output s (forrelationRestrictedAnswerHistory ρ (A.query s)
    (transcript (forrelationRestrictedTree A ρ) s x d)) then 1 else 0) = _
  rw [restricted_history_eq]
  rfl

/-- The gap upper bound after transferring bounds on uniform Fourier
weights of the actual restricted acceptance functions as in Theorem 3.4. -/
theorem forrelation_tree_gap_le_uniform_restriction_weights {N k r d : ℕ}
    (hN : 0 < N) (hk : 0 < k) (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (A : RandDecisionTree (Fin ((k + 1) * N)) r d) (W : ℕ → ℝ)
    (hW : ∀ l ∈ Finset.Icc (k + 1) ((k + 1) * k), ∀ ρ : Fin ((k + 1) * N) → Option Bool,
      forrelationFourierWeight (fun _ => 0) (fun _ => by simp)
        (fun x => A.acceptProb (restrictForrelationInput ρ x)) l ≤ W l) :
    |(forrelationGaussianPositive H k).expect (fun z => A.acceptProb (forrelationBooleanInputEquiv N k z)) -
      (uniformLaw (Fin (k + 1) → Fin N → Bool)).expect (fun z => A.acceptProb (forrelationBooleanInputEquiv N k z))| ≤
      ∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor N k l * (4 ^ l * W l) := by
  apply forrelation_boolean_gap_le_fourier_weight hN hk H horth hflat A.acceptProb
  intro μ hμ
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ ?_
  · exact forrelation_biased_fourier_weight_le μ hμ A.acceptProb (W l) (hW l hl)
  · unfold forrelationFourierLevelFactor forrelationGaussianDimensionFactor
    positivity

/-- A uniform Fourier bound for all depth-d trees applies to the actual
restricted trees while retaining the same query budget. -/
theorem forrelation_tree_gap_le_uniform_depth_weights {N k r d : ℕ}
    (hN : 0 < N) (hk : 0 < k) (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (A : RandDecisionTree (Fin ((k + 1) * N)) r d) (W : ℕ → ℝ)
    (hW : ∀ l ∈ Finset.Icc (k + 1) ((k + 1) * k), ∀ T : RandDecisionTree (Fin ((k + 1) * N)) r d,
      forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤ W l) :
    |(forrelationGaussianPositive H k).expect (fun z => A.acceptProb (forrelationBooleanInputEquiv N k z)) -
      (uniformLaw (Fin (k + 1) → Fin N → Bool)).expect (fun z => A.acceptProb (forrelationBooleanInputEquiv N k z))| ≤
      ∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor N k l * (4 ^ l * W l) := by
  apply forrelation_tree_gap_le_uniform_restriction_weights hN hk H horth hflat A W
  intro l hl ρ
  rw [← funext (forrelation_restricted_tree_acceptProb A ρ)]
  exact hW l hl (forrelationRestrictedTree A ρ)

private theorem forrelation_oracle_score_block {n k : ℕ} (z : Fin (k + 1) → Fin (2 ^ n) → Bool) :
    forrelationOracleScore n (k + 1) (forrelationBooleanInputEquiv (2 ^ n) k z) =
      forrK (k + 1) (forrelationHadamard n) z := by
  unfold forrelationOracleScore
  apply congrArg (forrK (k + 1) (forrelationHadamard n))
  funext j i
  change forrelationBooleanInputEquiv (2 ^ n) k z (forrelationCoordinateEquiv (2 ^ n) k ⟨j, i⟩) = z j i
  simp [forrelationBooleanInputEquiv]

/-- A numbered Walsh Forrelation tree solving the actual promise must
have enough uniform Fourier weight at degrees from K through K(K-1).
The bound holds for any simultaneous upper bound on depth-d trees. -/
theorem forrelation_walsh_tree_promise_requires_fourier_weight {n k r d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (ε : ℝ) (hε : 0 ≤ ε)
    (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r d) (W : ℕ → ℝ)
    (hsolve : ∀ x ∈ forrelationOraclePromise n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹,
      1 - ε ≤ A.correctProb (forrelationOracleLabel n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹) x)
    (hW : ∀ l ∈ Finset.Icc (k + 1) ((k + 1) * k),
      ∀ T : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r d,
        forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤ W l) :
    let δ := ((32 : ℝ) ^ (k + 1))⁻¹
    6 * δ - 4 / (δ ^ 2 * ((2 ^ n : ℕ) : ℝ)) - 2 * ε ≤
      ∑ l ∈ Finset.Icc (k + 1) ((k + 1) * k), forrelationFourierLevelFactor (2 ^ n) k l * (4 ^ l * W l) := by
  let δ := ((32 : ℝ) ^ (k + 1))⁻¹
  let E := forrelationBooleanInputEquiv (2 ^ n) k
  let H := forrelationHadamard n
  have hN : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) hn.ne'
  have hδ : 0 < δ := by positivity
  have hf (x : Fin ((k + 1) * 2 ^ n) → Bool) : 0 ≤ A.acceptProb x ∧ A.acceptProb x ≤ 1 := by
    unfold RandDecisionTree.acceptProb
    refine ⟨Finset.sum_nonneg (fun s _ => mul_nonneg (A.weight_nonneg s) ?_), ?_⟩
    · split_ifs <;> norm_num
    · calc
        _ ≤ ∑ s, A.weight s * 1 := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (A.weight_nonneg s)
        _ = _ := by simp [A.weight_sum]
  have hzero (z : Fin (k + 1) → Fin (2 ^ n) → Bool) :
      |forrK (k + 1) H z| ≤ δ / 2 → A.acceptProb (E z) ≤ ε := by
    intro hz
    have hl : |forrelationOracleScore n (k + 1) (E z)| ≤ δ / 2 := by rwa [forrelation_oracle_score_block]
    have hp : E z ∈ forrelationOraclePromise n (k + 1) δ := Or.inr hl
    have ha := hsolve (E z) hp
    rw [RandDecisionTree.correctProb, (forrelationOracleLabel_low_iff n (k + 1) hδ hp).2 hl] at ha
    simp only [Bool.false_eq_true, ite_false] at ha
    linarith
  have hone (z : Fin (k + 1) → Fin (2 ^ n) → Bool) :
      δ ≤ forrK (k + 1) H z → 1 - ε ≤ A.acceptProb (E z) := by
    intro hz
    have hh : δ ≤ forrelationOracleScore n (k + 1) (E z) := by rwa [forrelation_oracle_score_block]
    have hp : E z ∈ forrelationOraclePromise n (k + 1) δ := Or.inl hh
    have ha := hsolve (E z) hp
    have hb : forrelationOracleLabel n (k + 1) δ (E z) = true := decide_eq_true hh
    rw [RandDecisionTree.correctProb, hb] at ha
    exact ha
  exact (forrelation_promise_acceptance_gap hN H (forrelationHadamard_orthogonal n) (forrelationHadamard_entry_sq n)
      ε hε (fun z => A.acceptProb (E z)) (fun z => hf (E z)) hzero hone).trans
    ((le_abs_self _).trans (forrelation_tree_gap_le_uniform_depth_weights (by omega) hk H
      (forrelationHadamard_orthogonal n) (forrelationHadamard_entry_sq n) A W hW))

end
end
end QuantumMachineLearning.Papers.MassiveData26
