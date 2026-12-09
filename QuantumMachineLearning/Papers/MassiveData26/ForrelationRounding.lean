module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTestBudget
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Independent sign rounding in the Bansal–Sinha input law

Figure 1 of arXiv:2008.07003v3 rounds each coordinate independently
given the hidden vector of means. The identities below evaluate the
conditional Forrelation expectation and average it under a finite law
on those hidden means.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (forrK toSign)
open Matrix

noncomputable section
@[expose] public section

/-- Round a single mean in `[-1,1]` to a sign with that mean. -/
def forrelationRoundSign (x : ℝ) (hx : |x| ≤ 1) : FinDist Bool where
  prob b := if b then (1 + x) / 2 else (1 - x) / 2
  nonneg b := by
    obtain ⟨hx₀, hx₁⟩ := abs_le.mp hx
    cases b <;> simp <;> linarith
  sum_one := by simp; ring

@[simp] theorem forrelationRoundSign_expect (x : ℝ) (hx : |x| ≤ 1) :
    (forrelationRoundSign x hx).expect toSign = x := by
  simp [FinDist.expect, forrelationRoundSign, toSign]
  ring

/-- Sample every sign independently, conditional on the full matrix of means. -/
def forrelationRound {N k : ℕ} (w : Fin k → Fin N → ℝ) (hw : ∀ j i, |w j i| ≤ 1) :
    FinDist (Fin k → Fin N → Bool) :=
  independentSampleLaw fun j => independentSampleLaw fun i => forrelationRoundSign (w j i) (hw j i)

/-- The product of matrix entries along a path through the block indices. -/
def forrelationPathWeight {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (a : Fin k → Fin N) : ℝ :=
  ∏ j : Fin k, if h : j.val + 1 < k then H (a j) (a ⟨j.val + 1, h⟩) else 1

/-- The multilinear extension of the source Forrelation score. -/
def realForrelation {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (w : Fin k → Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ a : Fin k → Fin N, (∏ j, w j (a j)) * forrelationPathWeight H a

private theorem rounding_path_mean {N k : ℕ} (w : Fin k → Fin N → ℝ)
    (hw : ∀ j i, |w j i| ≤ 1) (a : Fin k → Fin N) :
    (forrelationRound w hw).expect (fun z => ∏ j, toSign (z j (a j))) =
      ∏ j, w j (a j) := by
  let p (j : Fin k) := independentSampleLaw (fun i => forrelationRoundSign (w j i) (hw j i))
  let f (j : Fin k) (z : Fin N → Bool) := toSign (z (a j))
  calc
    _ = ∏ j, (p j).expect (f j) := independentSampleLaw_expect_prod p f
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      change (independentSampleLaw (fun i => forrelationRoundSign (w j i) (hw j i))).expect
        (fun z => toSign (z (a j))) = w j (a j)
      exact (independentSampleLaw_expect_coord (fun i => forrelationRoundSign (w j i) (hw j i))
        (a j) toSign).trans (forrelationRoundSign_expect (w j (a j)) (hw j (a j)))

/-- Independent sign rounding preserves the multilinear Forrelation
expectation, including the normalization of equation (1.1). -/
theorem forrelation_round_expect {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin k → Fin N → ℝ) (hw : ∀ j i, |w j i| ≤ 1) :
    (forrelationRound w hw).expect (forrK k H) = realForrelation H w := by
  let p := forrelationRound w hw
  have hform (z : Fin k → Fin N → Bool) :
      forrK k H z = (N : ℝ)⁻¹ * ∑ a : Fin k → Fin N,
        (∏ j, toSign (z j (a j))) * forrelationPathWeight H a := rfl
  change p.expect (forrK k H) = realForrelation H w
  simp only [FinDist.expect, hform, realForrelation]
  calc
    _ = (N : ℝ)⁻¹ * ∑ a : Fin k → Fin N,
        (p.expect fun z => ∏ j, toSign (z j (a j))) * forrelationPathWeight H a := by
      simp only [FinDist.expect]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [show p.expect (fun z => ∏ j, toSign (z j (a j))) = ∏ j, w j (a j) from rounding_path_mean w hw a]

/-- First sample a hidden variable, then round the specified matrix of means. -/
def forrelationRoundMixture {X : Type} [Fintype X] {N k : ℕ}
    (p : FinDist X) (w : X → Fin k → Fin N → ℝ) (hw : ∀ x j i, |w x j i| ≤ 1) :
    FinDist (Fin k → Fin N → Bool) where
  prob z := ∑ x, p.prob x * (forrelationRound (w x) (hw x)).prob z
  nonneg z := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) ((forrelationRound _ _).nonneg z)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact p.sum_one

/-- The unconditional rounded Forrelation expectation is the mean of
the multilinear evaluation on the hidden matrix of biases. -/
theorem forrelation_round_mixture_expect {X : Type} [Fintype X] {N k : ℕ}
    (p : FinDist X) (H : Matrix (Fin N) (Fin N) ℝ)
    (w : X → Fin k → Fin N → ℝ) (hw : ∀ x j i, |w x j i| ≤ 1) :
    (forrelationRoundMixture p w hw).expect (forrK k H) =
      p.expect (fun x => realForrelation H (w x)) := by
  simp_rw [← forrelation_round_expect H (w _) (hw _)]
  change (∑ z : Fin k → Fin N → Bool,
    (∑ x, p.prob x * (forrelationRound (w x) (hw x)).prob z) * forrK k H z) =
      ∑ x, p.prob x * ∑ z, (forrelationRound (w x) (hw x)).prob z * forrK k H z
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The last step of Theorem 3.1 for class 1. A bounded score with
expectation at least `32δ` has mass at least `6δ` above the promise
threshold. The covariance calculation is separate from this step. -/
theorem forrelation_high_mass_of_mean {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : Hᵀ * H = 1)
    (p : FinDist (Fin k → Fin N → Bool)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmean : 32 * δ ≤ p.expect (forrK k H)) :
    6 * δ ≤ ∑ z, (if δ ≤ forrK k H z then p.prob z else 0) := by
  have hpoint (z : Fin k → Fin N → Bool) : forrK k H z ≤ δ + if δ ≤ forrK k H z then 1 else 0 := by
    by_cases hz : δ ≤ forrK k H z
    · rw [ite_eq_left hz]
      have hrange := Qatlib.Papers.KForrelation20.BornBaseline.forrelationRange
      unfold Qatlib.Papers.KForrelation20.BornBaseline.ForrelationRange at hrange
      exact (le_abs_self _).trans ((hrange N k H z hH).trans (by linarith))
    · rw [ite_eq_right hz, add_zero]
      exact (le_of_not_ge hz)
  have hmass : p.expect (forrK k H) ≤ δ +
      ∑ z, (if δ ≤ forrK k H z then p.prob z else 0) := by
    unfold FinDist.expect
    calc
      _ ≤ ∑ z, p.prob z * (δ + if δ ≤ forrK k H z then 1 else 0) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (p.nonneg z)
      _ = _ := by simp [mul_add, mul_ite, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one]
  linarith

/-- The chained bias vector in Figure 1. The left factor is absent in
the last block, and the right factor is absent in the first block. -/
def forrelationChainedMeans {N k : ℕ} (left right : Fin k → Fin N → ℝ)
    (j : Fin (k + 1)) (i : Fin N) : ℝ :=
  (if h : j.val < k then left ⟨j.val, h⟩ i else 1) *
    (if h : 0 < j.val then right ⟨j.val - 1, by omega⟩ i else 1)

theorem forrelationChainedMeans_bound {N k : ℕ} (left right : Fin k → Fin N → ℝ)
    (hl : ∀ j i, |left j i| ≤ 1) (hr : ∀ j i, |right j i| ≤ 1) :
    ∀ j i, |forrelationChainedMeans left right j i| ≤ 1 := by
  intro j i
  rw [forrelationChainedMeans, abs_mul]
  have hl' : |if h : j.val < k then left ⟨j.val, h⟩ i else 1| ≤ 1 := by
    split_ifs with h
    · exact hl _ _
    · simp
  have hr' : |if h : 0 < j.val then right ⟨j.val - 1, by omega⟩ i else 1| ≤ 1 := by
    split_ifs with h
    · exact hr _ _
    · simp
  exact (mul_le_mul hl' hr' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- A path through the chained means factors into one term for each link. -/
theorem forrelation_chained_path {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (left right : Fin k → Fin N → ℝ) (a : Fin (k + 1) → Fin N) :
    (∏ j, forrelationChainedMeans left right j (a j)) * forrelationPathWeight H a =
      ∏ j : Fin k, left j (a j.castSucc) * H (a j.castSucc) (a j.succ) * right j (a j.succ) := by
  unfold forrelationChainedMeans forrelationPathWeight
  rw [Finset.prod_mul_distrib,
    Fin.prod_univ_castSucc (fun j : Fin (k + 1) => if h : j.val < k then left ⟨j.val, h⟩ (a j) else 1),
    Fin.prod_univ_succ (fun j : Fin (k + 1) => if h : 0 < j.val then right ⟨j.val - 1, by omega⟩ (a j) else 1),
    Fin.prod_univ_castSucc (fun j : Fin (k + 1) => if h : j.val + 1 < k + 1 then
      H (a j) (a ⟨j.val + 1, h⟩) else 1)]
  have hlast₁ : ¬ (Fin.last k).val < k := Nat.lt_irrefl _
  have hlast₂ : ¬ (Fin.last k).val + 1 < k + 1 := Nat.lt_irrefl _
  simp only [dite_eq_right hlast₁, dite_eq_right hlast₂, Fin.val_zero, not_lt_zero,
    mul_one, Finset.prod_mul_distrib]
  have hl : (∏ j : Fin k, if h : j.castSucc.val < k then left ⟨j.castSucc.val, h⟩ (a j.castSucc) else 1) =
      ∏ j : Fin k, left j (a j.castSucc) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [dite_eq_left (show j.castSucc.val < k from j.isLt)]
    apply congrArg (fun t => left t (a j.castSucc))
    exact Fin.ext rfl
  have hr : (∏ j : Fin k, if h : 0 < j.succ.val then right ⟨j.succ.val - 1, by omega⟩ (a j.succ) else 1) =
      ∏ j : Fin k, right j (a j.succ) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [dite_eq_left (show 0 < j.succ.val from Nat.succ_pos j.val)]
    apply congrArg (fun t => right t (a j.succ))
    exact Fin.ext (Nat.succ_sub_one j.val)
  have hH : (∏ j : Fin k, if h : j.castSucc.val + 1 < k + 1 then
      H (a j.castSucc) (a ⟨j.castSucc.val + 1, h⟩) else 1) =
      ∏ j : Fin k, H (a j.castSucc) (a j.succ) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [dite_eq_left (show j.castSucc.val + 1 < k + 1 from Nat.succ_lt_succ j.isLt)]
    apply congrArg (fun t => H (a j.castSucc) (a t))
    exact Fin.ext rfl
  rw [hl, hr, hH]
  ac_rfl

/-- The independent-pair expectation step in Theorem 3.1. The provided
second moments are bounds on the rounded Gaussian pair means from
Lemma 4.6. The conclusion has the paper's factor `(1/32)^k` for a
chain with `k` links. -/
theorem forrelation_chained_pair_expect_lower {X : Type} [Fintype X] [DecidableEq X]
    {N k : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) (pairLaw : Fin k → FinDist X)
    (left right : Fin k → X → Fin N → ℝ)
    (hpair : ∀ j i l, H i l ^ 2 / 32 ≤ (pairLaw j).expect
      (fun x => left j x i * H i l * right j x l)) :
    (1 / 32 : ℝ) ^ k ≤ (independentSampleLaw pairLaw).expect (fun record =>
      realForrelation H (forrelationChainedMeans (fun j => left j (record j)) (fun j => right j (record j)))) := by
  let law := independentSampleLaw pairLaw
  let pathTerm (a : Fin (k + 1) → Fin N) (j : Fin k) (x : X) :=
    left j x (a j.castSucc) * H (a j.castSucc) (a j.succ) * right j x (a j.succ)
  have hpath (record : Fin k → X) :
      realForrelation H (forrelationChainedMeans (fun j => left j (record j)) (fun j => right j (record j))) =
        (N : ℝ)⁻¹ * ∑ a : Fin (k + 1) → Fin N, ∏ j, pathTerm a j (record j) := by
    unfold realForrelation
    congr 1
    exact Finset.sum_congr rfl fun a _ => forrelation_chained_path H _ _ a
  have hmean (a : Fin (k + 1) → Fin N) :
      law.expect (fun record => ∏ j, pathTerm a j (record j)) =
        ∏ j, (pairLaw j).expect (pathTerm a j) :=
    independentSampleLaw_expect_prod pairLaw (pathTerm a)
  calc
    _ = (N : ℝ)⁻¹ * (N : ℝ) ^ (k + 1) * ((N : ℝ)⁻¹ / 32) ^ k := by
      have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp only [pow_succ, div_pow, inv_pow, one_pow]
      field_simp
    _ = (N : ℝ)⁻¹ * ∑ _ : Fin (k + 1) → Fin N, ((N : ℝ)⁻¹ / 32) ^ k := by
      simp [mul_assoc]
    _ ≤ (N : ℝ)⁻¹ * ∑ a : Fin (k + 1) → Fin N, ∏ j, (pairLaw j).expect (pathTerm a j) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a _
      have hp : (∏ _ : Fin k, (N : ℝ)⁻¹ / 32) = ((N : ℝ)⁻¹ / 32) ^ k := Finset.prod_const _ |>.trans (by simp only [Finset.card_univ, Fintype.card_fin])
      rw [← hp]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => by
        have h := hpair j (a j.castSucc) (a j.succ)
        rwa [hH] at h)
    _ = _ := by
      simp_rw [hpath, ← hmean]
      change _ = law.expect _
      unfold FinDist.expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro record _
      ring

/-- The finite rounding of the chained input law has the positive-promise
mass asserted in Theorem 3.1 once the prescribed second moments of the
independent links are supplied. Here the source arity is `k + 1`. -/
theorem forrelation_rounded_pair_high_mass {X : Type} [Fintype X] [DecidableEq X]
    {N k : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) (pairLaw : Fin k → FinDist X)
    (left right : Fin k → X → Fin N → ℝ)
    (hl : ∀ j x i, |left j x i| ≤ 1) (hr : ∀ j x i, |right j x i| ≤ 1)
    (hpair : ∀ j i l, H i l ^ 2 / 32 ≤ (pairLaw j).expect
      (fun x => left j x i * H i l * right j x l)) :
    let δ : ℝ := ((32 : ℝ) ^ (k + 1))⁻¹
    let w := fun record : Fin k → X => forrelationChainedMeans
      (fun j => left j (record j)) (fun j => right j (record j))
    let p := forrelationRoundMixture (independentSampleLaw pairLaw) w
      (fun record => forrelationChainedMeans_bound _ _ (fun j => hl j (record j)) (fun j => hr j (record j)))
    6 * δ ≤ ∑ z, (if δ ≤ forrK (k + 1) H z then p.prob z else 0) := by
  dsimp only
  apply forrelation_high_mass_of_mean H horth _ (by positivity)
  rw [forrelation_round_mixture_expect]
  have he : (32 : ℝ) * ((32 : ℝ) ^ (k + 1))⁻¹ = (1 / 32 : ℝ) ^ k := by
    rw [pow_succ, _root_.mul_inv_rev, _root_.one_div_pow]
    calc
      _ = ((32 : ℝ) * (32 : ℝ)⁻¹) * ((32 : ℝ) ^ k)⁻¹ := by rw [mul_assoc]
      _ = _ := by norm_num [one_div]
  rw [he]
  exact forrelation_chained_pair_expect_lower hN H hflat pairLaw left right hpair

end
end
end QuantumMachineLearning.Papers.MassiveData26
