module

public import Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average-case learning from a finite prediction cover

Appendix C.2 of arXiv:2101.02464v2 trains by least squares on single-copy
measurement outcomes. The tail bounds here use the same variance control
with a fixed exponential tilt. This gives the logarithmic dependence on
the cover size and inverse-linear dependence on the target mean-square error.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (chernoff_upper)
open scoped BigOperators

noncomputable section
@[expose] public section

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The law of one training record, using a classically chosen input and one
measurement of the corresponding output state. -/
def trainingPairLaw (input : FinDist X) (outcome : X → FinDist Y) : FinDist (X × Y) where
  prob xy := input.prob xy.1 * (outcome xy.1).prob xy.2
  nonneg xy := mul_nonneg (input.nonneg xy.1) ((outcome xy.1).nonneg xy.2)
  sum_one := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, (outcome _).sum_one, mul_one, input.sum_one]

/-- Prediction error averaged over the classical input distribution. -/
def predictionRisk (input : FinDist X) (f target : X → ℝ) : ℝ :=
  ∑ x, input.prob x * (f x - target x) ^ 2

/-- The loss difference against the true conditional mean on a single training record. -/
def excessSquareLoss (readout : Y → ℝ) (f target : X → ℝ) (xy : X × Y) : ℝ :=
  (f xy.1 - readout xy.2) ^ 2 - (target xy.1 - readout xy.2) ^ 2

/-- If the conditional mean equals the target, the mean excess loss equals
prediction risk. The second moment is at most sixteen times the risk. -/
theorem excessSquareLoss_moments (input : FinDist X) (outcome : X → FinDist Y)
    (readout : Y → ℝ) (f target : X → ℝ)
    (hread : ∀ y, |readout y| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (ht : ∀ x, |target x| ≤ 1)
    (hmean : ∀ x, (outcome x).expect readout = target x) :
    (trainingPairLaw input outcome).expect (excessSquareLoss readout f target) =
        predictionRisk input f target ∧
    (trainingPairLaw input outcome).expect (fun xy => (excessSquareLoss readout f target xy) ^ 2) ≤
        16 * predictionRisk input f target := by
  have expand (x : X) (y : Y) : excessSquareLoss readout f target (x, y) =
      (f x - target x) ^ 2 + 2 * (f x - target x) * (target x - readout y) := by
    unfold excessSquareLoss
    ring
  have hsum (x : X) :
      (∑ y, (outcome x).prob y * (target x - readout y)) = 0 := by
    have hm := hmean x
    unfold FinDist.expect at hm
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (outcome x).sum_one,
      one_mul, hm, sub_self]
  constructor
  · unfold FinDist.expect predictionRisk
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    change (∑ y, input.prob x * (outcome x).prob y *
      excessSquareLoss readout f target (x, y)) = _
    simp only [expand, mul_add, ← mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, (outcome x).sum_one, mul_one]
    have hz : (∑ y, (input.prob x * (outcome x).prob y * 2 * (f x - target x)) *
        (target x - readout y)) = 0 := by
      calc
        _ = input.prob x * 2 * (f x - target x) *
            ∑ y, (outcome x).prob y * (target x - readout y) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
        _ = 0 := by rw [hsum, mul_zero]
    simp only [hz, add_zero]
  · have pointwise (xy : X × Y) :
        (excessSquareLoss readout f target xy) ^ 2 ≤ 16 * (f xy.1 - target xy.1) ^ 2 := by
      have habs : |f xy.1 + target xy.1 - 2 * readout xy.2| ≤ 4 := by
        have ha := abs_le.mp (hf xy.1)
        have hb := abs_le.mp (ht xy.1)
        have hc := abs_le.mp (hread xy.2)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, show (4 : ℝ) ^ 2 = 16 by norm_num] at hs
      have hid : excessSquareLoss readout f target xy =
          (f xy.1 - target xy.1) * (f xy.1 + target xy.1 - 2 * readout xy.2) := by
        unfold excessSquareLoss
        ring
      rw [hid, mul_pow, mul_comm (16 : ℝ)]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    unfold FinDist.expect predictionRisk
    calc
      _ ≤ ∑ xy, (trainingPairLaw input outcome).prob xy * (16 * (f xy.1 - target xy.1) ^ 2) :=
        Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (pointwise xy)
        ((trainingPairLaw input outcome).nonneg xy)
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        change (∑ y, input.prob x * (outcome x).prob y *
          (16 * (f x - target x) ^ 2)) = _
        calc
          _ = (16 * (input.prob x * (f x - target x) ^ 2)) * ∑ y, (outcome x).prob y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun y _ => by ring)
          _ = _ := by rw [(outcome x).sum_one, mul_one]

omit [Fintype X] [Fintype Y] in
private theorem excessSquareLoss_abs_le (readout : Y → ℝ) (f target : X → ℝ)
    (hread : ∀ y, |readout y| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (ht : ∀ x, |target x| ≤ 1)
    (xy : X × Y) : |excessSquareLoss readout f target xy| ≤ 4 := by
  have sqBound (s : ℝ) (hs : |s| ≤ 1) : (s - readout xy.2) ^ 2 ≤ 4 := by
    have h : |s - readout xy.2| ≤ 2 := by
      have ha := abs_le.mp hs
      have hb := abs_le.mp (hread xy.2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
  unfold excessSquareLoss
  exact abs_le.mpr ⟨by linarith [sqBound (target xy.1) (ht _), sq_nonneg (f xy.1 - readout xy.2)],
    by linarith [sqBound (f xy.1) (hf _), sq_nonneg (target xy.1 - readout xy.2)]⟩

/-- With the exponential argument bounded by one, the first two moments
control its expectation under a finite law. -/
private theorem expMoment_le {A : Type} [Fintype A] (p : FinDist A) (f : A → ℝ) (s : ℝ)
    (hs : ∀ x, |s * f x| ≤ 1) :
    p.expect (fun x => Real.exp (s * f x)) ≤
      Real.exp (s * p.expect f + s ^ 2 * p.expect (fun x => f x ^ 2)) := by
  have hpoint (x : A) : Real.exp (s * f x) ≤ 1 + s * f x + s ^ 2 * (f x) ^ 2 := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hs x))
    rw [mul_pow] at h
    linarith
  calc
    _ ≤ ∑ x, p.prob x * (1 + s * f x + s ^ 2 * (f x) ^ 2) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (p.nonneg x))
    _ = 1 + (s * p.expect f + s ^ 2 * p.expect (fun x => f x ^ 2)) := by
      unfold FinDist.expect
      have hsum (x : A) : p.prob x * (1 + s * f x + s ^ 2 * (f x) ^ 2) =
          p.prob x + s * (p.prob x * f x) + s ^ 2 * (p.prob x * (f x) ^ 2) := by ring
      simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one]
      ring
    _ ≤ _ := by simpa only [add_comm _ (1 : ℝ)] using (Real.add_one_le_exp
      (s * p.expect f + s ^ 2 * p.expect (fun x => f x ^ 2)))

private theorem upperTail_of_exponentialMoment {A : Type} [Fintype A] [DecidableEq A]
    {m : ℕ} (p : FinDist A) (f : A → ℝ) (s a c : ℝ) (hs : 0 ≤ s)
    (hmgf : p.expect (fun x => Real.exp (s * f x)) ≤ Real.exp c) :
    p.probEvent (fun record : Fin m → A => a ≤ ∑ i, f (record i)) ≤
      Real.exp ((m : ℝ) * c - s * a) := by
  let law := independentSampleLaw (fun _ : Fin m => p)
  have hm := chernoff_upper law (fun record => ∑ i, f (record i)) a s hs
  have hMoment :
      law.expect (fun record => Real.exp (s * ∑ i, f (record i))) ≤ Real.exp (m * c) := by
    simp only [Finset.mul_sum, Real.exp_sum]
    calc
      _ = ∏ _ : Fin m, p.expect (fun x => Real.exp (s * f x)) :=
        independentSampleLaw_expect_prod (fun _ : Fin m => p) (fun _ x => Real.exp (s * f x))
      _ ≤ ∏ _ : Fin m, Real.exp c := Finset.prod_le_prod₀
        (fun _ _ => Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos _).le)
        (fun _ _ => hmgf)
      _ = _ := by rw [Real.exp_nat_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change p.probEvent (fun record : Fin m → A => a ≤ ∑ i, f (record i)) ≤ _ at hm
  calc
    _ ≤ _ := hm
    _ ≤ Real.exp (-(s * a)) * Real.exp (m * c) :=
      mul_le_mul_of_nonneg_left hMoment (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The finite training sample distinguishes risk at most 4ε from risk at
least 12ε, comparing empirical excess losses at threshold 6ε. -/
theorem finiteTrainingRisk_tails [DecidableEq X] [DecidableEq Y] {m : ℕ}
    (input : FinDist X) (outcome : X → FinDist Y) (readout : Y → ℝ) (f target : X → ℝ)
    (hread : ∀ y, |readout y| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (ht : ∀ x, |target x| ≤ 1)
    (hmean : ∀ x, (outcome x).expect readout = target x) (ε : ℝ) (hε : 0 < ε) :
    let p := trainingPairLaw input outcome
    let g := excessSquareLoss readout f target
    (predictionRisk input f target ≤ 4 * ε →
      p.probEvent (fun ω : Fin m → X × Y => 6 * m * ε ≤ ∑ i, g (ω i)) ≤
        Real.exp (-(m : ℝ) * ε / 128)) ∧
    (12 * ε ≤ predictionRisk input f target →
      p.probEvent (fun ω : Fin m → X × Y => (∑ i, g (ω i)) ≤ 6 * m * ε) ≤
        Real.exp (-(m : ℝ) * ε / 128)) := by
  dsimp only
  let p := trainingPairLaw input outcome
  let g := excessSquareLoss readout f target
  let μ := predictionRisk input f target
  have ⟨hfirst, hsecond⟩ := excessSquareLoss_moments input outcome readout f target hread hf ht hmean
  change p.expect g = μ at hfirst
  change p.expect (fun x => g x ^ 2) ≤ 16 * μ at hsecond
  have hbounded : ∀ x, |g x| ≤ (4 : ℝ) := excessSquareLoss_abs_le readout f target hread hf ht
  have htilt (s : ℝ) (hs : |s| ≤ 1 / 128) (x : X × Y) : |s * g x| ≤ 1 := by
    rw [abs_mul]
    have h := mul_le_mul hs (hbounded x) (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ) / 128)
    linarith
  have hpos : p.expect (fun x => Real.exp ((1 / 128 : ℝ) * g x)) ≤ Real.exp (9 / 1024 * μ) := by
    refine (expMoment_le p g (1 / 128) (htilt _ (by norm_num))).trans (Real.exp_le_exp.mpr ?_)
    rw [hfirst]
    linarith
  have hneg : p.expect (fun x => Real.exp ((1 / 128 : ℝ) * (-g x))) ≤ Real.exp (-7 / 1024 * μ) := by
    have h := expMoment_le p g (-1 / 128) (htilt _ (by norm_num))
    simp only [mul_neg, neg_div, neg_mul] at h ⊢
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [hfirst]
    nlinarith
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  constructor
  · intro h
    apply (upperTail_of_exponentialMoment p g (1 / 128) (6 * m * ε) _ (by norm_num) hpos).trans
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left h hm
    nlinarith [mul_nonneg hm hε.le]
  · intro h
    have hb := upperTail_of_exponentialMoment (m := m) p (fun x => -g x)
      (1 / 128) (-(6 * m * ε)) _ (by norm_num) hneg
    simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hb
    apply hb.trans
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left h hm
    nlinarith [mul_nonneg hm hε.le]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
