module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.AffineGap
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.FairSignTail
public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCountMoments
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Population identities for the attainable affine loss

The finite input distribution is arbitrary. Labels are independent fair
signs at every input. Sampling the joint product law, or sampling inputs
first and uniformly averaging the independent label word next, gives the
same expectation.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Reindexing the actual joint i.i.d. law gives the exact fair-label conditional mean. -/
public theorem fair_record_split {X : Type} [Fintype X] (p : FinDist X) {n : ℕ}
    (g : (Fin n → X × Bool) → ℝ) :
    recordMean (fairLabelLaw p) g = recordMean p (fun x =>
      𝔼 y : Fin n → Bool, g (fun i => (x i,y i))) := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Bool)
  have prob (x : Fin n → X) (y : Fin n → Bool) :
      (fairLabelLaw p).probOf (fun i => (x i,y i)) = p.probOf x / (2:ℝ)^n := by
    simp [FinDist.probOf,fairLabelLaw,Finset.prod_div_distrib]
  unfold recordMean
  rw [← e.symm.sum_comp (fun s => (fairLabelLaw p).probOf s * g s), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y : Fin n → Bool, (fairLabelLaw p).probOf (fun i => (x i,y i)) * g (fun i => (x i,y i))) = _
  simp_rw [prob]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, ← Finset.mul_sum]
  ring

/-- The empirical supremum of the fair-label affine loss gain over a fixed finite class. -/
@[expose] public noncomputable def affineWorst {X S : Type} (f : S → X → ℝ) {n : ℕ}
    (s : Fin n → X × Bool) : ℝ :=
  sSup (Set.range fun θ => 1/2 - (∑ i, affineLoss (f θ (s i).1) (s i).2) / (n:ℝ))

/-- Every joint class member has actual population risk one half under the chosen label law. -/
public theorem affine_population {X : Type} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    (fairLabelLaw p).expect (fun z => affineLoss (f z.1) z.2) = 1/2 := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  have h (x : X) :
      (∑ b : Bool, (fairLabelLaw p).prob (x,b)*affineLoss (f x) b) = p.prob x /2 := by
    rw [Fintype.sum_bool]
    change p.prob x/2 * affineLoss (f x) true + p.prob x/2 * affineLoss (f x) false = _
    have h := fair_risk (f x)
    nlinarith only [congrArg (p.prob x * ·) h]
  simp_rw [h]
  rw [← Finset.sum_div, p.sum_one]

/-- At arbitrary positive sample size, the unconditional mean gain equals one sixth of
the actual expected score complexity, even for informative inputs with very small mass. -/
public theorem affine_mean_width {X S : Type} [Fintype X] [Fintype S] [Nonempty S]
    (p : FinDist X) (f : S → X → ℝ) {n : ℕ} (hn : 0 < n) :
    recordMean (fairLabelLaw p) (affineWorst (n:=n) f) =
      recordMean p (fun x : Fin n → X => empiricalSignedComplexity (Set.range f) x)/6 := by
  rw [fair_record_split]
  have hf : fused (fun _ : X => 1) f f = f := by funext s x; simp [fused]
  have h (x : Fin n → X) :
      (𝔼 y : Fin n → Bool, affineWorst f (fun i => (x i,y i))) =
      empiricalSignedComplexity (Set.range f) x /6 := by
    simpa only [hf, affineWorst] using fused_mean_gap (fun _ : X => 1) f f hn x
  simp_rw [h]
  unfold recordMean
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A single member already realizes the ordinary label fluctuation on every input record. -/
public theorem conditional_affine_lower {X S : Type} [Fintype S] [Nonempty S]
    (f : S → X → ℝ) (hf : ∀ θ x, |f θ x| ≤ 1) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    (1:ℝ)/24 ≤ 𝔼 y : Fin n → Bool, if Real.sqrt ((n:ℝ)/2)/(6*n) ≤
      affineWorst f (fun i => (x i,y i)) then (1:ℝ) else 0 := by
  classical
  let t : S := Classical.choice inferInstance
  let w (i : Fin n) := 2+f t (x i)
  have hge (i : Fin n) : 1 ≤ w i := by dsimp [w]; linarith [(abs_le.mp (hf t (x i))).1]
  have hs : (n:ℝ) ≤ ∑ i, (w i)^2 := by
    calc
      _ = ∑ _ : Fin n, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        nlinarith [hge i, sq_nonneg (w i-1)]
  have hp := weighted_sign_positive_tail w (lt_of_lt_of_le (by positivity : (0:ℝ) < n) hs)
  refine hp.trans (Finset.expect_le_expect fun y _ => ?_)
  split
  · rename_i hy
    have hsum : Real.sqrt ((n:ℝ)/2) ≤ ∑ i, fairSign (y i)*w i :=
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hs (by norm_num))).trans hy
    have hw : (∑ i, fairSign (y i)*w i) = 2*(∑ i, fairSign (y i)) +
        ∑ i, fairSign (y i)*f t (x i) := by
      simp only [w,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
      ring
    have hgain : 1/2 - (∑ i, affineLoss (f t (x i)) (y i))/(n:ℝ) ≤
        affineWorst f (fun i => (x i,y i)) := by
      unfold affineWorst
      apply le_csSup (Set.finite_range _).bddAbove
      exact ⟨t,rfl⟩
    rw [loss_gain hn x y (f t), ← hw] at hgain
    rw [ite_eq_left ((div_le_div_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ 6*n)).trans hgain)]
  · split <;> norm_num

/-- Weighted record expectation respects pointwise order. -/
public theorem record_mono {X : Type} [Fintype X] (p : FinDist X) {n : ℕ}
    {g h : (Fin n → X) → ℝ} (hh : ∀ s, g s ≤ h s) :
    recordMean p g ≤ recordMean p h :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i)
    (Finset.prod_nonneg fun j _ => p.nonneg (i j))

/-- An event on the record has probability equal to the mean of its indicator. -/
public theorem record_event {X : Type} [Fintype X] (p : FinDist X) {n : ℕ}
    (P : (Fin n → X) → Prop) [DecidablePred P] :
    p.probEvent P = recordMean p (fun s => if P s then (1:ℝ) else 0) := by
  simp [FinDist.probEvent, recordMean, mul_ite, Finset.sum_filter]

/-- The lower tail of one fixed member survives averaging over arbitrary finite input laws. -/
public theorem baseline_affine_lower {X S : Type} [Fintype X] [Fintype S] [Nonempty S]
    (p : FinDist X) (f : S → X → ℝ) (hf : ∀ θ x, |f θ x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    (1:ℝ)/24 ≤ (fairLabelLaw p).probEvent (fun s : Fin n → X × Bool =>
      Real.sqrt ((n:ℝ)/2)/(6*n) ≤ affineWorst f s) := by
  rw [record_event,fair_record_split]
  have h := record_mono p (fun x : Fin n → X => conditional_affine_lower f hf hn x)
  simpa only [recordMean, ← Finset.sum_mul, p.sum_probOf, one_mul] using h

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
