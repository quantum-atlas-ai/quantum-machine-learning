module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Qatlib.Concepts.SketchArith.SketchBuild.FiniteBoundedDifferences
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite-class generalization under a fixed expert router

The sample consists of independent draws from a finite law on observations (which may
include labels). The router is fixed, and the expert choice can depend arbitrarily on
the entire sample. A one-sided exponential moment uses the population mass of each
region; the population risk itself caps the contribution from that region.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting

variable {X : Type} [Fintype X]

/-- The routed loss on a labelled observation, given one loss-class index per expert. -/
@[expose] public def routedLoss {J : Type} {H : J → Type}
    (route : X → J) (loss : (j : J) → H j → X → ℝ)
    (parameter : ∀ j, H j) (x : X) : ℝ :=
  loss (route x) (parameter (route x)) x

/-- The population mass assigned to one route. -/
@[expose] public noncomputable def regionMass {J : Type} [DecidableEq J]
    (p : FinDist X) (route : X → J) (j : J) : ℝ :=
  p.expect (fun x => if route x = j then 1 else 0)

/-- The population-minus-empirical loss of a predictor on the actual sample. -/
@[expose] public noncomputable def riskGap {n : ℕ}
    (p : FinDist X) (f : X → ℝ) (sample : Fin n → X) : ℝ :=
  p.expect f - FinDist.avg f sample

/-- The one-sided saturated capacity of a nonempty finite class at a given regional mass. -/
@[expose] public noncomputable def saturatedCapacity (n : ℕ) (mass : ℝ)
    (cardinality : ℕ) : ℝ :=
  min mass (2 * Real.sqrt (mass * Real.log (cardinality : ℝ) / (n : ℝ)))

private noncomputable def finiteMax {K : Type} [Fintype K] [Nonempty K]
    (f : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

/-- Each member of the class is bounded by its finite maximum. -/
private theorem le_finiteMax {K : Type} [Fintype K] [Nonempty K] (f : K → ℝ)
    (k : K) : f k ≤ finiteMax f :=
  Finset.le_sup' _ (Finset.mem_univ k)

/-- A common memberwise bound also bounds the finite maximum. -/
private theorem finiteMax_le {K : Type} [Fintype K] [Nonempty K] (f : K → ℝ) (b : ℝ)
    (h : ∀ k, f k ≤ b) : finiteMax f ≤ b :=
  Finset.sup'_le _ _ fun k _ => h k

/-- A nonempty finite class contains a maximizing member. -/
private theorem finiteMax_attains {K : Type} [Fintype K] [Nonempty K] (f : K → ℝ) :
    ∃ k, finiteMax f = f k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (H := Finset.univ_nonempty) f
  exact ⟨k, hk⟩

private def records {n : ℕ} (p : FinDist X) : FinDist (Fin n → X) where
  prob := p.probOf
  nonneg s := Finset.prod_nonneg fun i _ => p.nonneg (s i)
  sum_one := p.sum_probOf n

/-- Finite expectation preserves pointwise inequalities. -/
private theorem expect_mono (p : FinDist X) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

/-- A normalized finite law preserves constants. -/
private theorem expect_const (p : FinDist X) (v : ℝ) :
    p.expect (fun _ => v) = v := by
  simp only [FinDist.expect, ← Finset.sum_mul, p.sum_one, one_mul]

/-- Finite expectation commutes with multiplication by a scalar. -/
private theorem expect_smul (p : FinDist X) (a : ℝ) (f : X → ℝ) :
    p.expect (fun x => a * f x) = a * p.expect f := by
  unfold FinDist.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Finite expectation commutes with subtraction. -/
private theorem expect_sub (p : FinDist X) (f g : X → ℝ) :
    p.expect (fun x => f x - g x) = p.expect f - p.expect g := by
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib]

/-- Finite expectation commutes with a finite sum. -/
private theorem expect_sum {J : Type} [Fintype J] (p : FinDist X) (f : J → X → ℝ) :
    p.expect (fun x => ∑ j, f j x) = ∑ j, p.expect (f j) := by
  simp only [FinDist.expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- A quadratic majorizes the negative exponential on nonnegative inputs. -/
private theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 := by
  have h₁ : 0 < 1 + t := by linarith
  have h₂ : 0 ≤ t ^ 3 := pow_nonneg ht _
  have h₃ : Real.exp (-t) * (1 + t) ≤ 1 := by
    calc
      _ ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp t) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply (le_of_mul_le_mul_right ?_ h₁)
  nlinarith

/-- The chord between zero and one majorizes the exponential of a bounded loss. -/
private theorem exp_neg_mul_le_chord {t a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Real.exp (-t * a) ≤ 1 - a * (1 - Real.exp (-t)) := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (sub_nonneg.mpr ha₁) ha (show 1 - a + a = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  rw [mul_comm (-t) a]
  calc
    _ ≤ 1 - a + a * Real.exp (-t) := hc
    _ = _ := by ring

/-- A bounded loss has a one-sided centered exponential moment controlled by its mean. -/
private theorem lower_mgf (p : FinDist X) (f : X → ℝ) (mass t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmean : p.expect f ≤ mass) (ht : 0 ≤ t) :
    p.expect (fun x => Real.exp (t * (p.expect f - f x))) ≤ Real.exp (mass * t ^ 2) := by
  let μ := p.expect f
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (hf x).1
  have he := expect_mono p (fun x => exp_neg_mul_le_chord (t := t) (hf x).1 (hf x).2)
  rw [expect_sub, expect_const, show (fun x => f x * (1 - Real.exp (-t))) =
    (fun x => (1 - Real.exp (-t)) * f x) from funext fun _ => mul_comm _ _, expect_smul] at he
  change _ ≤ 1 - (1 - Real.exp (-t)) * μ at he
  have heq : (fun x => Real.exp (t * (μ - f x))) =
      (fun x => Real.exp (t * μ) * Real.exp (-t * f x)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  change p.expect (fun x => Real.exp (t * (μ - f x))) ≤ _
  rw [heq, expect_smul]
  calc
    _ ≤ Real.exp (t * μ) * (1 - (1 - Real.exp (-t)) * μ) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ ≤ Real.exp (t * μ) * Real.exp (-(1 - Real.exp (-t)) * μ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [neg_mul, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(1 - Real.exp (-t)) * μ)
    _ = Real.exp (μ * (t + Real.exp (-t) - 1)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (mass * t ^ 2) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ μ * t ^ 2 := mul_le_mul_of_nonneg_left (by linarith [exp_neg_le_quadratic ht]) hμ
        _ ≤ _ := mul_le_mul_of_nonneg_right hmean (sq_nonneg _)

/-- The one-observation moment factors on the actual independent sample law. -/
private theorem record_mgf {n : ℕ} (hn : 0 < n) (p : FinDist X) (f : X → ℝ)
    (mass t : ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmean : p.expect f ≤ mass)
    (ht : 0 ≤ t) :
    (records p).expect (fun s : Fin n → X => Real.exp (t * riskGap p f s)) ≤
      Real.exp (mass / (n : ℝ) * t ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have heq (s : Fin n → X) :
      t * riskGap p f s = ∑ i, (t / (n : ℝ)) * (p.expect f - f (s i)) := by
    simp only [riskGap, FinDist.avg, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [heq, Real.exp_sum]
  change (∑ s, p.probOf s * ∏ i, Real.exp ((t / (n : ℝ)) * (p.expect f - f (s i)))) ≤ _
  rw [FinDist.expect_prod p (fun _ x => Real.exp ((t / (n : ℝ)) * (p.expect f - f x)))]
  calc
    _ ≤ ∏ _ : Fin n, Real.exp (mass * (t / (n : ℝ)) ^ 2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (Real.exp_pos _).le
      · intro i _
        exact lower_mgf p f mass (t / (n : ℝ)) hf hmean (by positivity)
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      field_simp

/-- Jensen's inequality for exponential under a finite probability law. -/
private theorem exp_expect_le (p : FinDist X) (f : X → ℝ) :
    Real.exp (p.expect f) ≤ p.expect (fun x => Real.exp (f x)) := by
  simpa only [FinDist.expect, smul_eq_mul] using
    convexOn_exp.map_sum_le (t := Finset.univ) (w := p.prob) (p := f)
      (fun x _ => p.nonneg x) p.sum_one (fun x _ => Set.mem_univ (f x))

/-- A log-cardinality correction bounds the expected finite maximum. -/
private theorem expected_max_log {K : Type} [Fintype K] [Nonempty K] {n : ℕ}
    (hn : 0 < n) (p : FinDist X) (f : K → X → ℝ) (mass : ℝ)
    (hf : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1) (hmean : ∀ k, p.expect (f k) ≤ mass)
    {t : ℝ} (ht : 0 < t) :
    t * (records p).expect (fun s : Fin n → X => finiteMax (fun k => riskGap p (f k) s)) ≤
      Real.log (Fintype.card K : ℝ) + mass / (n : ℝ) * t ^ 2 := by
  let q : FinDist (Fin n → X) := records p
  let g (s : Fin n → X) := finiteMax (fun k => riskGap p (f k) s)
  have hJ := exp_expect_le q (fun s => t * g s)
  rw [expect_smul] at hJ
  have hM (s : Fin n → X) :
      Real.exp (t * g s) ≤ ∑ k, Real.exp (t * riskGap p (f k) s) := by
    obtain ⟨k, hk⟩ := finiteMax_attains (fun k => riskGap p (f k) s)
    change Real.exp (t * finiteMax (fun k => riskGap p (f k) s)) ≤ _
    rw [hk]
    exact Finset.single_le_sum (f := fun k => Real.exp (t * riskGap p (f k) s))
      (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ k)
  apply Real.exp_le_exp.mp
  calc
    _ ≤ q.expect (fun s => Real.exp (t * g s)) := hJ
    _ ≤ q.expect (fun s => ∑ k, Real.exp (t * riskGap p (f k) s)) := expect_mono q hM
    _ = ∑ k, q.expect (fun s => Real.exp (t * riskGap p (f k) s)) := expect_sum q _
    _ ≤ ∑ _ : K, Real.exp (mass / (n : ℝ) * t ^ 2) :=
      Finset.sum_le_sum fun k _ => record_mgf hn p (f k) mass t (hf k) (hmean k) ht.le
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (by exact_mod_cast Fintype.card_pos (α := K))]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Every empirical loss is nonnegative, so the population mass caps the gap. -/
private theorem riskGap_max_cap {K : Type} [Fintype K] [Nonempty K] {n : ℕ}
    (p : FinDist X) (f : K → X → ℝ) (mass : ℝ)
    (hf : ∀ k x, 0 ≤ f k x) (hmean : ∀ k, p.expect (f k) ≤ mass)
    (s : Fin n → X) :
    finiteMax (fun k => riskGap p (f k) s) ≤ mass := by
  apply finiteMax_le
  intro k
  refine (sub_le_self _ ?_).trans (hmean k)
  exact div_nonneg (Finset.sum_nonneg fun i _ => hf k (s i)) (by positivity)

/-- The expected maximum takes the better of the mass and square-root bounds. -/
private theorem expected_max_saturated {K : Type} [Fintype K] [Nonempty K] {n : ℕ}
    (hn : 0 < n) (p : FinDist X) (f : K → X → ℝ) (mass : ℝ) (hmass : 0 ≤ mass)
    (hf : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1) (hmean : ∀ k, p.expect (f k) ≤ mass) :
    (records p).expect (fun s : Fin n → X => finiteMax (fun k => riskGap p (f k) s)) ≤
      saturatedCapacity n mass (Fintype.card K) := by
  classical
  let q : FinDist (Fin n → X) := records p
  let g (s : Fin n → X) := finiteMax (fun k => riskGap p (f k) s)
  have hcap : q.expect g ≤ mass := by
    calc
      _ ≤ q.expect (fun _ => mass) :=
        expect_mono q (riskGap_max_cap p f mass (fun k x => (hf k x).1) hmean)
      _ = _ := expect_const q mass
  apply le_min hcap
  by_cases hm : mass = 0
  · simpa [hm] using hcap
  by_cases hk : Fintype.card K = 1
  · obtain ⟨k, hk'⟩ := Fintype.card_eq_one_iff.mp hk
    have hg : g = fun s => riskGap p (f k) s := by
      funext s
      apply le_antisymm
      · exact finiteMax_le _ _ fun j => by rw [hk' j]
      · exact le_finiteMax (fun j => riskGap p (f j) s) k
    have hzero : q.expect g = 0 := by
      rw [hg]
      change q.expect (fun s => p.expect (f k) - FinDist.avg (f k) s) = 0
      rw [expect_sub, expect_const]
      change p.expect (f k) - (∑ s, p.probOf s * FinDist.avg (f k) s) = 0
      rw [FinDist.expect_avg p (f k) hn, sub_self]
    rw [hzero]
    positivity
  · let b := Real.log (Fintype.card K : ℝ)
    let c := mass / (n : ℝ)
    let r := Real.sqrt (c * b)
    have hb : 0 < b := by
      apply Real.log_pos
      exact_mod_cast (show 1 < Fintype.card K from
        lt_of_le_of_ne (Nat.succ_le_of_lt (Fintype.card_pos (α := K))) (Ne.symm hk))
    have hc : 0 < c := div_pos (lt_of_le_of_ne hmass (Ne.symm hm)) (by positivity)
    have hr : 0 < r := Real.sqrt_pos_of_pos (mul_pos hc hb)
    have hr₂ : r ^ 2 = c * b := Real.sq_sqrt (mul_nonneg hc.le hb.le)
    have ht : 0 < b / r := div_pos hb hr
    have htr : (b / r) * r = b := by field_simp
    have htc : c * (b / r) ^ 2 = b := by
      field_simp
      nlinarith [congrArg (fun x : ℝ => b * x) hr₂]
    have h := expected_max_log hn p f mass hf hmean ht
    change (b / r) * q.expect g ≤ b + c * (b / r) ^ 2 at h
    rw [htc] at h
    have hbound : q.expect g ≤ 2 * r := by
      apply le_of_mul_le_mul_left _ ht
      calc
        _ ≤ b + b := h
        _ = (b / r) * (2 * r) := by nlinarith
    simpa only [r, c, b, div_mul_eq_mul_div] using hbound

section Routed

variable {J : Type} [Fintype J] [DecidableEq J]
variable {H : J → Type} [∀ j, Fintype (H j)] [∀ j, Nonempty (H j)]

private noncomputable def regionalLoss (route : X → J) (loss : (j : J) → H j → X → ℝ)
    (j : J) (k : H j) (x : X) : ℝ :=
  if route x = j then loss j k x else 0

omit [∀ j, Fintype (H j)] [∀ j, Nonempty (H j)] in
/-- The routed risk gap splits as a sum of its disjoint regional gaps. -/
private theorem riskGap_routed_sum {n : ℕ} (p : FinDist X) (route : X → J)
    (loss : (j : J) → H j → X → ℝ) (parameter : ∀ j, H j) (sample : Fin n → X) :
    riskGap p (routedLoss route loss parameter) sample =
      ∑ j, riskGap p (regionalLoss route loss j (parameter j)) sample := by
  have hsum : routedLoss route loss parameter =
      fun x => ∑ j, regionalLoss route loss j (parameter j) x := by
    funext x
    simp [regionalLoss, routedLoss, eq_comm]
  rw [hsum]
  simp only [riskGap, FinDist.avg, expect_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]

private noncomputable def uniformGap {n : ℕ} (p : FinDist X) (route : X → J)
    (loss : (j : J) → H j → X → ℝ) (sample : Fin n → X) : ℝ := by
  classical
  exact finiteMax (fun parameter : (∀ j, H j) => riskGap p (routedLoss route loss parameter) sample)

/-- The sum of the regional saturated capacities bounds the expected uniform gap. -/
private theorem uniformGap_expected {n : ℕ} (hn : 0 < n) (p : FinDist X)
    (route : X → J) (loss : (j : J) → H j → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1) :
    (records p).expect (fun s : Fin n → X => uniformGap p route loss s) ≤
      ∑ j, saturatedCapacity n (regionMass p route j) (Fintype.card (H j)) := by
  classical
  let f j := regionalLoss route loss j
  let g j (s : Fin n → X) := finiteMax (fun k => riskGap p (f j k) s)
  have hpoint (s : Fin n → X) : uniformGap p route loss s ≤ ∑ j, g j s := by
    apply finiteMax_le
    intro h
    rw [riskGap_routed_sum p route loss h s]
    exact Finset.sum_le_sum fun j _ => le_finiteMax (fun k => riskGap p (f j k) s) (h j)
  calc
    _ ≤ (records p).expect (fun s => ∑ j, g j s) := expect_mono (records p) hpoint
    _ = ∑ j, (records p).expect (g j) := expect_sum (records p) g
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply expected_max_saturated hn p (f j)
      · exact Finset.sum_nonneg fun x _ =>
          mul_nonneg (p.nonneg x) (by by_cases hx : route x = j <;> simp [hx])
      · intro k x
        by_cases hx : route x = j <;> simp [f, regionalLoss, hx, hloss]
      · intro k
        apply expect_mono
        intro x
        by_cases hx : route x = j <;> simp [f, regionalLoss, hx, hloss]

/-- Replacing one record changes a bounded-loss risk gap by at most the inverse sample size. -/
private theorem riskGap_bounded {n : ℕ} (p : FinDist X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (i : Fin n) (s s' : Fin n → X)
    (hs : ∀ j, j ≠ i → s j = s' j) :
    |riskGap p f s - riskGap p f s'| ≤ 1 / (n : ℝ) := by
  unfold riskGap
  rw [show p.expect f - FinDist.avg f s - (p.expect f - FinDist.avg f s') =
    -(FinDist.avg f s - FinDist.avg f s') by ring, abs_neg,
    Qatlib.Concepts.SketchArith.SketchBuild.finite_avg_coordinate_difference n f s s' i hs,
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;>
    linarith [(hf (s i)).1, (hf (s i)).2, (hf (s' i)).1, (hf (s' i)).2])) (by positivity)

/-- Maximizing over expert tuples preserves the same replacement bound. -/
private theorem uniformGap_bounded {n : ℕ} (p : FinDist X) (route : X → J)
    (loss : (j : J) → H j → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (i : Fin n) (s s' : Fin n → X) (hs : ∀ j, j ≠ i → s j = s' j) :
    |uniformGap p route loss s - uniformGap p route loss s'| ≤ 1 / (n : ℝ) := by
  classical
  have hcomp (u v : Fin n → X) (hv : ∀ j, j ≠ i → u j = v j) :
      uniformGap p route loss u ≤ uniformGap p route loss v + 1 / (n : ℝ) := by
    apply finiteMax_le
    intro h
    have hf x := hloss (route x) (h (route x)) x
    have hb := (abs_le.mp (riskGap_bounded p (routedLoss route loss h) hf i u v hv)).2
    have hm : riskGap p (routedLoss route loss h) v ≤ uniformGap p route loss v :=
      le_finiteMax (fun h => riskGap p (routedLoss route loss h) v) h
    linarith
  exact abs_le.mpr ⟨by linarith [hcomp s' s (fun j hj => (hs j hj).symm)],
    by linarith [hcomp s s' hs]⟩

open scoped Classical in
/-- A fixed router on a finite observation law admits a uniform one-sided generalization
bound. The event is that some expert tuple exceeds the sum of saturated regional capacities
and a confidence radius. The observation, routing region, and empirical loss are all
computed from the same independent sample. -/
public theorem fixed_router_saturated_upper {n : ℕ} (hn : 0 < n) (p : FinDist X)
    (route : X → J) (loss : (j : J) → H j → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ parameter : (∀ j, H j),
      (∑ j, saturatedCapacity n (regionMass p route j) (Fintype.card (H j))) + u <
        riskGap p (routedLoss route loss parameter) s) ≤
      Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  classical
  let g (s : Fin n → X) := uniformGap p route loss s
  let μ := (records p).expect g
  let c : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by positivity
  have hden : (∑ i, (c i) ^ 2) = 1 / (n : ℝ) := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpos : 0 < ∑ i, (c i) ^ 2 := by rw [hden]; positivity
  have htop := (Qatlib.Concepts.SketchArith.SketchBuild.finite_product_bounded_differences_tail
    X n (fun _ => p) g c u (fun _ => by positivity) hpos hu
    (uniformGap_bounded p route loss hloss)).1
  have hm := uniformGap_expected hn p route loss hloss
  change p.probEvent (fun s : Fin n → X => μ + u ≤ g s) ≤ _ at htop
  rw [hden] at htop
  rw [show (-2 * u ^ 2 / (1 / (n : ℝ))) = -2 * (n : ℝ) * u ^ 2 by field_simp] at htop
  refine le_trans ?_ htop
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hs).2
    have hle : riskGap p (routedLoss route loss h) s ≤ g s :=
      le_finiteMax (fun h => riskGap p (routedLoss route loss h) s) h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change μ ≤ _ at hm
      linarith⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

open scoped Classical in
/-- Tied expert choices inherit the same uniform bound when each global parameter has a
loss-preserving tuple of local signatures. The signatures may retain overlapping
subsets of the global parameter. -/
public theorem fixed_router_saturated_upper_of_factor {Θ : Type} {n : ℕ}
    (hn : 0 < n) (p : FinDist X)
    (route : X → J) (loss : (j : J) → H j → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (globalLoss : Θ → X → ℝ) (signature : Θ → (∀ j, H j))
    (hfactor : ∀ θ x, globalLoss θ x = routedLoss route loss (signature θ) x)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ θ : Θ,
      (∑ j, saturatedCapacity n (regionMass p route j) (Fintype.card (H j))) + u <
        riskGap p (globalLoss θ) s) ≤ Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  classical
  refine le_trans ?_ (fixed_router_saturated_upper hn p route loss hloss u hu)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, signature θ, ?_⟩
    rwa [← funext (hfactor θ)]
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

end Routed

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting
