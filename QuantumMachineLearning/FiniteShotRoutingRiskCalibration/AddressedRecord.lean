module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.SequentialAudit
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common calibration tree for all flipped addresses

Internal nodes choose an address after the preceding outcomes; leaves decide
whether to report a small risk. The chain rule uses actual stopped records.
World-independent randomized choices can be represented by additional common
coin addresses. Deterministic common branches can be pruned.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- A bounded sequential audit with an observable address at every queried node. -/
public inductive AuditTree (I : Type) where
  | report (small : Bool)
  | query (address : I) (zero one : AuditTree I)

namespace AuditTree

variable {I : Type}

/-- All stopped leaves, including the chosen addresses and eventual report. -/
@[expose] public def records : AuditTree I → List (List (I × Bool) × Bool)
  | .report b => [([], b)]
  | .query i l r => l.records.map (fun w => ((i, false) :: w.1, w.2)) ++
      r.records.map (fun w => ((i, true) :: w.1, w.2))

/-- Likelihood of the realized stopped record under the address-specific Bernoulli means. -/
@[expose] public def mass (p : I → ℝ) (word : List (I × Bool)) : ℝ :=
  (word.map fun ib => bitMass (p ib.1) ib.2).prod

/-- Actual positive likelihood of each stopped leaf when all queried laws have full support. -/
public theorem mass_pos (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (w : List (I × Bool)) :
    0 < mass p w := by
  induction w with
  | nil => simp [mass]
  | cons ib w ih =>
    change 0 < bitMass (p ib.1) ib.2 * mass p w
    apply mul_pos _ ih
    rcases ib with ⟨i,b⟩
    cases b <;> simp [bitMass, (hp i).1, (hp i).2]

/-- The stopped-record likelihoods exhaust the sample space. -/
public theorem mass_sum (p : I → ℝ) (t : AuditTree I) :
    (t.records.map fun w => mass p w.1).sum = 1 := by
  induction t with
  | report => simp [records, mass]
  | query i l r hl hr =>
    simp only [records, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    change (l.records.map fun w => bitMass (p i) false * mass p w.1).sum +
      (r.records.map fun w => bitMass (p i) true * mass p w.1).sum = 1
    rw [List.sum_map_mul_left, List.sum_map_mul_left, hl, hr]
    simp [bitMass]

/-- Expected sum of a price per visit, paying at the node before observing its bit. -/
@[expose] public def charge (p c : I → ℝ) : AuditTree I → ℝ
  | .report _ => 0
  | .query i l r => c i + bitMass (p i) false * charge p c l +
      bitMass (p i) true * charge p c r

/-- KL of the stopped leaf likelihoods on the actual tree. -/
@[expose] public noncomputable def divergence (p q : I → ℝ) (t : AuditTree I) : ℝ :=
  (t.records.map fun w => mass p w.1 * (Real.log (mass p w.1) - Real.log (mass q w.1))).sum

/-- A branch's contribution separates into its own log ratio and its continuation. -/
private theorem prefixKL (p q : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) (i : I) (b : Bool) (t : AuditTree I) :
    (t.records.map fun w => mass p ((i,b)::w.1) *
      (Real.log (mass p ((i,b)::w.1)) - Real.log (mass q ((i,b)::w.1)))).sum =
      bitMass (p i) b * ((Real.log (bitMass (p i) b) - Real.log (bitMass (q i) b)) + divergence p q t) := by
  let step := Real.log (bitMass (p i) b) - Real.log (bitMass (q i) b)
  have bp : 0 < bitMass (p i) b := by cases b <;> simp [bitMass, (hp i).1, (hp i).2]
  have bq : 0 < bitMass (q i) b := by cases b <;> simp [bitMass, (hq i).1, (hq i).2]
  calc
    _ = (t.records.map fun w => bitMass (p i) b * (mass p w.1 * step +
        mass p w.1 * (Real.log (mass p w.1) - Real.log (mass q w.1)))).sum := by
      congr 1
      apply List.map_congr_left
      intro w _
      change bitMass (p i) b * mass p w.1 * (Real.log (bitMass (p i) b * mass p w.1) -
        Real.log (bitMass (q i) b * mass q w.1)) = _
      rw [Real.log_mul bp.ne' (mass_pos p hp _).ne', Real.log_mul bq.ne' (mass_pos q hq _).ne']
      dsimp [step]
      ring
    _ = _ := by
      rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_right, mass_sum, one_mul]
      rfl

/-- Stopped-record KL equals the null-world charge of the individual bit divergences. -/
public theorem divergence_eq_charge (p q : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) (t : AuditTree I) :
    divergence p q t = charge p (fun i => bitKL (p i) (q i)) t := by
  induction t with
  | report => simp [divergence, records, mass, charge]
  | query i l r hl hr =>
    unfold divergence
    simp only [records, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    rw [prefixKL p q hp hq i false l, prefixKL p q hp hq i true r, hl, hr]
    simp only [charge, bitKL]
    ring

/-- The finite terminal law, including adaptive address choices, used for testing. -/
@[expose] public def leafLaw (t : AuditTree I) (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) :
    FinDist (Fin t.records.length) where
  prob i := mass p (t.records.get i).1
  nonneg i := (mass_pos p hp _).le
  sum_one := by
    have h := congrArg (fun l : List (List (I × Bool) × Bool) => (l.map fun w => mass p w.1).sum)
      (List.ofFn_get (l := t.records))
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, mass_sum] using h

/-- An explicit binary report of the audit on this leaf. -/
@[expose] public def lowReport (t : AuditTree I) (z : Fin t.records.length) : Bool :=
  (t.records.get z).2

/-- Relative entropy of the observable stopped tree equals its expected sum of bit charges. -/
public theorem leafLaw_kl_charge (p q : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) (t : AuditTree I) :
    FiniteInformationDivergence.kl (t.leafLaw p hp) (t.leafLaw q hq) =
      charge p (fun i => bitKL (p i) (q i)) t := by
  rw [← divergence_eq_charge p q hp hq]
  have h := congrArg (fun l : List (List (I × Bool) × Bool) => (l.map fun w => mass p w.1 *
    (Real.log (mass p w.1) - Real.log (mass q w.1))).sum) (List.ofFn_get (l := t.records))
  simpa only [FiniteInformationDivergence.kl, leafLaw, divergence, Function.comp_apply,
    List.map_ofFn, List.sum_ofFn] using h

/-- On the same tree, binary testing information is bounded by actual null-world charges. -/
public theorem actual_error_lower (p q : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hq : ∀ i, 0 < q i ∧ q i < 1) (t : AuditTree I) :
    Real.exp (-(charge p (fun i => bitKL (p i) (q i)) t)) / 2 ≤
      FiniteInformationDivergence.errorSum (t.leafLaw p hp) (t.leafLaw q hq) (fun z => !(t.lowReport z)) := by
  have ht := finite_testing_exp_lower (t.leafLaw p hp) (t.leafLaw q hq)
    (fun z => mass_pos p hp _) (fun z => mass_pos q hq _) (fun z => !(t.lowReport z))
  simpa only [leafLaw_kl_charge] using ht

/-- The alternative world flips one designated address and preserves every other law. -/
@[expose] public noncomputable def flipAt (p : I → ℝ) (i : I) (g : ℝ) (j : I) : ℝ :=
  if j = i then 1/2 - g else p j

/-- Flipping a positive gap at most a quarter produces full-support Bernoulli laws. -/
public theorem flipAt_valid (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (i : I) (g : ℝ) (hg : 0 < g) (hgmax : g ≤ 1/4) :
    ∀ j, 0 < flipAt p i g j ∧ flipAt p i g j < 1 := by
  intro j
  unfold flipAt
  split
  · constructor <;> linarith
  · exact hp j

/-- Monotonicity compares two per-visit charges on a single null tree. -/
private theorem charge_mono (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (c d : I → ℝ) (h : ∀ i, c i ≤ d i) (t : AuditTree I) : charge p c t ≤ charge p d t := by
  induction t with
  | report => exact le_rfl
  | query i l r hl hr =>
    simp only [charge, bitMass, ite_false, ite_true, Bool.false_eq_true]
    exact add_le_add (add_le_add (h i) (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (hp i).2.le)))
      (mul_le_mul_of_nonneg_left hr (hp i).1.le)

/-- Scaling every visit price scales its actual expected total. -/
private theorem charge_scale (p c : I → ℝ) (v : ℝ) (t : AuditTree I) :
    charge p (fun j => v*c j) t = v*charge p c t := by
  induction t with
  | report => simp [charge]
  | query i l r hl hr => simp only [charge, hl, hr]; ring

/-- One Bernoulli likelihood ratio for unequal nonzero good and reference margins.
The reference may use the finest positive margin at all hidden scales. -/
public theorem asymmetric_bitKL (g h : ℝ) (hg : 0 < g) (hmax : g ≤ 1/4)
    (hh : 0 ≤ h) (hhg : h ≤ g) : bitKL (1/2-g) (1/2+h) ≤ 24*g^2 := by
  let p : ℝ := 1/2-g
  let q : ℝ := 1/2+h
  have hp : 0 < p := by dsimp [p]; linarith
  have hpc : 0 < 1-p := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hqc : 0 < 1-q := by dsimp [q]; linarith
  have logrow (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a*(Real.log a-Real.log b) ≤ a*(a/b-1) := by
    rw [← Real.log_div ha.ne' hb.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) ha.le
  change bitKL p q ≤ _
  calc
    _ ≤ (1-p)*((1-p)/(1-q)-1)+p*(p/q-1) := add_le_add (logrow _ _ hpc hqc) (logrow _ _ hp hq)
    _ = (p-q)^2/(q*(1-q)) := by field_simp [hq.ne',hqc.ne']; ring
    _ ≤ 24*g^2 := by
      rw [div_le_iff₀ (mul_pos hq hqc)]
      have hden : 3/16 ≤ q*(1-q) := by
        dsimp [q]; nlinarith [mul_nonneg (show 0 ≤ 1/4-h by linarith) (show 0 ≤ 1/4+h by linarith)]
      have hnum : (p-q)^2 ≤ 4*g^2 := by dsimp [p,q]; nlinarith [mul_nonneg (sub_nonneg.mpr hhg) (show 0 ≤ 3*g+h by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg g)]

/-- On an actual address-query tree, alternatives agreeing away from i pay relative
entropy only for visits to i. This instance uses the asymmetric forced-margin worlds. -/
public theorem forced_margin_kl {I : Type} (t : AuditTree I) (i : I) (p q : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (hq : ∀ x, 0 < q x ∧ q x < 1)
    (g h : ℝ) (hg : 0 < g) (hgmax : g ≤ 1/4) (hh : 0 ≤ h) (hle : h ≤ g)
    (halign : p i = 1/2-g) (href : q i = 1/2+h) (hsame : ∀ x, x ≠ i → p x = q x) :
    FiniteInformationDivergence.kl (t.leafLaw p hp) (t.leafLaw q hq) ≤
      24*g^2*AuditTree.charge p (fun x => if x=i then 1 else 0) t := by
  rw [leafLaw_kl_charge, ← charge_scale]
  apply charge_mono _ hp
  intro x
  by_cases e : x=i
  · subst x; simpa only [ite_true, mul_one, halign, href] using asymmetric_bitKL g h hg hgmax hh hle
  · simp [e, hsame x e, bitKL]

/-- Prices of several addresses add inside one policy's expected charge. -/
public theorem charge_sum {J : Type} (p : I → ℝ) (c : J → I → ℝ) (H : Finset J) (t : AuditTree I) :
    (∑ i ∈ H, charge p (c i) t) = charge p (fun j => ∑ i ∈ H, c i j) t := by
  induction t with
  | report => simp [charge]
  | query i l r hl hr => simp only [charge, Finset.sum_add_distrib, ← Finset.mul_sum, hl, hr]

/-- Every alternative uses the same source tree and full null law. A low-report test
with both errors at most delta must spend the sum of the individual testing prices.
Non-charged common randomization nodes may have arbitrary fixed interior biases. -/
public theorem sameNull_charge_lower (p g : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (H : Finset I) (hg : ∀ i, 0 < g i) (hgmax : ∀ i, g i ≤ 1/4)
    (halign : ∀ i ∈ H, p i = 1/2 + g i) (δ : ℝ) (t : AuditTree I)
    (htest : ∀ i ∈ H, FiniteInformationDivergence.errorSum (t.leafLaw p hp)
      (t.leafLaw (flipAt p i (g i)) (flipAt_valid p hp i (g i) (hg i) (hgmax i)))
      (fun z => !(t.lowReport z)) ≤ 2*δ) :
    (∑ i ∈ H, -Real.log (4*δ) / (16 * g i ^ 2)) ≤ charge p (fun j => if j ∈ H then 1 else 0) t := by
  let c (i j : I) : ℝ := if i = j then 1 else 0
  calc
    _ ≤ ∑ i ∈ H, charge p (c i) t := by
      apply Finset.sum_le_sum
      intro i hi
      let q := flipAt p i (g i)
      have hq := flipAt_valid p hp i (g i) (hg i) (hgmax i)
      have ht := (actual_error_lower p q hp hq t).trans (htest i hi)
      have hpoint (j : I) : bitKL (p j) (q j) ≤ 16 * g i ^ 2 * c i j := by
        by_cases e : j = i
        · subst j
          simp only [q, flipAt, ite_true, c, mul_one, halign i hi]
          rw [oppositeBitKL_eq (by linarith [hg i]) (by linarith [hgmax i])]
          exact oppositeBernoulliKL_le (hg i).le (hgmax i)
        · simp [q, flipAt, c, e, Ne.symm e, bitKL]
      have hch := charge_mono p hp _ _ hpoint t
      rw [charge_scale] at hch
      have he : Real.exp (-(charge p (fun j => bitKL (p j) (q j)) t)) ≤ 4*δ := by linarith
      have hlog := Real.log_le_log (Real.exp_pos _) he
      rw [Real.log_exp] at hlog
      have hgi := hg i
      apply (div_le_iff₀ (by positivity : 0 < 16 * g i ^ 2)).mpr
      linarith
    _ = _ := by
      rw [charge_sum]
      congr 1
      funext j
      simp [c]

end AuditTree
end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
