module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.GlobalWindowLower

/-!
# Early reports on a bounded number of queries to one address

Stopping the entire tree immediately before the next over-budget visit to i
retains all small-report leaves whose original query count to i was within the
limit, even if arbitrarily many other addresses intervened.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

variable {I : Type}

/-- Evaluate an observable on the entire addressed transcript and the final report. -/
@[expose] public noncomputable def resultMean (p : I → ℝ)
    (f : List (I × Bool) → Bool → ℝ) (t : AuditTree I) : ℝ :=
  (t.records.map fun w => mass p w.1 * f w.1 w.2).sum

public theorem resultMean_query (p : I → ℝ) (f : List (I × Bool) → Bool → ℝ)
    (x : I) (l r : AuditTree I) :
    resultMean p f (.query x l r) =
      bitMass (p x) false * resultMean p (fun w b => f ((x,false)::w) b) l +
      bitMass (p x) true * resultMean p (fun w b => f ((x,true)::w) b) r := by
  simp only [resultMean, records, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  change (l.records.map fun w => (bitMass (p x) false * mass p w.1) * f ((x,false)::w.1) w.2).sum +
      (r.records.map fun w => (bitMass (p x) true * mass p w.1) * f ((x,true)::w.1) w.2).sum = _
  simp only [mul_assoc, List.sum_map_mul_left]

/-- Original number of visits to the nominated address in the observed word. -/
@[expose] public noncomputable def visits (i : I) (w : List (I × Bool)) : ℕ :=
  w.countP (fun a => decide (a.1=i))

/-- An attempt to use a further shot at i returns a large report. Other coordinates
may still be used without changing the remaining allowance for i. -/
@[expose] public noncomputable def trim (i : I) (t : AuditTree I) (n : ℕ) : AuditTree I :=
  match t with
  | .report b => .report b
  | .query x l r => if x=i then
      match n with
      | 0 => .report false
      | k+1 => .query x (trim i l k) (trim i r k)
    else .query x (trim i l n) (trim i r n)

private theorem visits_same (i : I) (a : Bool) (w : List (I × Bool)) :
    visits i ((i,a)::w) = visits i w + 1 := by simp [visits]

private theorem visits_other (i x : I) (hx : x ≠ i) (a : Bool) (w : List (I × Bool)) :
    visits i ((x,a)::w) = visits i w := by simp [visits,hx]

private theorem zero_result (p : I → ℝ) (t : AuditTree I) :
    resultMean p (fun _ _ => 0) t = 0 := by simp [resultMean]

/-- The capped tree accepts exactly the original small report before the local cutoff. -/
public theorem trim_small (p : I → ℝ) (i : I) (t : AuditTree I) (n : ℕ) :
    resultMean p (fun _ b => if b then 1 else 0) (trim i t n) =
    resultMean p (fun w b => if b ∧ visits i w ≤ n then 1 else 0) t := by
  induction t generalizing n with
  | report b => cases b <;> simp [trim, resultMean, records, mass, visits]
  | query x l r hl hr =>
    by_cases hx : x=i
    · subst x
      cases n with
      | zero =>
        rw [show trim i (.query i l r) 0 = .report false by simp [trim], resultMean_query]
        have zeroBranch (a : Bool) : (fun (w : List (I × Bool)) (b : Bool) =>
            if b ∧ visits i ((i,a)::w) ≤ 0 then (1:ℝ) else 0) = (fun _ _ => 0) := by
          funext w b; simp [visits_same]
        rw [zeroBranch, zeroBranch, zero_result, zero_result]
        simp [resultMean, records]
      | succ n =>
        have branch (a : Bool) : (fun (w : List (I × Bool)) (b : Bool) =>
            if b ∧ visits i ((i,a)::w) ≤ n+1 then (1:ℝ) else 0) =
            (fun w (b : Bool) => if b ∧ visits i w ≤ n then (1:ℝ) else 0) := by
          funext w b; by_cases hb : b ∧ visits i w ≤ n <;> simp [visits_same,hb]
        simp only [trim, ite_true, resultMean_query, hl n, hr n, branch]
    · have branch (a : Bool) : (fun (w : List (I × Bool)) (b : Bool) =>
          if b ∧ visits i ((x,a)::w) ≤ n then (1:ℝ) else 0) =
          (fun w (b : Bool) => if b ∧ visits i w ≤ n then (1:ℝ) else 0) := by
        funext w b; by_cases hb : b ∧ visits i w ≤ n <;> simp [visits_other _ _ hx,hb]
      simp only [trim, hx, ite_false, resultMean_query, hl n, hr n, branch]

/-- The expected number of visits at the capped address never exceeds its prefix length. -/
public theorem trim_charge (p : I → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (i : I) (t : AuditTree I) (n : ℕ) :
    charge p (fun x => if x=i then 1 else 0) (trim i t n) ≤ n := by
  induction t generalizing n with
  | report => simp [trim, charge]
  | query x l r hl hr =>
    have step (k : ℕ) :
        (1-p x)*charge p (fun a => if a=i then 1 else 0) (trim i l k) +
        p x*charge p (fun a => if a=i then 1 else 0) (trim i r k) ≤ k := by
      nlinarith [mul_le_mul_of_nonneg_left (hl k) (sub_nonneg.mpr (hp x).2.le),
        mul_le_mul_of_nonneg_left (hr k) (hp x).1.le]
    by_cases e : x=i
    · subst x
      cases n with
      | zero => simp [trim,charge]
      | succ n =>
        simp [trim,charge,bitMass]
        linarith [step n]
    · simpa [trim,e,charge,bitMass] using step n

/-- Evaluate the same observable directly on the finite stopped-record law. -/
public theorem leaf_expect_result (t : AuditTree I) (p : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (f : List (I × Bool) → Bool → ℝ) :
    (t.leafLaw p hp).expect (fun z => f (t.records.get z).1 (t.records.get z).2) =
      resultMean p f t := by
  have h := congrArg (fun l : List (List (I × Bool) × Bool) => (l.map fun w => mass p w.1 *
    f w.1 w.2).sum) (List.ofFn_get (l := t.records))
  simpa only [FinDist.expect, leafLaw, resultMean, Function.comp_apply,
    List.map_ofFn, List.sum_ofFn] using h

private theorem result_mono (t : AuditTree I) (p : I → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (f f' : List (I × Bool) → Bool → ℝ) (hff : ∀ w b, f w b ≤ f' w b) :
    resultMean p f t ≤ resultMean p f' t := by
  rw [← leaf_expect_result t p hp f, ← leaf_expect_result t p hp f']
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hff _ _) ((t.leafLaw p hp).nonneg z)

private theorem errors_eq (t : AuditTree I) (p q : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (hq : ∀ x, 0 < q x ∧ q x < 1) :
    FiniteInformationDivergence.errorSum (t.leafLaw p hp) (t.leafLaw q hq) (fun z => !(t.lowReport z)) =
    1 - resultMean p (fun _ b => if b then 1 else 0) t +
      resultMean q (fun _ b => if b then 1 else 0) t := by
  rw [← leaf_expect_result t p hp, ← leaf_expect_result t q hq]
  unfold FiniteInformationDivergence.errorSum FinDist.expect
  conv_rhs => lhs; lhs; rw [← (t.leafLaw p hp).sum_one]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  change (if !(t.records.get z).2 then _ else _) = _
  have hget : (t.records.get z).2 = t.records[z.val].2 := rfl
  rw [hget]
  cases h : t.records[z.val].2 <;> simp [h]

/-- Even a global report cannot often accept a good-world candidate after very few
measurements at the forced address, if it rarely accepts in the reference world. -/
public theorem early_report (t : AuditTree I) (i : I) (p q : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (hq : ∀ x, 0 < q x ∧ q x < 1)
    (g h : ℝ) (hg : 0 < g) (hgmax : g ≤ 1/4) (hh : 0 ≤ h) (hle : h ≤ g)
    (halign : p i = 1/2-g) (href : q i = 1/2+h) (hsame : ∀ x, x ≠ i → p x = q x)
    (n : ℕ) (hlimit : 24*g^2*n ≤ 1/128)
    (hsound : resultMean q (fun _ b => if b then 1 else 0) t ≤ 1/8) :
    resultMean p (fun w b => if b ∧ visits i w ≤ n then 1 else 0) t ≤ 3/16 := by
  let c := trim i t n
  have he := FinitePinsker.testing_lower (c.leafLaw p hp) (c.leafLaw q hq)
    (fun z => mass_pos p hp (c.records.get z).1) (fun z => mass_pos q hq (c.records.get z).1)
    (fun z => !(c.lowReport z))
  rw [errors_eq] at he
  have hk := (forced_margin_kl c i p q hp hq g h hg hgmax hh hle halign href hsame).trans
    ((mul_le_mul_of_nonneg_left (trim_charge p hp i t n) (by positivity)).trans hlimit)
  have hs : Real.sqrt (FiniteInformationDivergence.kl (c.leafLaw p hp) (c.leafLaw q hq)/2) ≤ 1/16 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  change 1-_ ≤ 1-resultMean p _ (trim i t n)+resultMean q _ (trim i t n) at he
  rw [trim_small, trim_small] at he
  have hm : resultMean q (fun w b => if b ∧ visits i w ≤ n then 1 else 0) t ≤ 1/8 :=
    (result_mono t q hq _ (fun _ b => if b then 1 else 0)
      (fun w b => by cases b <;> simp; split <;> norm_num)).trans hsound
  linarith

private theorem result_add (p : I → ℝ) (t : AuditTree I)
    (f f' : List (I × Bool) → Bool → ℝ) :
    resultMean p (fun w b => f w b + f' w b) t = resultMean p f t + resultMean p f' t := by
  simp only [resultMean,mul_add,List.sum_map_add]

private theorem result_visits_succ (i : I) (p : I → ℝ) (t : AuditTree I) :
    resultMean p (fun w _ => (visits i w : ℝ)+1) t =
      resultMean p (fun w _ => (visits i w : ℝ)) t + 1 := by
  simp only [resultMean,mul_add,mul_one,List.sum_map_add,mass_sum]

/-- Expected realized visits to i coincide with the tree's unit price on that address. -/
public theorem expected_visits (i : I) (p : I → ℝ) (t : AuditTree I) :
    resultMean p (fun w _ => (visits i w : ℝ)) t =
      charge p (fun x => if x=i then 1 else 0) t := by
  induction t with
  | report b => simp [resultMean, records, visits, charge]
  | query x l r hl hr =>
    rw [resultMean_query]
    by_cases e : x=i
    · subst x
      simp only [visits_same,Nat.cast_add,Nat.cast_one,result_visits_succ,hl,hr,charge,ite_true]
      simp [bitMass]; ring
    · simp only [visits_other _ _ e,hl,hr,charge,e,ite_false,zero_add]

/-- Natural closed and open endpoints keep the observable window measurable on the
actual stopped word, and the tail is paid by the same visit charge that bounds its KL. -/
public theorem window_power (t : AuditTree I) (i : I) (p : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (a b : ℕ)
    (hgood : 7/8 ≤ resultMean p (fun _ f => if f then 1 else 0) t)
    (hearly : resultMean p (fun w f => if f ∧ visits i w ≤ a then 1 else 0) t ≤ 3/16)
    (hcharge : charge p (fun x => if x=i then 1 else 0) t ≤ ((b:ℝ)+1)/8) :
    1/2 ≤ resultMean p (fun w f => if f ∧ a < visits i w ∧ visits i w ≤ b then 1 else 0) t := by
  let lo := fun (w : List (I × Bool)) (f : Bool) => if f ∧ visits i w ≤ a then (1:ℝ) else 0
  let win := fun (w : List (I × Bool)) (f : Bool) => if f ∧ a < visits i w ∧ visits i w ≤ b then (1:ℝ) else 0
  let late := fun (w : List (I × Bool)) (_ : Bool) => (visits i w : ℝ)/((b:ℝ)+1)
  have hpath (w : List (I × Bool)) (f : Bool) : (if f then (1:ℝ) else 0) ≤ (lo w f + win w f) + late w f := by
    have hn : 0 ≤ late w f := by dsimp [late]; positivity
    cases f
    · simpa [lo,win] using hn
    · by_cases h1 : visits i w ≤ a
      · simp [lo,win,h1,Nat.not_lt.mpr h1,hn]
      · by_cases h2 : visits i w ≤ b
        · simp [lo,win,h1,h2,Nat.lt_of_not_ge h1,hn]
        · have hcast : (b:ℝ)+1 ≤ (visits i w:ℝ) := by exact_mod_cast Nat.lt_of_not_ge h2
          have hh : 1 ≤ late w true := (one_le_div (by positivity)).mpr hcast
          simpa [lo,win,h1,h2] using hh
  have hsum := result_mono t p hp _ _ hpath
  rw [result_add,result_add] at hsum
  have hb : resultMean p late t = charge p (fun x => if x=i then 1 else 0) t / ((b:ℝ)+1) := by
    rw [← expected_visits i p t]
    simp only [resultMean,late,div_eq_mul_inv,← mul_assoc,List.sum_map_mul_right]
  have htail : resultMean p late t ≤ 1/8 := by rw [hb, div_le_iff₀ (by positivity)]; linarith
  change resultMean p lo t ≤ _ at hearly
  change _ ≤ resultMean p win t
  linarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree
