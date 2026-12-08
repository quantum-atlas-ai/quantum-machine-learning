module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.CalibrationBlock
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-margin rows at the critical exponent

Small positive gaps can reach most of the fixed stages even though they are
correctly routed. These results use the actual correlated stage prefixes.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- A stage's error price remains valid up to an additive twice-relative-gap correction,
uniformly even for very small error prices. -/
public theorem shifted_price_le (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    a ^ ((1-x)^2) ≤ a + 2*x := by
  have ht : (1-x)^2 ≤ 1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have h := Real.geom_mean_le_arith_mean2_weighted (sq_nonneg (1-x))
    (sub_nonneg.mpr ht) ha (by norm_num : 0 ≤ (1:ℝ)) (by ring : (1-x)^2 + (1-(1-x)^2)=1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  nlinarith [mul_nonneg ha (sub_nonneg.mpr ht), sq_nonneg x]

/-- The geometric ratios of a finer gap to all earlier dyadic thresholds total less than one. -/
public theorem earlier_ratio_sum (j : ℕ) :
    ∑ i ∈ Finset.range j, marginThreshold j / marginThreshold i =
      1 - (1/2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hb := marginThreshold_succ j
    have hterm (i : ℕ) : marginThreshold (j+1) / marginThreshold i =
        (1/2:ℝ)*(marginThreshold j / marginThreshold i) := by rw [hb]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_range_succ, ih, div_self (marginThreshold_pos _).ne', pow_succ]
    ring

/-- On a weakly positive input, the chance of a prefix accepting the correct candidate is
controlled by the actual false-agreement spending plus the gap shift at each stage. -/
public theorem earlyAgreement_le (sch : ScheduledShots) (K j : ℕ) (hj : j ≤ K)
    (p : FinDist Bool) (g : ℝ) (hp : orientedMargin true (p.prob true)=g) (hg : 0 ≤ g)
    (a : ℕ → ℝ) (ha : ∀ i ≤ j, Real.exp (-2*(sch.shots i:ℝ)*marginThreshold i^2) ≤ a i)
    (hsmall : ∀ i ≤ j, g < marginThreshold i) :
    p.probEvent (fun z : Fin (sch.shots K) → Bool => agreed sch j true (streamFromRecord z)) ≤
      ∑ i ∈ Finset.range (j+1), (a i + 2*(g/marginThreshold i)) := by
  let ev (i : Fin (j+1)) (z : Fin (sch.shots K) → Bool) :=
    marginThreshold i ≤ orientedMargin true (sch.empiricalMean i (streamFromRecord z))
  calc
    _ ≤ p.probEvent (fun z => ∃ i, ev i z) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z _ _
        exact Finset.prod_nonneg fun i _ => p.nonneg (z i)
    _ ≤ ∑ i, p.probEvent (ev i) := FinDist.union_bound p ev
    _ ≤ ∑ i : Fin (j+1), (a i + 2*(g/marginThreshold i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := Nat.le_of_lt_succ i.isLt
      let b := marginThreshold i
      let n : ℝ := sch.shots i
      have hb : 0 < b := marginThreshold_pos _
      have hdiff : 0 < b-g := sub_pos.mpr (hsmall i hi)
      have ht := sch.oriented_stage_tail i _ (sch.increasing (hi.trans hj)) p false (b-g) hdiff
      have hfalse (x : ℝ) : orientedMargin false x = -orientedMargin true x := by simp [orientedMargin]
      rw [hfalse _, hp] at ht
      have hrec : p.probEvent (ev i) ≤ Real.exp (-2*n*(b-g)^2) := by
        apply le_trans _ ht
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro z hz
          have he : b ≤ orientedMargin true (sch.empiricalMean i (streamFromRecord z)) := (Finset.mem_filter.mp hz).2
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hfalse]
          linarith
        · intro z _ _
          exact Finset.prod_nonneg fun l _ => p.nonneg (z l)
      have hscale : Real.exp (-2*n*(b-g)^2) = Real.exp (-2*n*b^2)^((1-g/b)^2) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp [hb.ne']
      rw [hscale] at hrec
      have hx : g/b ≤ 1 := (div_le_one hb).mpr (hsmall i hi).le
      apply (hrec.trans (Real.rpow_le_rpow (Real.exp_pos _).le (ha i hi) (sq_nonneg _))).trans
      exact shifted_price_le _ _ ((Real.exp_pos _).le.trans (ha i hi)) (div_nonneg hg hb.le) hx
    _ = _ := Fin.sum_univ_eq_sum_range (fun i : ℕ => a i + 2*(g/marginThreshold i)) (j+1)

/-- Earlier agreement remains agreement when further stages are allowed. -/
private theorem agreed_mono (sch : ScheduledShots) (a : Bool) (z : ℕ → Bool) {k j : ℕ}
    (h : k ≤ j) : agreed sch k a z → agreed sch j a z := by
  rintro ⟨i,hi⟩
  exact ⟨⟨i, by omega⟩, hi⟩

/-- While the record remains unresolved the successive charges exhaust the current prefix. -/
private theorem fullCharge_of_unresolved (sch : ScheduledShots) (a : Bool) (z : ℕ → Bool)
    (j : ℕ) (hn : ¬ agreed sch j a z) :
    rowCharge sch a z (j+1) = sch.shots (j+1) := by
  induction j with
  | zero => simp [rowCharge, hn, extraShots]
  | succ j ih =>
    have hp : ¬ agreed sch j a z := fun h => hn (agreed_mono sch a z (Nat.le_succ _) h)
    rw [rowCharge, ite_eq_right hn, ih hp]
    unfold extraShots; ring

/-- Extending a row's maximum depth never subtracts a charge. -/
private theorem rowCharge_mono (sch : ScheduledShots) (a : Bool) (z : ℕ → Bool) :
    Monotone (rowCharge sch a z) := monotone_nat_of_le_succ (by
  intro k
  rw [rowCharge]
  apply le_add_of_nonneg_right
  split
  · exact le_rfl
  · unfold extraShots; exact sub_nonneg.mpr (Nat.cast_le.mpr (sch.increasing (Nat.le_succ _))))

/-- If agreement before stage j+1 is unlikely under the actual shell mean, that
row consumes at least half its full stage count in expectation on one master record. -/
private theorem charge_ge_of_early (sch : ScheduledShots) (K j : ℕ) (hj : j+1 ≤ K)
    (p : FinDist Bool)
    (hearly : p.probEvent (fun z : Fin (sch.shots K) → Bool => agreed sch j true (streamFromRecord z)) ≤ 1/2) :
    (sch.shots (j+1) : ℝ)/2 ≤ ∑ z : Fin (sch.shots K) → Bool, p.probOf z *
      rowCharge sch true (streamFromRecord z) K := by
  let E (z : Fin (sch.shots K) → Bool) := agreed sch j true (streamFromRecord z)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ E (fun z => p.probOf z)).trans (p.sum_probOf _)
  have hh : (1:ℝ)/2 ≤ ∑ z ∈ Finset.univ.filter (fun z => ¬ E z), p.probOf z := by
    change (∑ z ∈ Finset.univ.filter E, p.probOf z) ≤ 1/2 at hearly
    linarith
  calc
    _ ≤ (sch.shots (j+1):ℝ)*(∑ z ∈ Finset.univ.filter (fun z => ¬ E z), p.probOf z) := by
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (sch.shots (j+1)))]
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro z _
      have hpz : 0 ≤ p.probOf z := Finset.prod_nonneg fun i _ => p.nonneg (z i)
      by_cases h : E z
      · simp only [h, not_true_eq_false, ite_false]
        exact mul_nonneg hpz (rowCharge_nonnegative ..)
      · simp only [h, not_false_eq_true, ite_true]
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ hpz
        rw [← fullCharge_of_unresolved sch true _ j h]
        exact rowCharge_mono sch true _ hj

/-- In shell j, where g is one thirty-second of its test threshold, an all-correct
row spends at least half of the j-th cumulative count in expectation. -/
public theorem critical_shell_charge (sch : ScheduledShots) (K j : ℕ) (hj : j ≤ K)
    (p : FinDist Bool) (hp : orientedMargin true (p.prob true) = marginThreshold j/32)
    (a : ℕ → ℝ) (ha : ∀ i ≤ K, Real.exp (-2*(sch.shots i:ℝ)*marginThreshold i^2) ≤ a i)
    (hsp : (∑ i ∈ Finset.range (K+1), a i) ≤ 1/4) :
    (sch.shots j:ℝ)/2 ≤ ∑ z : Fin (sch.shots K) → Bool, p.probOf z *
      rowCharge sch true (streamFromRecord z) K := by
  cases j with
  | zero =>
    calc
      _ ≤ (sch.shots 0:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (sch.shots 0)]
      _ = ∑ z : Fin (sch.shots K) → Bool, p.probOf z * (sch.shots 0:ℝ) := by rw [← Finset.sum_mul, p.sum_probOf, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul_of_nonneg_left (rowCharge_mono sch true _ (Nat.zero_le K))
          (Finset.prod_nonneg fun i _ => p.nonneg _)
  | succ k =>
    have hb := marginThreshold_pos (k+1)
    apply charge_ge_of_early sch K k hj p
    have ht := earlyAgreement_le sch K k ((Nat.le_succ k).trans hj) p _ hp (by positivity) a
      (fun i hi => ha i (hi.trans ((Nat.le_succ k).trans hj))) (by
        intro i hi
        have scale := marginThreshold_eq_terminal_mul (k+1) i (hi.trans (Nat.le_succ k))
        have hpow : (1:ℝ) ≤ 2^(k+1-i) := one_le_pow₀ (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left hpow hb.le])
    have hpart : (∑ i ∈ Finset.range (k+1), a i) ≤ 1/4 := by
      apply le_trans _ hsp
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro i hi _
      exact (Real.exp_pos _).le.trans (ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    have hr : (∑ i ∈ Finset.range (k+1), 2*(marginThreshold (k+1)/32/marginThreshold i)) =
        (1/16:ℝ) * (1-(1/2:ℝ)^(k+1)) := by
      rw [← earlier_ratio_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [Finset.sum_add_distrib, hr] at ht
    linarith [show 0 ≤ (1/2:ℝ)^(k+1) by positivity]

/-- Total exposure over a Bonferroni-certified menu must pay the logarithm of the number
of stages in addition to one exposure per stage. This holds for every allocation. -/
public theorem critical_sum_exposure (sch : ScheduledShots) (d : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ≤ d, Real.exp (-2*(sch.shots j:ℝ)*marginThreshold j^2) ≤ a j)
    (hsp : (∑ j ∈ Finset.range (d+1), a j) ≤ 1/4) :
    ((d+1:ℕ):ℝ) * Real.log (4*((d+1:ℕ):ℝ))/2 ≤
      ∑ j ∈ Finset.range (d+1), (sch.shots j:ℝ)*marginThreshold j^2 := by
  let n : ℝ := d+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hpoint (j : ℕ) (hj : j ≤ d) :
      Real.log (4*n) - 2*((sch.shots j:ℝ)*marginThreshold j^2) ≤ 4*n*a j - 1 := by
    have ha' := (Real.exp_pos _).trans_le (ha j hj)
    have hl := Real.log_le_log (Real.exp_pos _) (ha j hj)
    rw [Real.log_exp] at hl
    have h := Real.log_le_sub_one_of_pos (mul_pos (by positivity : 0 < 4*n) ha')
    rw [Real.log_mul (by positivity) ha'.ne'] at h
    linarith
  have hsum := Finset.sum_le_sum (s:=Finset.range (d+1)) (fun j hj => hpoint j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hbudget := mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ 4*n)
  dsimp [n] at *
  push_cast at *
  linarith

/-- The critical masses on the first d+1 shells of the same geometric population force a
linear-logarithmic cost for every first-agreement procedure with summable stagewise
Hoeffding error spends. The expression on the right is the mean physical charge contributed
by those shells alone; omitting the easy anchor and the later shells can only decrease it. -/
public theorem critical_actual_shells_lower (sch : ScheduledShots) (d : ℕ) (p : ℕ → FinDist Bool)
    (hp : ∀ j ≤ d, orientedMargin true ((p j).prob true)=marginThreshold j/32)
    (a : ℕ → ℝ) (ha : ∀ j ≤ d, Real.exp (-2*(sch.shots j:ℝ)*marginThreshold j^2) ≤ a j)
    (hsp : (∑ j ∈ Finset.range (d+1), a j) ≤ 1/4) :
    (3/(16*32^2):ℝ) * ((d+1:ℕ):ℝ) * Real.log (4*((d+1:ℕ):ℝ)) ≤
      ∑ j ∈ Finset.range (d+1), ((3/4:ℝ)*(marginThreshold j/32)^2) *
        ∑ z : Fin (sch.shots d) → Bool, (p j).probOf z * rowCharge sch true (streamFromRecord z) d := by
  have he := critical_sum_exposure sch d a ha hsp
  calc
    _ ≤ (3/(8*32^2):ℝ) * ∑ j ∈ Finset.range (d+1), (sch.shots j:ℝ)*marginThreshold j^2 := by
      linarith only [mul_le_mul_of_nonneg_left he (by norm_num : 0 ≤ (3/(8*32^2):ℝ))]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hi := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have ht := critical_shell_charge sch d j hi (p j) (hp j hi) a ha hsp
      have hw : 0 ≤ (3/4:ℝ)*(marginThreshold j/32)^2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left ht hw]

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
