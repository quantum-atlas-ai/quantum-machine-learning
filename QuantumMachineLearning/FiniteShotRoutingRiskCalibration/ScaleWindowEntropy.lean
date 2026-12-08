module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.DyadicWindowCount
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuxiliaryTree
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.HiddenTailLaws

/-!
# The normalized visit cost of an unknown scale

The very same tree issues the one global report and is compared at every forced
bias with a strictly positive reference bias. Pointwise powers follow from the
report, local prefix comparison, and the actual visit ledger. Their overlap
forces the logarithm of the number of scales into average paid visits.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Probability mass of a literal event on the stopped words and global report. -/
public theorem record_event {I : Type} (t : AuditTree I) (p : I → ℝ)
    (hp : ∀ u, 0 < p u ∧ p u < 1) (B : List (I × Bool) → Bool → Prop)
    [∀ w, DecidablePred (B w)] :
    (∑ z ∈ Finset.univ.filter (fun z : Fin t.records.length => B (t.records.get z).1 (t.records.get z).2),
      (t.leafLaw p hp).prob z) = resultMean p (fun w b => if B w b then 1 else 0) t := by
  rw [← leaf_expect_result t p hp,Finset.sum_filter]
  unfold FinDist.expect
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp_all

public theorem charge_nonnegative {I : Type} (t : AuditTree I) (p : I → ℝ)
    (hp : ∀ u, 0 < p u ∧ p u < 1) (c : I → ℝ) (hc : ∀ u, 0 ≤ c u) : 0 ≤ charge p c t := by
  induction t with
  | report => rfl
  | query x l r hl hr =>
    simp only [charge,BernoulliPolicy.bitMass,Bool.false_eq_true,ite_false,ite_true]
    exact add_nonneg (add_nonneg (hc x) (mul_nonneg (sub_nonneg.mpr (hp x).2.le) hl)) (mul_nonneg (hp x).1.le hr)

/-- Per-address finite entropy cost before averaging over the original hidden product population. -/
public theorem scale_entropy (d : ℕ) (t : AuditTree AuxAddress)
    (hgood : ∀ j : Fin (d+1), 7/8 ≤ value (auxMean (1/2-marginThreshold j))
      (fun _ => 0) (fun b => if b then 1 else 0) t)
    (hbad : value (auxMean (1/2+marginThreshold d)) (fun _ => 0)
      (fun b => if b then 1 else 0) t ≤ 1/8) :
    ((d+1:ℕ):ℝ)*(Real.log (d+1)-128) ≤ 98*∑ j : Fin (d+1), marginThreshold j^2 *
      charge (auxMean (1/2-marginThreshold j)) (fun z => if z=none then 1 else 0) t := by
  let g := fun j : Fin (d+1) => marginThreshold j
  let p := fun j : Fin (d+1) => auxMean (1/2-g j)
  let q := auxMean (1/2+marginThreshold d)
  let c := fun z : AuxAddress => if z=none then (1:ℝ) else 0
  have hp (j : Fin (d+1)) (z : AuxAddress) : 0 < p j z ∧ p j z < 1 := aux_valid _ (by
    dsimp [g]; constructor <;> linarith [gap_quarter j,marginThreshold_pos j]) z
  have hq (z : AuxAddress) : 0 < q z ∧ q z < 1 := aux_valid _ (by
    constructor <;> linarith [gap_quarter d,marginThreshold_pos d]) z
  have hle (j : Fin (d+1)) : marginThreshold d ≤ g j := by
    have he := marginThreshold_eq_terminal_mul d j (by omega)
    have hm : (1:ℝ) ≤ 2^(d-j) := one_le_pow₀ (by norm_num)
    dsimp [g]; nlinarith [mul_le_mul_of_nonneg_right hm (marginThreshold_pos d).le]
  have hsame (j : Fin (d+1)) (z : AuxAddress) (hz : z ≠ none) : p j z=q z := by cases z <;> simp_all [p,q,auxMean]
  let x := fun j : Fin (d+1) => (g j)^2*charge (p j) c t
  have hx (j : Fin (d+1)) : 0 ≤ x j := mul_nonneg (sq_nonneg _) (charge_nonnegative _ _ (hp j) c (fun z => by dsimp [c]; split <;> norm_num))
  let J : ℝ := d+1
  have hJ : 0 < J := by dsimp [J]; positivity
  let H := (∑ j, x j)/J
  have hH : 0 ≤ H := div_nonneg (Finset.sum_nonneg (fun j _ => hx j)) hJ.le
  have hs : ∑ j, x j = J*H := by dsimp [H]; field_simp [hJ.ne']
  let C := Finset.univ.filter (fun j => x j ≤ 2*(H+1))
  have hC : J ≤ 2*(C.card:ℝ) := by simpa [C,J] using cheap_card x hx H hH (by simpa [J] using hs)
  let a := fun j : C => ⌊1/(4096*(g j.val)^2)⌋₊
  let b := fun j : C => ⌊16*(H+1)/(g j.val)^2⌋₊
  let A := Finset.univ.filter (fun z : Fin t.records.length => (t.records.get z).2=true)
  let W := fun j : C => Finset.univ.filter (fun z : Fin t.records.length =>
    (t.records.get z).2=true ∧ a j < visits none (t.records.get z).1 ∧ visits none (t.records.get z).1 ≤ b j)
  have hlow := value_report q t ▸ hbad
  have hcj (j : C) : x j.val ≤ 2*(H+1) := (Finset.mem_filter.mp j.property).2
  have hK (j : C) : FiniteInformationDivergence.kl (t.leafLaw (p j.val) (hp j.val)) (t.leafLaw q hq) ≤ 48*(H+1) := by
    have h := forced_margin_kl t none _ _ (hp j.val) hq (g j.val) (marginThreshold d) (marginThreshold_pos _)
      (gap_quarter _) (marginThreshold_pos _).le (hle j.val) rfl rfl (hsame j.val)
    apply h.trans
    calc
      _ = 24*x j.val := by
        dsimp only [x]; rw [mul_assoc]; congr 2
        congr 1; funext z; by_cases hz : z=none <;> simp only [c,hz,ite_true,ite_false]
      _ ≤ _ := by linarith [hcj j]
  have hm (j : C) : 1/2 ≤ ∑ z ∈ W j, (t.leafLaw (p j.val) (hp j.val)).prob z := by
    rw [show (∑ z ∈ W j, (t.leafLaw (p j.val) (hp j.val)).prob z) = _ from
      record_event t _ (hp j.val) (fun w f => f=true ∧ a j < visits none w ∧ visits none w ≤ b j)]
    apply window_power t none _ (hp j.val) (a j) (b j) _ _ _
    · simpa only [← value_report] using hgood j.val
    · apply early_report t none _ q (hp j.val) hq (g j.val) (marginThreshold d) (marginThreshold_pos _)
        (gap_quarter _) (marginThreshold_pos _).le (hle j.val) rfl rfl (hsame j.val) _ _ hlow
      have hz := Nat.floor_le (show 0 ≤ 1/(4096*(g j.val)^2) by positivity)
      have hp2 : 0 < g j.val := marginThreshold_pos _
      calc
        _ ≤ 24*(g j.val)^2*(1/(4096*(g j.val)^2)) := mul_le_mul_of_nonneg_left hz (by positivity)
        _ ≤ _ := by field_simp [hp2.ne']; nlinarith
    · have hk := Nat.lt_floor_add_one (16*(H+1)/(g j.val)^2)
      have hv : 0 < (g j.val)^2 := sq_pos_of_pos (marginThreshold_pos _)
      have huv := (div_lt_iff₀ hv).mp hk
      have hxj := hcj j
      change (g j.val)^2*charge (p j.val) c t ≤ _ at hxj
      calc
        _ = charge (p j.val) c t := by
          congr 1; funext z; by_cases hz : z=none <;> simp only [c,hz,ite_true,ite_false]
        _ ≤ _ := by
          apply (mul_le_mul_iff_right₀ hv).mp
          dsimp only [b]; nlinarith
  have hcover : boundedWindowOverlap W A (65536*(H+1)+1) := by
    apply overlap_of_windows
    intro z s hmemb
    constructor
    · intro _
      exact dyadic_window_count s (fun j : C => j.val.val)
        (fun _ _ h => Subtype.ext (Fin.ext h)) (visits none (t.records.get z).1) H hH
        (fun j hj => (Finset.mem_filter.mp ((hmemb j).mp hj)).2.2)
    · intro hz
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ((hmemb j).mp hj)).2.1⟩)
  have hA : (∑ z ∈ A, (t.leafLaw q hq).prob z) ≤ 1/8 := by
    rw [show (∑ z ∈ A, (t.leafLaw q hq).prob z) = _ from record_event t q hq (fun _ b => b=true)]
    exact hlow
  have total := global_window_sum (t.leafLaw q hq) (fun j : C => t.leafLaw (p j.val) (hp j.val))
    (fun j z => mass_pos _ (hp j.val) (t.records.get z).1) (fun z => mass_pos _ hq (t.records.get z).1)
    W A (48*(H+1)) _ (1/8) hm hK hcover (by positivity) hA
  rw [Fintype.card_coe] at total
  have he : 0 < Real.exp (96*(H+1)) := Real.exp_pos _
  rw [show -2*(48*(H+1))= -(96*(H+1)) by ring,Real.exp_neg] at total
  have hh := mul_le_mul_of_nonneg_right total he.le
  have cancel (y m : ℝ) (hy : y ≠ 0) : m*(y⁻¹/4)*y = m/4 := by field_simp
  rw [cancel _ _ he.ne'] at hh
  have grow := Real.add_one_le_exp H
  have hfloor : 65537 ≤ Real.exp 32 := by
    have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 32
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢; linarith
  have hsize : J ≤ Real.exp (128+98*H) := by
    have hbound : J ≤ (65536*(H+1)+1)*Real.exp (96*(H+1)) := by
      linarith only [hC,hh]
    apply hbound.trans
    have hc0 : 65536*(H+1)+1 ≤ 65537*Real.exp H := by nlinarith [hH,grow]
    calc
      _ ≤ (Real.exp 32*Real.exp H)*Real.exp (96*(H+1)) :=
        mul_le_mul_of_nonneg_right (hc0.trans (mul_le_mul_of_nonneg_right hfloor (Real.exp_pos _).le)) he.le
      _ = Real.exp (128+97*H) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hlog := (Real.log_le_iff_le_exp hJ).mpr hsize
  have heq : ((d+1:ℕ):ℝ) = J := by simp [J]
  rw [heq]
  change J*(Real.log J-128) ≤ 98*∑ j, x j
  rw [hs]
  nlinarith [mul_le_mul_of_nonneg_left hlog hJ.le]

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
