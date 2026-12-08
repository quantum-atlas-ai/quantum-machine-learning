module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.TestingResources
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.DyadicRateAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic lower frontier for calibration resources

Only the designated shell is changed in each testing alternative. The same
common-null price then charges the finest shell, the anchor-scale shell, or
all the shells at the critical exponent.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Logarithmic input necessity following from the actual omission-probability obstruction. -/
public theorem missed_mass_count (n : ℕ) (mass δ : ℝ) (hm : 0 < mass) (hm' : mass ≤ 1/2)
    (ht : (1-mass)^n ≤ 2*δ) :
    -Real.log (2*δ)/(2*mass) ≤ n := by
  have hbase : 0 < 1-mass := by linarith
  have hl := Real.log_le_log (pow_pos hbase n) ht
  rw [Real.log_pow] at hl
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase)
  rw [Real.log_inv] at hi
  have hq : (1-mass)⁻¹ - 1 ≤ 2*mass := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hbase]
    nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hm')]
  have hlower := mul_le_mul_of_nonneg_left (hi.trans hq) (Nat.cast_nonneg (α:=ℝ) n)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

/-- Splitting a shell into the floor of mass/precision gives an address of mass between
precision and twice precision, with the required multiplicity in the information bound. -/
public theorem floor_shell_count (m η : ℝ) (hη : 0 < η) (h : 2*η ≤ m) :
    let n := ⌊m/η⌋₊
    0 < n ∧ m ≤ 2*η*n ∧ η ≤ m/n ∧ m/n ≤ 2*η := by
  let n := ⌊m/η⌋₊
  have hr : 2 ≤ m/η := (le_div_iff₀ hη).mpr h
  have hN : 2 ≤ n := Nat.le_floor (by exact_mod_cast hr)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hfl : (n:ℝ) ≤ m/η := Nat.floor_le (by linarith)
  have hnxt : m/η < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hc : m ≤ 2*η*n := by
    have htop := (div_lt_iff₀ hη).mp hnxt
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 hη.le]
  refine ⟨by omega, hc, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr hc⟩
  linarith [(le_div_iff₀ hη).mp hfl]

/-- Normalized shell information term, with the fixed shell mass normalization cancelled. -/
@[expose] public noncomputable def shellPrice (d : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (d+1), marginThreshold j ^ s / (marginThreshold j)^2) /
    (marginThreshold d)^s

/-- Any single included shell contributes its full share to the common-null information. -/
private theorem shell_single (d j : ℕ) (h : j ≤ d) (s : ℝ) :
    (marginThreshold j^s / (marginThreshold j)^2)/(marginThreshold d)^s ≤ shellPrice d s := by
  unfold shellPrice
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (marginThreshold_pos _).le _)
  apply Finset.single_le_sum (fun i _ => div_nonneg
    (Real.rpow_nonneg (marginThreshold_pos i).le _) (sq_nonneg (marginThreshold i)))
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)

/-- A finest shell forces inverse squared gap cost, and an easy shell forces inverse
target-mass cost, for every positive exponent. -/
public theorem shellPrice_endpoints (d : ℕ) (s : ℝ) :
    1/(marginThreshold d)^2 ≤ shellPrice d s ∧
    ((marginThreshold 0)^s/(marginThreshold 0)^2)/(marginThreshold d)^s ≤ shellPrice d s := by
  constructor
  · have h := shell_single d d le_rfl s
    have hx := (Real.rpow_pos_of_pos (marginThreshold_pos d) s).ne'
    convert h using 1
    field_simp
  · exact shell_single d 0 (Nat.zero_le _) s

/-- Critical shell mass is proportional to the squared margin; all information charges
then coincide and their sum carries an extra factor equal to the number of scales. -/
public theorem shellPrice_critical (d : ℕ) :
    shellPrice d 2 = ((d+1:ℕ):ℝ)/(marginThreshold d)^2 := by
  unfold shellPrice
  simp only [Real.rpow_two, div_self (pow_ne_zero _ (marginThreshold_pos _).ne'),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Addressed-tree lower bound with actual dyadic shell means and masses. The shell count
is the floor of the ratio of mass to the alternative threshold eta. -/
public theorem tree_lower_phase {I : Type} (d : ℕ) (s A : ℝ) (hs : 0 < s) (hA : 0 < A)
    (count : Fin (d+1) → ℕ) (addr : (Σ j, Fin (count j)) ↪ I)
    (p g : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (hg : ∀ i, 0 < g i)
    (hgmax : ∀ i, g i ≤ 1/4) (hgap : ∀ j k, g (addr ⟨j,k⟩)=marginThreshold j)
    (hcount : ∀ j, count j = ⌊ (A*marginThreshold j^s) / (A*marginThreshold d^s/2) ⌋₊)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : 4*δ ≤ 1) (t : AuditTree I)
    (halign : ∀ i ∈ Finset.univ.map addr, p i=1/2+g i)
    (herror : ∀ i ∈ Finset.univ.map addr, FiniteInformationDivergence.errorSum (t.leafLaw p hp)
      (t.leafLaw (flipAt p i (g i)) (flipAt_valid p hp i (g i) (hg i) (hgmax i)))
      (fun z => !(t.lowReport z)) ≤ 2*δ) :
    -Real.log (4*δ)/16 * shellPrice d s ≤ charge p (fun i => if i ∈ Finset.univ.map addr then 1 else 0) t := by
  let η := A*marginThreshold d^s/2
  have hη : 0 < η := div_pos (mul_pos hA (Real.rpow_pos_of_pos (marginThreshold_pos d) s)) (by norm_num)
  have hsplit (j : Fin (d+1)) : A*marginThreshold j^s ≤ 2*η*count j := by
    have hj := Nat.le_of_lt_succ j.isLt
    have hscale := marginThreshold_eq_terminal_mul d j hj
    have hpow : (1:ℝ) ≤ 2^(d-j) := one_le_pow₀ (by norm_num)
    have hb : marginThreshold d ≤ marginThreshold j := by
      nlinarith [mul_le_mul_of_nonneg_left hpow (marginThreshold_pos d).le]
    have := floor_shell_count (A*marginThreshold j^s) η hη (by
      dsimp [η]
      nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (marginThreshold_pos d).le hb hs.le) hA.le])
    rw [hcount]
    exact this.2.1
  have h := addressed_shells_lower count addr p g hp hg hgmax (fun j => marginThreshold j)
    (fun j => A*marginThreshold j^s) (fun j => marginThreshold_pos j) hgap η δ hη hδ hδ' hsplit t halign herror
  apply le_trans _ h
  rw [Fin.sum_univ_eq_sum_range (fun j => A*marginThreshold j ^ s / (marginThreshold j)^2)]
  have hsum : (∑ j ∈ Finset.range (d+1), A*marginThreshold j^s/(marginThreshold j)^2) =
      A * ∑ j ∈ Finset.range (d+1), marginThreshold j^s/(marginThreshold j)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  unfold shellPrice
  dsimp [η]
  have hd := (Real.rpow_pos_of_pos (marginThreshold_pos d) s).ne'
  apply le_of_eq
  field_simp [hA.ne']
  ring

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
