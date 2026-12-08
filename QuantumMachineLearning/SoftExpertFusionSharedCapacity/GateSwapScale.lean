module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sample and dimension dependence of exchanged soft gates

The exact occupancy profile reduces uniformly to its sparse and dense scales,
including all sample sizes above and below the number of rare addresses.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Changing a bin's mean from x to x/2 costs between one and two in the occupancy profile. -/
private theorem half_profile {x : ℝ} (hx : 0 ≤ x) :
    min x (Real.sqrt x)/2 ≤ min (x/2) (Real.sqrt (x/2)) ∧
    min (x/2) (Real.sqrt (x/2)) ≤ min x (Real.sqrt x) := by
  have hh : Real.sqrt x/2 ≤ Real.sqrt (x/2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), div_pow,Real.sq_sqrt hx]
    linarith
  constructor
  · apply le_min
    · exact div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
    · exact (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)).trans hh
  · exact min_le_min (by linarith) (Real.sqrt_le_sqrt (by linarith))

/-- Around the rare-address occupancy crossover, one expression handles the full range. -/
public theorem swap_mean_scale {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (u v : ℝ) (ha : 0 ≤ 2*u-1) :
    let T := 1/Real.sqrt n + (2*u-1)*min 1 (Real.sqrt ((d:ℝ)/n))
    let D := recordMean (fairLabelLaw (swapLaw d hd)) (swapGap (n:=n) u v)
    T/8 ≤ D ∧ D ≤ T/2 := by
  have hp := swap_expected_profile hd hn u v ha
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have dd : (0:ℝ) < d := by exact_mod_cast hd
  let x := (n:ℝ)/d
  let y := Real.sqrt x
  have xx : 0 < x := div_pos nn dd
  have yy : 0 < y := Real.sqrt_pos.mpr xx
  have yn : y^2=x := Real.sq_sqrt xx.le
  have reciprocal : Real.sqrt ((d:ℝ)/n) = 1/y := by
    rw [show (d:ℝ)/n = x⁻¹ by dsimp [x]; rw [inv_div]]
    rw [Real.sqrt_inv,one_div]
  have sel : min (n:ℝ) (Real.sqrt n) = Real.sqrt n := min_eq_right (Real.sqrt_le_self_iff.mpr (Or.inr hn'))
  have ident : (d:ℝ)*min x y = n*min 1 (Real.sqrt ((d:ℝ)/n)) := by
    rw [reciprocal,mul_min_of_nonneg _ _ dd.le,mul_min_of_nonneg _ _ nn.le,mul_one]
    congr 1
    · dsimp [x]
      field_simp
    · field_simp
      calc
        (d:ℝ)*y^2 = d*x := by rw [yn]
        _ = n := by dsimp [x]; field_simp
  have std : (n:ℝ)*(1/Real.sqrt n) = Real.sqrt n := by
    have ht := Real.sq_sqrt nn.le
    field_simp
    nlinarith
  have H := half_profile nn.le
  have K := half_profile xx.le
  rw [sel] at H
  let amp := 2*u-1
  have ah : amp*(d:ℝ) ≥ 0 := mul_nonneg ha dd.le
  have za : (n:ℝ)*(1/(2*d)) = x/2 := by dsimp [x]; ring
  have zb : (n:ℝ)*(1/2) = n/2 := by ring
  dsimp only at hp ⊢
  rw [za,zb] at hp
  have hL := mul_le_mul_of_nonneg_left K.1 ah
  have hU := mul_le_mul_of_nonneg_left K.2 ah
  change (d:ℝ) * min x (Real.sqrt x) = n * min 1 (Real.sqrt ((d:ℝ)/n)) at ident
  dsimp only [amp] at hL hU
  obtain ⟨low,high⟩ := hp
  have eq : (2*u-1)*d*min x (Real.sqrt x) = n*((2*u-1)*min 1 (Real.sqrt ((d:ℝ)/n))) := by
    linear_combination (2*u-1)*ident
  constructor
  · apply le_trans _ low
    rw [div_div,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [std,H.1,hL,eq]
  · apply high.trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [std,H.2,hU,eq]

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
