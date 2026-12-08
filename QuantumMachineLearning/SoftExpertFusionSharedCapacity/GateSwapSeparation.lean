module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapConfidence
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapQubit

/-!
# Two exchanged strictly soft gates on the same physical experts

In dimension k² with at least k² iid inputs, the gap for strong weight on
rare addresses is between k/12 and k times the weak-weight gap. Both means
and their lower-tail witnesses are for the same labelled population.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The two strictly interior weights on the same experts have matching order-k
separation, including the density crossover at n=k². -/
public theorem equal_law_gap_ratio {k n : ℕ} (hk : 2 ≤ k) (hd : k^2 ≤ n) :
    let low := 1/2 + 1/(4*(k:ℝ))
    let high := (3:ℝ)/4
    let p := fairLabelLaw (swapLaw (k^2) (by positivity))
    let Dₗ := recordMean p (swapGap (n:=n) low high)
    let Dₕ := recordMean p (swapGap (n:=n) high low)
    0 < low ∧ low < high ∧ high < 1 ∧ 0 < Dₗ ∧ (k:ℝ)/12*Dₗ ≤ Dₕ ∧ Dₕ ≤ k*Dₗ := by
  let u := (1:ℝ)/2+1/(4*k)
  let v := (3:ℝ)/4
  have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have dn : 0 < k^2 := by positivity
  have hn : 0 < n := lt_of_lt_of_le dn hd
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  let r := Real.sqrt (n:ℝ)
  have rr : 0 < r := Real.sqrt_pos.mpr nn
  have dd : (k:ℝ)^2 ≤ n := by exact_mod_cast hd
  have kr : (k:ℝ) ≤ r := (Real.le_sqrt (by positivity) nn.le).mpr dd
  have rare : min 1 (Real.sqrt (((k^2:ℕ):ℝ)/n)) = k/r := by
    rw [Real.sqrt_div (by positivity),Nat.cast_pow,Real.sqrt_sq kp.le]
    exact min_eq_right ((div_le_one rr).mpr kr)
  have aₗ : 2*u-1 = 1/(2*k) := by dsimp [u]; field_simp; ring
  have aₕ : 2*v-1 = 1/2 := by norm_num [v]
  have lpos : 0 < u := by dsimp [u]; positivity
  have lv : u < v := by
    change 1/2 + 1/(4*(k:ℝ)) < 3/4
    have : 1/(4*(k:ℝ)) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let p := fairLabelLaw (swapLaw (k^2) dn)
  let Dl := recordMean p (swapGap (n:=n) u v)
  let Dh := recordMean p (swapGap (n:=n) v u)
  have L := swap_mean_scale dn hn u v (by rw [aₗ]; positivity)
  have H := swap_mean_scale dn hn v u (by rw [aₕ]; norm_num)
  dsimp only at L H
  rw [rare,aₗ] at L
  rw [rare,aₕ] at H
  change (1/r+1/(2*k)*(k/r))/8 ≤ Dl ∧ Dl ≤ (1/r+1/(2*k)*(k/r))/2 at L
  change (1/r+1/2*(k/r))/8 ≤ Dh ∧ Dh ≤ (1/r+1/2*(k/r))/2 at H
  have lowScale : 1/r+1/(2*k)*(k/r) = 3/(2*r) := by field_simp; ring
  rw [lowScale] at L
  change 0 < u ∧ u < v ∧ v < 1 ∧ 0 < Dl ∧ (k:ℝ)/12*Dl ≤ Dh ∧ Dh ≤ k*Dl
  refine ⟨lpos,lv,by norm_num [v],lt_of_lt_of_le (by positivity) L.1,?_,?_⟩
  · calc
      (k:ℝ)/12*Dl ≤ (k:ℝ)/12*(3/(2*r)/2) := mul_le_mul_of_nonneg_left L.2 (by positivity)
      _ ≤ (1/r+1/2*(k/r))/8 := by
        have q : (k:ℝ)/12*(3/(2*r)/2) = (1/2*(k/r))/8 := by ring
        rw [q]
        linarith [one_div_pos.mpr rr]
      _ ≤ Dh := H.1
  · have scale (s : Fin n → Option (Fin (k^2)) × Bool) :
        swapGap v u s ≤ k*swapGap u v s := by
      rw [show swapGap v u s = _ from swapped_empirical_gap hn v u (by rw [aₕ]; norm_num) s,
        show swapGap u v s = _ from swapped_empirical_gap hn u v (by rw [aₗ]; positivity) s,aₗ,aₕ]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have eq (z : ℝ) : (k:ℝ)*(1/(2*k)*z) = 1/2*z := by field_simp
      rw [mul_add,eq]
      nlinarith only [mul_nonneg (abs_nonneg (cellCount s none)) (show 0 ≤ (k:ℝ)-1 by linarith)]
    unfold Dh Dl recordMean
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by
      calc
        p.probOf s*swapGap v u s ≤ p.probOf s*(k*swapGap u v s) :=
          mul_le_mul_of_nonneg_left (scale s) (Finset.prod_nonneg fun i _ => p.nonneg (s i))
        _ = _ := by ring

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
