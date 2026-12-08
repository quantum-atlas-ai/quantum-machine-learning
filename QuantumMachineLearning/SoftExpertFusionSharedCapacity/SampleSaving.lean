module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateEndpoints
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapConfidence

/-!
# Fixed-confidence sample saving from tying the rare signs

On the square-dimensional swapped family, T is of order 1/sqrt(n) when
the rare signs are tied and of order sqrt(d/n) when they are free. A
single fixed exception probability separates the sufficient and necessary
sample costs at the same accuracy.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

private theorem finite_markov {X : Type} [Fintype X] (p : FinDist X) {n : ℕ}
    (g : (Fin n → X) → ℝ) (hg : ∀ s, 0 ≤ g s) (eps : ℝ) :
    eps*p.probEvent (fun s => eps < g s) ≤ recordMean p g := by
  classical
  unfold FinDist.probEvent recordMean
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ s ∈ Finset.univ.filter (fun s => eps < g s), p.probOf s*g s := by
      apply Finset.sum_le_sum
      intro s hs
      rw [mul_comm eps]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hs).2.le
        (Finset.prod_nonneg fun i _ => p.nonneg (s i))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun s _ _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => p.nonneg (s i)) (hg s))

/-- In dimension k² and the dense regime, n at least (102/eps)² suffices for the
low tied gate. The same confidence after releasing its signs requires at least
((1+k)/(16 eps))² observations. The lower conclusion is a necessary condition. -/
public theorem tied_saves_samples {k n : ℕ} (hk : 2 ≤ k) (hd : k^2 ≤ n) (eps : ℝ) (he : 0 < eps) :
    let u := 1/2+1/(4*(k:ℝ))
    let v := (3:ℝ)/4
    let q := fairLabelLaw (swapLaw (k^2) (by positivity))
    let free (xs : Fin n → Option (Fin (k^2)) × Bool) := sSup (Set.range fun t =>
      signGain xs (fused (swappedGate u v) (fun q => addressedFirst q.1) releasedSecond t))
    ((102/eps)^2 ≤ (n:ℝ) → q.probEvent (fun xs : Fin n → Option (Fin (k^2)) × Bool =>
      eps < swapGap u v xs) ≤ 1/136) ∧
    (q.probEvent (fun xs => eps < free xs) ≤ 1/136 → ((1+k)/(16*eps))^2 ≤ (n:ℝ)) := by
  classical
  let u := (1:ℝ)/2+1/(4*k)
  let v := (3:ℝ)/4
  have kk : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := by linarith
  have dn : 0 < k^2 := by positivity
  have hn := lt_of_lt_of_le dn hd
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  let r := Real.sqrt (n:ℝ)
  have rp : 0<r := Real.sqrt_pos.mpr nn
  have rs : r^2=n := Real.sq_sqrt nn.le
  have kn : (k:ℝ) ≤ r := (Real.le_sqrt kp.le nn.le).mpr (by exact_mod_cast hd)
  have rare : min 1 (Real.sqrt (((k^2:ℕ):ℝ)/n)) = k/r := by
    rw [Real.sqrt_div (by positivity),Nat.cast_pow,Real.sqrt_sq kp.le]
    exact min_eq_right ((div_le_one rp).mpr kn)
  have amp : 2*u-1 = 1/(2*k) := by dsimp [u]; field_simp; ring
  have hrange : u ∈ Set.Icc 0 1 := by
    constructor
    · dsimp [u]; positivity
    · have h : 1/(4*(k:ℝ)) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp [u]
      linarith
  let q := fairLabelLaw (swapLaw (k^2) dn)
  let G := swapGap (d:=k^2) (n:=n) u v
  let free := fun xs : Fin n → Option (Fin (k^2)) × Bool => sSup (Set.range fun t =>
    signGain xs (fused (swappedGate u v) (fun q => addressedFirst q.1) releasedSecond t))
  change ((102/eps)^2 ≤ (n:ℝ) → q.probEvent (fun s => eps < G s) ≤ 1/136) ∧
    (q.probEvent (fun s => eps < free s) ≤ 1/136 → ((1+k)/(16*eps))^2 ≤ (n:ℝ))
  constructor
  · intro need
    have h := (swap_mean_scale dn hn u v (by rw [amp]; positivity)).2
    rw [rare,amp] at h
    have μ : recordMean q G ≤ 3/(4*r) := h.trans_eq (by change (1/r+1/(2*k)*(k/r))/2 = _; field_simp; ring)
    have nz (s) : 0 ≤ G s := by
      change 0 ≤ swapGap u v s
      rw [show swapGap u v s = _ from swapped_empirical_gap hn u v (by rw [amp]; positivity) s]
      rw [amp]; positivity
    have rank : 102/eps ≤ r := (Real.le_sqrt (by positivity) nn.le).mpr need
    have rate := (div_le_iff₀ he).mp rank
    have cmp : 3/(4*r) ≤ eps*(1/136) := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [rate])
    exact le_of_mul_le_mul_left ((finite_markov q G nz eps).trans (μ.trans cmp)) he
  · intro p
    have e0 (s) : free s = swapGap 1 v s := untied_gap u v hrange s
    have att := swap_gap_const_probability dn hn 1 v (by norm_num) (by norm_num)
    dsimp only at att
    rw [rare] at att
    have level : (1+(k:ℝ))/(16*r) ≤ eps := by
      by_contra! bad
      have tail : (1:ℝ)/68 ≤ q.probEvent (fun s => eps < free s) := by
        refine att.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · intro s hs
          have hh := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
            rw [e0]
            apply bad.trans_le
            convert hh using 1
            change (1+(k:ℝ))/(16*r) = (1/r+(2*1-1)*(k/r))/16
            ring⟩
        · exact fun s _ _ => Finset.prod_nonneg fun i _ => q.nonneg (s i)
      linarith
    have LR := (div_le_iff₀ (by positivity)).mp level
    have suff : (1+(k:ℝ))/(16*eps) ≤ r := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [LR])
    exact (pow_le_pow_left₀ (by positivity) suff 2).trans_eq rs

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
