module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapScale
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.FiniteConfidence
import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FiniteGapConfidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Attainable scale for the actual gate-swap gap

The optimized gain is nonnegative on every joint sample, and its expectation
always contains a root-n anchor. Its finite-product second moment therefore
controls a constant-probability lower tail.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The population actual sign loss equals one half for any input distribution
with independent fair labels. This also permits nonconstant strictly soft scores. -/
public theorem fair_sign_loss {X : Type} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    (fairLabelLaw p).expect (fun z => signLoss (f z.1) z.2) = 1/2 := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  have he (x : X) :
      (∑ b : Bool, (fairLabelLaw p).prob (x,b)*signLoss (f x) b) = p.prob x/2 := by
    rw [Fintype.sum_bool]
    change p.prob x/2 * signLoss (f x) true + p.prob x/2 * signLoss (f x) false = _
    nlinarith only [congrArg (p.prob x * ·) (fairLabel_loss (f x))]
  simp_rw [he]
  rw [← Finset.sum_div,p.sum_one]

/-- The actual optimized gap exceeds one sixteenth of the full sparse/dense scale
with probability at least 1/68, uniformly in every positive dimension and sample size. -/
public theorem swap_gap_const_probability {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (u v : ℝ) (ha : 0 ≤ 2*u-1) (hA : 2*u-1 ≤ 1) :
    let T := 1/Real.sqrt n + (2*u-1)*min 1 (Real.sqrt ((d:ℝ)/n))
    (1:ℝ)/68 ≤ (fairLabelLaw (swapLaw d hd)).probEvent
      (fun s : Fin n → Option (Fin d) × Bool => T/16 ≤ swapGap u v s) := by
  classical
  let q := fairLabelLaw (swapLaw d hd)
  let G := swapGap (d:=d) (n:=n) u v
  let D := recordMean q G
  let T := 1/Real.sqrt n + (2*u-1)*min 1 (Real.sqrt ((d:ℝ)/n))
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have hnz := nn.ne'
  have ss := Real.sq_sqrt nn.le
  have sr := Real.sqrt_pos.mpr nn
  have ht : T/8 ≤ D := (swap_mean_scale hd hn u v ha).1
  have base : 1/(8*Real.sqrt n) ≤ D := by
    apply le_trans _ ht
    dsimp only [T]
    have hr : 0 ≤ (2*u-1)*min 1 (Real.sqrt ((d:ℝ)/n)) := mul_nonneg ha (le_min zero_le_one (Real.sqrt_nonneg _))
    rw [show 1/(8*Real.sqrt (n:ℝ)) = (1/Real.sqrt n)/8 by ring]
    linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) base
  have gg (xs) : 0 ≤ G xs := by
    change 0 ≤ swapGap u v xs
    rw [show swapGap u v xs = _ from swapped_empirical_gap hn u v ha xs]
    positivity
  let f := fused (swappedGate (d:=d) u v) addressedFirst addressedSecond
  let g := fun t (z : Option (Fin d) × Bool) => signLoss (f t z.1) z.2
  have range (t z) : g t z ∈ Set.Icc 0 1 := by
    rcases z with ⟨x,b⟩
    change signLoss (fused _ _ _ t x) b ∈ _
    rw [addressed_fusion]
    cases x with
    | none => cases hs : t none <;> cases b <;> norm_num [signValue,signLoss]
    | some j =>
      cases hs : t (some j) <;> cases b <;> simp [signValue,signLoss] <;> constructor <;> linarith
  have idg (xs) : signTop (fun t => q.expect (g t)-FinDist.avg (g t) xs) = G xs := by
    unfold signTop G swapGap
    apply congrArg sSup
    apply congrArg Set.range
    funext t
    rw [show q.expect (g t) = 1/2 from fair_sign_loss (swapLaw d hd) (f t)]
    rfl
  have var := recordMean_sq_le_of_bounded_changes q G (1/n) (fun i s t h => by
    rw [← idg,← idg]
    exact gap_change q g range i s t h)
  have qnon : 0 ≤ q.probEvent (fun s => D/2 ≤ G s) :=
    Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun i _ => q.nonneg (s i)
  have scaled : 1/((n:ℝ)*4) ≤ 16*D^2 := by
    have sb := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(8*Real.sqrt n)) base 2
    have eq : (1/(8*Real.sqrt n))^2 = 1/(64*n) := by rw [div_pow,mul_pow,ss]; norm_num
    rw [eq] at sb
    have eq2 : 1/((n:ℝ)*4) = 16*(1/(64*n)) := by field_simp; ring
    rw [eq2]
    linarith
  have mom : recordMean q (fun s => G s^2) ≤ 17*D^2 := by
    have eq : (n:ℝ)*(1/n)^2/4 = 1/(n*4) := by field_simp
    rw [eq] at var
    change _ ≤ D^2+_ at var
    linarith
  have pal := (halfMean_prob_lower q G gg).trans (mul_le_mul_of_nonneg_left mom qnon)
  have lev : (1:ℝ)/68 ≤ q.probEvent (fun s => D/2 ≤ G s) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hD)
    change (D/2)^2 ≤ q.probEvent (fun s => D/2 ≤ G s) * (17*D^2) at pal
    nlinarith only [pal]
  refine lev.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro x hx
    have low := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show T/16 ≤ G x by linarith⟩
  · exact fun s _ _ => Finset.prod_nonneg fun i _ => q.nonneg (s i)

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
