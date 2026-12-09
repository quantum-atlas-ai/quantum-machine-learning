module

public import QuantumMachineLearning.Papers.MassiveData26.CorrelatedQueryHybrid
public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalConditioning
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorLeft

/-!

# Conditional budgets for correlated query words

The terms in the finite D.17 hybrid are unnormalized errors. Conditioning on
the observed prefix identifies each term as the observation probability times
the error between two channel means under its posterior law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)
open Qatlib.Concepts.ReferenceError.RefTraceError (tensorLeft_smul)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath (Operator)

noncomputable section
@[expose] public section

set_option maxHeartbeats 400000 in
private theorem observation_fiber_weighted_channel_difference {D : ℕ} {Ω H : Type}
    [Fintype Ω] [Fintype H] [DecidableEq H]
    (p : FinDist Ω) (stat : Ω → H) (h : H) (A P : Ω → QuantumChannel D D) :
    (∑ ω ∈ Finset.univ.filter (fun ω => stat ω = h), (p.prob ω : ℂ) •
      ((A ω).map - (P ω).map)) =
    ((observe p stat).prob h : ℂ) •
      ((oracleChannelMean (observationFiberLaw p stat h) A).map -
        (oracleChannelMean (observationFiberLaw p stat h) P).map) := by
  rw [oracleChannelMean_map, oracleChannelMean_map, ← Finset.sum_sub_distrib, Finset.smul_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← smul_sub ((observationFiberLaw p stat h).prob ω : ℂ) (A ω).map (P ω).map,
    smul_smul, ← Complex.ofReal_mul, observation_fiber_weighted_prob]
  by_cases he : stat ω = h
  · simp only [he, ite_true]
  · simp [he]

/-- Nonnegative real scaling preserves a finite diamond bound. -/
theorem finiteDiamondNorm_real_smul_le {D : ℕ}
    {M : Operator D →ₗ[ℂ] Operator D} {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hM : finiteDiamondNorm M ≤ ENNReal.ofReal e) :
    finiteDiamondNorm ((a : ℂ) • M) ≤ ENNReal.ofReal (a * e) := by
  apply (finiteDiamondNorm_le_iff_uniform D D _ _ (mul_nonneg ha he)).2
  intro r ρ
  rw [tensorLeft_smul, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((finiteDiamondNorm_le_iff_uniform D D M e he).1 hM r ρ) ha

set_option maxHeartbeats 650000 in
/-- The correlated channel word is bounded by the sum of its expected
conditional errors. The posteriors are exactly the finite observed-prefix
laws, with zero mass prefixes making zero contribution. -/
theorem correlated_query_word_diamond_norm_observed_le
    {D Q : ℕ} {Ω H : Type} [Fintype Ω] [Fintype H] [DecidableEq H]
    (p : FinDist Ω) (act ref : Fin Q → Ω → QuantumChannel D D)
    (stat : Fin Q → Ω → H) (pre post : Fin Q → H → QuantumChannel D D)
    (bound : Fin Q → H → ℝ)
    (hpre : ∀ q ω, pre q (stat q ω) =
      run ((List.ofFn fun j => act j ω).take q.val))
    (hpost : ∀ q ω, post q (stat q ω) =
      run ((List.ofFn fun j => ref j ω).drop q.succ.val))
    (hnonneg : ∀ q h, 0 ≤ bound q h)
    (hbound : ∀ q h, 0 < (observe p (stat q)).prob h →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) h) (act q)).map -
          (oracleChannelMean (observationFiberLaw p (stat q) h) (ref q)).map) ≤
        ENNReal.ofReal (bound q h)) :
    finiteDiamondNorm
      ((oracleChannelMean p (fun ω => run (List.ofFn fun j => act j ω))).map -
        (oracleChannelMean p (fun ω => run (List.ofFn fun j => ref j ω))).map) ≤
      ENNReal.ofReal (∑ q, (observe p (stat q)).expect (bound q)) := by
  apply (correlated_query_word_diamond_norm_le p act ref stat pre post hpre hpost).trans
  unfold FinDist.expect
  rw [ENNReal.ofReal_sum_of_nonneg (fun q _ =>
    Finset.sum_nonneg fun h _ => mul_nonneg ((observe p (stat q)).nonneg h) (hnonneg q h))]
  apply Finset.sum_le_sum
  intro q _
  rw [ENNReal.ofReal_sum_of_nonneg (fun h _ =>
    mul_nonneg ((observe p (stat q)).nonneg h) (hnonneg q h))]
  apply Finset.sum_le_sum
  intro h _
  rw [observation_fiber_weighted_channel_difference]
  have hm_nonneg := (observe p (stat q)).nonneg h
  by_cases hm_zero : (observe p (stat q)).prob h = 0
  · simp [hm_zero]
  · exact finiteDiamondNorm_real_smul_le hm_nonneg (hnonneg q h)
      (hbound q h (lt_of_le_of_ne hm_nonneg (fun he => hm_zero he.symm)))

end
end
end QuantumMachineLearning.Papers.MassiveData26
