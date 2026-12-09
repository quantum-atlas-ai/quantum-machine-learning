module

public import QuantumMachineLearning.Papers.MassiveData26.CorrelatedQueryConditionalBudget

/-!

# Finite error budget on successful and failed preprocessing records

Zhao et al., arXiv:2604.07639v2, equation (386), average the conditional
diamond error over retained classical records. The failed records contribute
at most twice their total probability.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.RawChannelWord.CptpWordBound (g1)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

noncomputable section
@[expose] public section

/-- The finite diamond distance of two CPTP channels is at most two. -/
theorem channel_diamond_distance_le_two {D : ℕ} (A P : QuantumChannel D D) :
    finiteDiamondNorm (A.map - P.map) ≤ ENNReal.ofReal 2 := by
  apply (finiteDiamondNorm_le_iff_uniform D D _ 2 (by norm_num)).2
  intro r X
  rw [diamond_tensorLeft_map_sub]
  calc
    _ ≤ (tensorLeft A.map X).traceNorm + (tensorLeft P.map X).traceNorm := by
      rw [sub_eq_add_neg, ← Matrix.traceNorm_neg (tensorLeft P.map X)]
      exact Matrix.traceNorm_add_le _ _
    _ ≤ 2 * X.traceNorm := by linarith [(g1 D D A).1 r X, (g1 D D P).1 r X]

/-- The conditional channel diamond errors average to at most the good-record
contribution plus twice the failed-record probability. -/
theorem state_sketch_failure_budget {D : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (A P : Ω → QuantumChannel D D) (good : Ω → Prop)
    [DecidablePred good] {e δ : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hgood : ∑ ω ∈ Finset.univ.filter good, ENNReal.ofReal (p.prob ω) *
      finiteDiamondNorm ((A ω).map - (P ω).map) ≤ ENNReal.ofReal e)
    (hbad : ∑ ω ∈ Finset.univ.filter (fun x => ¬ good x), ENNReal.ofReal (p.prob ω) ≤
      ENNReal.ofReal δ) :
    ∑ ω, ENNReal.ofReal (p.prob ω) * finiteDiamondNorm ((A ω).map - (P ω).map) ≤
      ENNReal.ofReal (e + 2 * δ) := by
  let E (ω : Ω) :=
    ENNReal.ofReal (p.prob ω) * finiteDiamondNorm ((A ω).map - (P ω).map)
  have hbad' : ∑ ω ∈ Finset.univ.filter (fun x => ¬ good x), E ω ≤
      ENNReal.ofReal (2 * δ) := by
    calc
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun x => ¬ good x),
          ENNReal.ofReal 2 * ENNReal.ofReal (p.prob ω) := by
        exact Finset.sum_le_sum fun ω _ => by
          dsimp only [E]
          rw [mul_comm (ENNReal.ofReal (p.prob ω))]
          exact mul_le_mul (channel_diamond_distance_le_two (A ω) (P ω))
            (le_refl _) bot_le bot_le
      _ = ENNReal.ofReal 2 *
          ∑ ω ∈ Finset.univ.filter (fun x => ¬ good x), ENNReal.ofReal (p.prob ω) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal δ :=
        mul_le_mul (le_refl _) hbad bot_le bot_le
      _ = _ := (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
  change ∑ ω, E ω ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ good E,
    ENNReal.ofReal_add he (by positivity : 0 ≤ 2 * δ)]
  exact add_le_add hgood hbad'

/-- Average a pointwise diamond bound on the good records, charging at most
two on each of the other records. -/
theorem state_sketch_averaged_good_diamond_le {D : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (A P : Ω → QuantumChannel D D) (good : Ω → Prop) [DecidablePred good]
    {e δ : ℝ} (he : 0 ≤ e)
    (hgood : ∀ ω, good ω → finiteDiamondNorm ((A ω).map - (P ω).map) ≤ ENNReal.ofReal e)
    (hbad : ∑ ω ∈ Finset.univ.filter (fun x => ¬ good x), p.prob ω ≤ δ) :
    finiteDiamondNorm ((oracleChannelMean p A).map - (oracleChannelMean p P).map) ≤
      ENNReal.ofReal (e + 2 * δ) := by
  have hdiff : (oracleChannelMean p A).map - (oracleChannelMean p P).map =
      ∑ ω, (p.prob ω : ℂ) • ((A ω).map - (P ω).map) := by
    rw [oracleChannelMean_map, oracleChannelMean_map, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => (smul_sub (p.prob ω : ℂ) (A ω).map (P ω).map).symm
  rw [hdiff]
  refine (finiteDiamondNorm_sum_le _ _).trans ?_
  let penalty (ω : Ω) := if good ω then (0 : ℝ) else 2 * p.prob ω
  have hpenalty (ω : Ω) : 0 ≤ penalty ω := by
    by_cases hω : good ω
    · simp [penalty, hω]
    · simp [penalty, hω, p.nonneg ω]
  have hterm (ω : Ω) :
      finiteDiamondNorm ((p.prob ω : ℂ) • ((A ω).map - (P ω).map)) ≤
        ENNReal.ofReal (e * p.prob ω + penalty ω) := by
    by_cases hω : good ω
    · simpa only [mul_comm (p.prob ω) e, penalty, ite_eq_left hω, add_zero] using
        finiteDiamondNorm_real_smul_le (p.nonneg ω) he (hgood ω hω)
    · refine (finiteDiamondNorm_real_smul_le (p.nonneg ω) (by norm_num)
        (channel_diamond_distance_le_two (A ω) (P ω))).trans ?_
      apply ENNReal.ofReal_le_ofReal
      dsimp only [penalty]
      rw [ite_eq_right hω, mul_comm (p.prob ω) 2]
      exact le_add_of_nonneg_left (mul_nonneg he (p.nonneg ω))
  refine (Finset.sum_le_sum fun ω _ => hterm ω).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
    add_nonneg (mul_nonneg he (p.nonneg ω)) (hpenalty ω))]
  apply ENNReal.ofReal_le_ofReal
  have hp : (∑ ω, penalty ω) =
      ∑ ω ∈ Finset.univ.filter (fun x => ¬ good x), 2 * p.prob ω := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hω : good ω <;> simp [penalty, hω]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, mul_one, hp, ← Finset.mul_sum]
  exact add_le_add (le_refl e) (mul_le_mul_of_nonneg_left hbad (by norm_num : (0 : ℝ) ≤ 2))

/-- Two averaged channel words which agree on successful preprocessing records
differ by at most twice the failure probability in finite diamond norm. -/
theorem state_sketch_averaged_fallback_diamond_le {D : ℕ} {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (A P : Ω → QuantumChannel D D) (good : Ω → Prop) [DecidablePred good]
    (hgood : ∀ ω, good ω → A ω = P ω) {δ : ℝ}
    (hbad : ∑ ω ∈ Finset.univ.filter (fun x => ¬ good x), p.prob ω ≤ δ) :
    finiteDiamondNorm ((oracleChannelMean p A).map - (oracleChannelMean p P).map) ≤
      ENNReal.ofReal (2 * δ) := by
  simpa only [zero_add] using
    (state_sketch_averaged_good_diamond_le p A P good (e := 0) le_rfl
      (fun ω hω => by simp [hgood ω hω]) hbad)

end
end
end QuantumMachineLearning.Papers.MassiveData26
