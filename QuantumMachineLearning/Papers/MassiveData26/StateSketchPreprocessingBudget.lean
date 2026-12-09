module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFailureBudget
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNorm
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFlatten
public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalStreamSeparation

/-!

# Failure probability of the actual chronological preprocessing prefix

Zhao et al., arXiv:2604.07639v2, use the initial samples to estimate
the squared norm and charge unsuccessful preprocessing in equation (386).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open HierarchicalSamples (chronologicalPrefix)
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono eventMass_or_le)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe_expect)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private theorem eventMass_eq_indicator_expect {Z : Type} [Fintype Z]
    (p : FinDist Z) (E : Z → Prop) [DecidablePred E] :
    eventMass p E = p.expect (fun z => if E z then 1 else 0) := by
  rw [eventMass, Finset.sum_filter, FinDist.expect]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : E z <;> simp [h]

private theorem independentPair_expect_right {S Z : Type} [Fintype S] [Fintype Z]
    (seed : FinDist S) (p : FinDist Z) (f : Z → ℝ) :
    (seed.independentPair p).expect (fun sw => f sw.2) = p.expect f := by
  simp only [FinDist.expect, Fintype.sum_prod_type, FinDist.independentPair, mul_assoc,
    ← Finset.mul_sum, ← Finset.sum_mul, seed.sum_one, one_mul]

/-- The initial chronological prefix misses the normalization window with
probability at most four times the repetition number times the dimension
divided by the prefix length. An independent seed leaves that event's mass unchanged. -/
theorem HierarchicalSamples.stateSketch_preprocessing_failure_mass
    {A S : Type} {n base cycles : ℕ} [Fintype A] [Fintype S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (seed : FinDist S) (i₀ : Fin scales.prod)
    (hbase : base ≤ cycles * scales.prod) (hpos : 0 < base)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2) :
    let s := ∑ j, b j ^ 2
    let B := stateSketchSquaredNormEstimate b (M := base)
    eventMass (seed.independentPair (H.chronologicalStreamLaw cycles))
      (fun sw => ¬ (s / 2 ≤ B (chronologicalPrefix hbase sw.2) ∧
        B (chronologicalPrefix hbase sw.2) ≤ 3 * s / 2)) ≤
      4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base := by
  let s := ∑ j, b j ^ 2
  let B := stateSketchSquaredNormEstimate b (M := base)
  let bad (r : Fin base → Fin (2 ^ n)) := ¬ (s / 2 ≤ B r ∧ B r ≤ 3 * s / 2)
  let select : Fin base ↪ Fin cycles × Fin scales.prod :=
    ⟨fun j => (finProdFinEquiv (m := cycles) (n := scales.prod)).symm (j.castLE hbase),
      fun _ _ h => Fin.ext (congrArg (fun i : Fin (cycles * scales.prod) => i.val)
        ((finProdFinEquiv (m := cycles) (n := scales.prod)).symm.injective h))⟩
  have hbad : eventMass (H.windowLaw select) bad ≤
      4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base := by
    refine (eventMass_mono _ bad (fun r => s / 2 ≤ |B r - s|) ?_).trans
      (state_sketch_hierarchical_norm_tail H i₀ select hpos hmarginal b hb)
    intro r hr
    change ¬ (s / 2 ≤ B r ∧ B r ≤ 3 * s / 2) at hr
    rw [not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · exact (show s / 2 ≤ -(B r - s) by linarith).trans (neg_le_abs _)
    · exact (show s / 2 ≤ B r - s by linarith).trans (le_abs_self _)
  change eventMass (seed.independentPair (H.chronologicalStreamLaw cycles))
    (fun sw => bad (chronologicalPrefix hbase sw.2)) ≤ _
  convert hbad using 1
  rw [eventMass_eq_indicator_expect, eventMass_eq_indicator_expect,
    independentPair_expect_right seed (H.chronologicalStreamLaw cycles)
      (fun w => if bad (chronologicalPrefix hbase w) then 1 else 0),
    chronologicalStreamLaw, windowLaw, windowLaw,
    observe_expect, observe_expect]
  rfl

/-- The seed flattening test and the norm-estimate test are evaluated on
the actual joint law. The probability that either fails is at most the sum
of their respective failure budgets. -/
theorem HierarchicalSamples.stateSketch_joint_preprocessing_failure_mass
    {A S : Type} {n base cycles : ℕ} [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (i₀ : Fin scales.prod) (hbase : base ≤ cycles * scales.prod) (hpos : 0 < base)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2) (hn : 0 < n)
    (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (X : S → SignCube (Fin (2 ^ n)))
    (hX : KWiseIndependent X (2 * ⌊Real.logb 2 ((2 : ℝ) ^ n / δ)⌋₊)) :
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let s := ∑ j, b j ^ 2
    let L := Real.logb 2 ((2 : ℝ) ^ n / δ)
    let B := stateSketchSquaredNormEstimate b (M := base)
    eventMass p (fun sw => ¬ ((∀ i, |stateSketchSignedHadamard n b (X sw.1) i| ≤
        Real.sqrt (2 * L * (s / (2 : ℝ) ^ n))) ∧
      (s / 2 ≤ B (chronologicalPrefix hbase sw.2) ∧
        B (chronologicalPrefix hbase sw.2) ≤ 3 * s / 2))) ≤
      δ + 4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base := by
  let seed := uniformLaw S
  let law := H.chronologicalStreamLaw cycles
  let L := Real.logb 2 ((2 : ℝ) ^ n / δ)
  let threshold := Real.sqrt (2 * L * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n))
  let failure (x : S) := ∃ i, threshold < |stateSketchSignedHadamard n b (X x) i|
  have hseed : eventMass (seed.independentPair law) (fun sw => failure sw.1) ≤ δ := by
    rw [eventMass_eq_indicator_expect]
    have hmean (f : S → ℝ) :
        (seed.independentPair law).expect (fun sw => f sw.1) = uniformMean f := by
      simp only [FinDist.expect, Fintype.sum_prod_type, FinDist.independentPair]
      calc
        _ = ∑ x, seed.prob x * f x * (∑ w, law.prob w) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          ring
        _ = _ := by
          simp only [law.sum_one, mul_one, seed, uniformLaw, uniformMean,
            ← Finset.mul_sum, div_eq_mul_inv]
          exact mul_comm _ _
    rw [hmean (fun x => if failure x then 1 else 0)]
    exact state_sketch_log_flatten n hn δ hδ hδ₁ X hX b
  let badNorm (sw : S × (Fin (cycles * scales.prod) → Fin (2 ^ n))) :=
    let s := ∑ j, b j ^ 2
    let est := stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
    ¬ (s / 2 ≤ est ∧ est ≤ 3 * s / 2)
  have hnorm := H.stateSketch_preprocessing_failure_mass seed i₀ hbase hpos hmarginal b hb
  have htotal := (eventMass_or_le (seed.independentPair law) (fun sw => failure sw.1) badNorm).trans
    (add_le_add hseed hnorm)
  simpa only [failure, badNorm, threshold, L, not_and_or, not_forall, not_le] using htotal

/-- Changing the fallback channel on failed chronological preprocessing records
costs at most twice the bound for the failure probability. -/
theorem HierarchicalSamples.stateSketch_preprocessing_fallback_diamond_le
    {A S : Type} {n base cycles D : ℕ} [Fintype A] [Fintype S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (seed : FinDist S) (i₀ : Fin scales.prod)
    (hbase : base ≤ cycles * scales.prod) (hpos : 0 < base)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (actual ref : S × (Fin (cycles * scales.prod) → Fin (2 ^ n)) → QuantumChannel D D)
    (hgood : ∀ sw,
      let s := ∑ j, b j ^ 2
      let est := stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
      s / 2 ≤ est ∧ est ≤ 3 * s / 2 → actual sw = ref sw) :
    let p := seed.independentPair (H.chronologicalStreamLaw cycles)
    finiteDiamondNorm ((oracleChannelMean p actual).map - (oracleChannelMean p ref).map) ≤
      ENNReal.ofReal (8 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base) := by
  have h := H.stateSketch_preprocessing_failure_mass seed i₀ hbase hpos hmarginal b hb
  convert state_sketch_averaged_fallback_diamond_le _ actual ref
    (fun sw => let s := ∑ j, b j ^ 2
               let est := stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
               s / 2 ≤ est ∧ est ≤ 3 * s / 2)
    hgood h using 1
  congr 1
  ring

/-- Add the sampled-phase error to the cost of changing the fallback.
The reference with the common fallback only has to agree with the final
reference when the squared-norm estimate is in its normalization window. -/
theorem HierarchicalSamples.stateSketch_preprocessing_total_diamond_le
    {A S : Type} {n base cycles D : ℕ} [Fintype A] [Fintype S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (seed : FinDist S) (i₀ : Fin scales.prod)
    (hbase : base ≤ cycles * scales.prod) (hpos : 0 < base)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (actual common ref : S × (Fin (cycles * scales.prod) → Fin (2 ^ n)) → QuantumChannel D D)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hphase :
      let p := seed.independentPair (H.chronologicalStreamLaw cycles)
      finiteDiamondNorm ((oracleChannelMean p actual).map - (oracleChannelMean p common).map) ≤
        ENNReal.ofReal ε)
    (hgood : ∀ sw,
      let s := ∑ j, b j ^ 2
      let est := stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
      s / 2 ≤ est ∧ est ≤ 3 * s / 2 → common sw = ref sw) :
    let p := seed.independentPair (H.chronologicalStreamLaw cycles)
    finiteDiamondNorm ((oracleChannelMean p actual).map - (oracleChannelMean p ref).map) ≤
      ENNReal.ofReal (ε + 8 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base) := by
  let p := seed.independentPair (H.chronologicalStreamLaw cycles)
  let Amap := (oracleChannelMean p actual).map
  let Cmap := (oracleChannelMean p common).map
  let Rmap := (oracleChannelMean p ref).map
  have hR := H.repetition_number_nonneg i₀
  have hfall := H.stateSketch_preprocessing_fallback_diamond_le seed i₀ hbase hpos
    hmarginal b hb common ref hgood
  change finiteDiamondNorm (Amap - Rmap) ≤ _
  calc
    _ = finiteDiamondNorm ((Amap - Cmap) + (Cmap - Rmap)) := by rw [sub_add_sub_cancel]
    _ ≤ finiteDiamondNorm (Amap - Cmap) + finiteDiamondNorm (Cmap - Rmap) :=
      (finiteDiamondNorm_algebra _ _ _ _ _ Rmap).1
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (8 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base) :=
      add_le_add hphase hfall
    _ = _ := (ENNReal.ofReal_add hε (by positivity)).symm

end
end
end QuantumMachineLearning.Papers.MassiveData26
