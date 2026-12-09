module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFailureBudget

/-!

# Retained-record diamond budget for exact preparation
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open scoped Classical

noncomputable section
@[expose] public section

/-- Changing the channel on records outside a positive-mass fiber does not
change its conditional channel mean. -/
theorem stateSketch_observation_fiber_mean_congr {D : ℕ} {Ω G : Type}
    [Fintype Ω] [Fintype G] (p : FinDist Ω) (read : Ω → G) (g : G)
    (hg : 0 < (observe p read).prob g) (A R : Ω → QuantumChannel D D)
    (h : ∀ ω, read ω = g → (A ω).map = (R ω).map) :
    (oracleChannelMean (observationFiberLaw p read g) A).map =
      (oracleChannelMean (observationFiberLaw p read g) R).map := by
  rw [oracleChannelMean_map, oracleChannelMean_map]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : read ω = g
  · rw [h ω hω]
  · have hmass := observation_fiber_weighted_prob p read g ω
    rw [ite_eq_right hω] at hmass
    have hz := (mul_eq_zero.mp hmass).resolve_left hg.ne'
    simp [hz]

/-- A failure test that depends only on an observed record has the same mass
whether evaluated on the record or after pulling it back to the full law. -/
theorem stateSketch_observation_failure_mass {Ω G : Type}
    [Fintype Ω] [Fintype G] (p : FinDist Ω) (read : Ω → G) (failure : G → Prop)
    [DecidablePred failure] [DecidablePred (failure ∘ read)] :
    eventMass (observe p read) failure = eventMass p (failure ∘ read) := by
  let f (g : G) : ℝ := if failure g then 1 else 0
  calc
    eventMass (observe p read) failure = (observe p read).expect f := by
      simp only [eventMass, Finset.sum_filter, FinDist.expect, f, mul_ite, mul_one, mul_zero]
    _ = p.expect (fun ω => f (read ω)) := observe_expect p read f
    _ = eventMass p (failure ∘ read) := by
      simp only [eventMass, Finset.sum_filter, FinDist.expect]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : failure (read ω) <;> simp [f, Function.comp_apply, h]

/-- Combine the averaged sampling error and the good-record deterministic
error, charging at most two for each failed record. -/
theorem stateSketch_retained_exact_channel_budget {D : ℕ} {G : Type} [Fintype G]
    (p : FinDist G) (A R P : G → QuantumChannel D D) (good : G → Prop) [DecidablePred good]
    {sampling deterministic δ : ℝ} (hs : 0 ≤ sampling) (hd : 0 ≤ deterministic) (hδ : 0 ≤ δ)
    (hSampling : ∑ g ∈ Finset.univ.filter good, ENNReal.ofReal (p.prob g) *
      finiteDiamondNorm ((A g).map - (R g).map) ≤ ENNReal.ofReal sampling)
    (hDeterministic : ∀ g, good g → 0 < p.prob g →
      finiteDiamondNorm ((R g).map - (P g).map) ≤ ENNReal.ofReal deterministic)
    (hBad : ∑ g ∈ Finset.univ.filter (fun g => ¬ good g), ENNReal.ofReal (p.prob g) ≤
      ENNReal.ofReal δ) :
    ∑ g, ENNReal.ofReal (p.prob g) * finiteDiamondNorm ((A g).map - (P g).map) ≤
      ENNReal.ofReal (sampling + deterministic + 2 * δ) := by
  refine state_sketch_failure_budget p A P good (add_nonneg hs hd) hδ ?_ hBad
  let mass (g : G) := ENNReal.ofReal (p.prob g)
  let dr (g : G) := finiteDiamondNorm ((A g).map - (R g).map)
  let dp (g : G) := finiteDiamondNorm ((R g).map - (P g).map)
  have htriangle (g : G) :
      finiteDiamondNorm ((A g).map - (P g).map) ≤ dr g + dp g := by
    simpa only [dr, dp, sub_add_sub_cancel] using
      (finiteDiamondNorm_algebra D D D ((A g).map - (R g).map)
        ((R g).map - (P g).map) 0).1
  have hmass : ∑ g ∈ Finset.univ.filter good, mass g ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => bot_le)).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => p.nonneg g), p.sum_one, ENNReal.ofReal_one]
  have hterm (g : G) (hg : g ∈ Finset.univ.filter good) :
      mass g * dp g ≤ mass g * ENNReal.ofReal deterministic := by
    by_cases hz : p.prob g = 0
    · simp [mass, hz]
    · exact mul_le_mul (le_refl _) (hDeterministic g (Finset.mem_filter.mp hg).2
        (lt_of_le_of_ne (p.nonneg g) (fun h => hz h.symm))) bot_le bot_le
  calc
    _ ≤ ∑ g ∈ Finset.univ.filter good, mass g * (dr g + dp g) :=
      Finset.sum_le_sum fun g _ => mul_le_mul (le_refl _) (htriangle g) bot_le bot_le
    _ = (∑ g ∈ Finset.univ.filter good, mass g * dr g) +
        ∑ g ∈ Finset.univ.filter good, mass g * dp g := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal sampling + ENNReal.ofReal deterministic := by
      apply add_le_add hSampling
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      exact (mul_le_mul hmass (le_refl _) bot_le bot_le).trans_eq (one_mul _)
    _ = _ := (ENNReal.ofReal_add hs hd).symm

end
end
end QuantumMachineLearning.Papers.MassiveData26
