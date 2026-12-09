module

public import QuantumMachineLearning.QuantumParameterGeneration.ClassicalSim
public import QuantumMachineLearning.QuantumParameterGeneration.ExplicitLaw
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.EmpiricalL1Concentration
/-!
# Consuming the upstream empirical L1 concentration theorem

The coordinate-sensitivity and McDiarmid proofs belong to the pinned Dev/Frozen
libraries. This module only identifies their statistic, product masses and
expectation with the original QPG record model. The original second-moment,
anti-concentration and execution-cost contracts remain separate results.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.QuantumParameterGeneration.UpstreamConcentration

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {M T : ℕ}

/-- The upstream empirical histogram is the original record count divided by
the actual number of samples, including its total zero-sample definition. -/
theorem histogram_eq_count (ω : Fin T → Fin M) (i : Fin M) :
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.histogram ω i =
      (countAt M T ω i : ℝ) / (T : ℝ) := by
  unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.histogram
    FinDist.avg
  rw [countAt_eq_sum]

/-- The already-proved upstream concentration bound applies to the original
QPG statistic and the actual iid law; its center is computed, not supplied. -/
theorem law_l1_tail (p : FinDist (Fin M)) (hT : 0 < T) (u : ℝ) (hu : 0 < u) :
    let X : (Fin T → Fin M) → ℝ :=
      fun ω => ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - p.prob i|
    let μ := ExplicitLaw.expLaw p.prob X
    (∑ ω ∈ Finset.univ.filter (fun ω => μ + u ≤ X ω),
      ExplicitLaw.lawProd p.prob ω) ≤ Real.exp (-u ^ 2 * (T : ℝ) / 2) ∧
    (∑ ω ∈ Finset.univ.filter (fun ω => u ≤ |X ω - μ|),
      ExplicitLaw.lawProd p.prob ω) ≤ 2 * Real.exp (-u ^ 2 * (T : ℝ) / 2) := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.tail
    T hT (fun _ => p) p.prob u hu
  simpa only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.deviation,
    histogram_eq_count, FinDist.expect, independentSampleLaw,
    ExplicitLaw.expLaw, ExplicitLaw.lawProd] using! h

/-- For uniform records, the upstream product-law event mass is exactly the
original PMF-based record probability; no change of sampling model is made. -/
theorem uniform_l1_tail [NeZero M] (hT : 0 < T) (u : ℝ) (hu : 0 < u) :
    let X : (Fin T → Fin M) → ℝ :=
      fun ω => ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - 1 / (M : ℝ)|
    (recordProb M T {ω | expRecord M T X + u ≤ X ω}
      ≤ Real.exp (-u ^ 2 * (T : ℝ) / 2)) ∧
    (recordProb M T {ω | u ≤ |X ω - expRecord M T X|}
      ≤ 2 * Real.exp (-u ^ 2 * (T : ℝ) / 2)) := by
  classical
  let p : FinDist (Fin M) := {
    prob := fun _ => 1 / (M : ℝ)
    nonneg := fun _ => by positivity
    sum_one := by simp [NeZero.ne M] }
  have hm (ω : Fin T → Fin M) :
      ExplicitLaw.lawProd p.prob ω = 1 / (M : ℝ) ^ T := by
    simp [ExplicitLaw.lawProd, p]
  have he (X : (Fin T → Fin M) → ℝ) :
      ExplicitLaw.expLaw p.prob X = expRecord M T X := by
    simp only [ExplicitLaw.expLaw, hm, expRecord, one_div_mul_eq_div, Finset.sum_div]
  have hp (E : (Fin T → Fin M) → Prop) :
      (∑ ω ∈ Finset.univ.filter E, ExplicitLaw.lawProd p.prob ω) =
        recordProb M T {ω | E ω} := by
    have hs : {ω | E ω} = (↑(Finset.univ.filter E) : Set (Fin T → Fin M)) := by
      ext ω
      simp
    rw [hs, recordProb_eq_card_finset]
    simp [hm, div_eq_mul_inv]
  have h := law_l1_tail p hT u hu
  dsimp only at h ⊢
  simpa only [he, hp] using! h

/-- The original mean bound moves the already-proved upstream upper tail to
the original QPG scale, without an alphabet-cardinality prefactor. -/
theorem uniform_l1_above_sqrt [NeZero M] [NeZero T] (u : ℝ) (hu : 0 < u) :
    recordProb M T {ω | Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) + u ≤
      ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - 1 / (M : ℝ)|} ≤
      Real.exp (-u ^ 2 * (T : ℝ) / 2) := by
  have h := (uniform_l1_tail (M := M) (NeZero.pos T) u hu).1
  refine (recordProb_mono (fun ω hω => ?_)).trans h
  have hm := exp_l1_le M T
  change Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) + u ≤ _ at hω
  change expRecord M T (fun f => ∑ i, |(countAt M T f i : ℝ) / (T : ℝ) -
    1 / (M : ℝ)|) + u ≤ _
  linarith

/-- A logarithmic failure-budget condition controls the actual uniform record
event; the old second-moment budget remains a distinct valid sufficient bound. -/
theorem uniform_l1_log_risk [NeZero M] [NeZero T] (u δ : ℝ)
    (hu : 0 < u) (hδ : 0 < δ)
    (hbudget : 2 * Real.log (1 / δ) / u ^ 2 ≤ (T : ℝ)) :
    recordProb M T {ω | Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) + u ≤
      ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - 1 / (M : ℝ)|} ≤ δ := by
  refine (uniform_l1_above_sqrt u hu).trans ?_
  have hm := (div_le_iff₀ (pow_pos hu 2)).mp hbudget
  rw [one_div, Real.log_inv] at hm
  have he : -u ^ 2 * (T : ℝ) / 2 ≤ Real.log δ := by nlinarith
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hδ)

/-- The original empirical-frequency failure event admits the explicit
logarithmic budget once both its mean and its centered tail are funded. -/
theorem uniform_l1_accuracy_budget [NeZero M] [NeZero T] (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hmean : 4 * ((M - 1 : ℕ) : ℝ) / ε ^ 2 ≤ (T : ℝ))
    (htail : 8 * Real.log (1 / δ) / ε ^ 2 ≤ (T : ℝ)) :
    recordProb M T {ω | ε <
      ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - 1 / (M : ℝ)|} ≤ δ := by
  have hT : 0 < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hm : Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ ε / 2 := by
    have hb := (div_le_iff₀ (pow_pos hε 2)).mp hmean
    have hs : ((M - 1 : ℕ) : ℝ) / (T : ℝ) ≤ (ε / 2) ^ 2 := by
      rw [div_le_iff₀ hT]
      nlinarith
    exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by positivity))
  have hb : 2 * Real.log (1 / δ) / (ε / 2) ^ 2 ≤ (T : ℝ) := by
    convert htail using 1
    ring
  refine (recordProb_mono (fun ω hω => ?_)).trans
    (uniform_l1_log_risk (ε / 2) δ (by positivity) hδ hb)
  have he : ε < ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - 1 / (M : ℝ)| := hω
  change Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) + ε / 2 ≤ _
  linarith

end Qatlib.QuantumParameterGeneration.UpstreamConcentration
