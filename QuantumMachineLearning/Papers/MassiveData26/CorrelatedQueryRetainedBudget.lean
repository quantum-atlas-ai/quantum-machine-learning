module

public import QuantumMachineLearning.Papers.MassiveData26.CorrelatedQueryConditionalBudget

/-!

# Correlated query errors for retained observations

Every pre-query observation determines the retained observation. The
expected conditional word error then uses the same local budgets.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_mass)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open scoped Classical

noncomputable section
@[expose] public section

private theorem observation_fiber_weighted_fine_mass {Ω G F : Type}
    [Fintype Ω] [Fintype G] [Fintype F]
    (p : FinDist Ω) (fine : Ω → F) (project : F → G) (g : G) (f : F) :
    (observe p (project ∘ fine)).prob g *
        (observe (observationFiberLaw p (project ∘ fine) g) fine).prob f =
      if project f = g then (observe p fine).prob f else 0 := by
  rw [observe_mass (observationFiberLaw p (project ∘ fine) g) fine f, Finset.mul_sum]
  calc
    _ = ∑ ω, if fine ω = f ∧ project f = g then p.prob ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hf : fine ω = f
      · rw [ite_eq_left hf, observation_fiber_weighted_prob]
        simp only [Function.comp_apply, hf, true_and]
      · simp [hf]
    _ = _ := by
      rw [observe_mass p fine f]
      by_cases hg : project f = g <;> simp [hg]

private theorem observation_fiber_fine_of_coarse {Ω G F : Type}
    [Fintype Ω] [Fintype G] [Fintype F]
    (p : FinDist Ω) (fine : Ω → F) (project : F → G) (g : G) (f : F)
    (hg : 0 < (observe p (project ∘ fine)).prob g)
    (hf : 0 < (observe (observationFiberLaw p (project ∘ fine) g) fine).prob f) :
    observationFiberLaw (observationFiberLaw p (project ∘ fine) g) fine f =
        observationFiberLaw p fine f ∧ 0 < (observe p fine).prob f := by
  let pg := observationFiberLaw p (project ∘ fine) g
  let m := (observe p (project ∘ fine)).prob g
  let r := (observe pg fine).prob f
  have hpos : 0 < m * r := mul_pos hg hf
  have hmass := observation_fiber_weighted_fine_mass p fine project g f
  change m * r = _ at hmass
  have hproject : project f = g := by
    by_contra h
    rw [ite_eq_right h] at hmass
    exact hpos.ne' hmass
  rw [ite_eq_left hproject] at hmass
  refine ⟨?_, hmass ▸ hpos⟩
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro ω
  apply mul_left_cancel₀ hpos.ne'
  calc
    (m * r) * (observationFiberLaw pg fine f).prob ω =
        m * (if fine ω = f then pg.prob ω else 0) := by
      rw [mul_assoc, show r * (observationFiberLaw pg fine f).prob ω =
        _ from observation_fiber_weighted_prob pg fine f ω]
    _ = if fine ω = f then p.prob ω else 0 := by
      by_cases hω : fine ω = f
      · simpa only [hω, Function.comp_apply, hproject, ite_true] using
          observation_fiber_weighted_prob p (project ∘ fine) g ω
      · simp [hω]
    _ = (m * r) * (observationFiberLaw p fine f).prob ω := by
      rw [hmass, observation_fiber_weighted_prob]

set_option maxHeartbeats 1000000 in
/-- If each query history determines the retained observation, the sum of
local posterior budgets also bounds the expected diamond error conditioned on
that retained observation. The two ordered words may depend on the record. -/
theorem correlated_query_word_retained_diamond_norm_le
    {D Q : ℕ} {Ω F G : Type} [Fintype Ω] [Fintype F] [Fintype G]
    (p : FinDist Ω) (act ref : Fin Q → Ω → QuantumChannel D D)
    (stat : Fin Q → Ω → F) (retained : Ω → G) (project : Fin Q → F → G)
    (hproject : ∀ q, project q ∘ stat q = retained)
    (pre post : Fin Q → F → QuantumChannel D D) (bound : Fin Q → F → ℝ)
    (hpre : ∀ q ω, pre q (stat q ω) =
      run ((List.ofFn fun j => act j ω).take q.val))
    (hpost : ∀ q ω, post q (stat q ω) =
      run ((List.ofFn fun j => ref j ω).drop q.succ.val))
    (hnonneg : ∀ q f, 0 ≤ bound q f)
    (hbound : ∀ q f, 0 < (observe p (stat q)).prob f →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) f) (act q)).map -
          (oracleChannelMean (observationFiberLaw p (stat q) f) (ref q)).map) ≤
        ENNReal.ofReal (bound q f)) :
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g)
          (fun ω => run (List.ofFn fun q => act q ω))).map -
        (oracleChannelMean (observationFiberLaw p retained g)
          (fun ω => run (List.ofFn fun q => ref q ω))).map) ≤
      ENNReal.ofReal (∑ q, (observe p (stat q)).expect (bound q)) := by
  let pg := observationFiberLaw p retained
  let mass := (observe p retained).prob
  let localBudget (g : G) := ∑ q, (observe (pg g) (stat q)).expect (bound q)
  have hlocal_nonneg (g : G) : 0 ≤ localBudget g := by
    unfold localBudget FinDist.expect
    exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun f _ =>
      mul_nonneg ((observe (pg g) (stat q)).nonneg f) (hnonneg q f)
  have hlocal (g : G) (hg : 0 < mass g) :
      finiteDiamondNorm
        ((oracleChannelMean (pg g) (fun ω => run (List.ofFn fun q => act q ω))).map -
        (oracleChannelMean (pg g) (fun ω => run (List.ofFn fun q => ref q ω))).map) ≤
        ENNReal.ofReal (localBudget g) := by
    apply correlated_query_word_diamond_norm_observed_le (pg g) act ref stat pre post bound
      hpre hpost hnonneg
    intro q f hf
    have hg' : 0 < (observe p (project q ∘ stat q)).prob g := by
      rw [hproject q]; exact hg
    have hp : pg g = observationFiberLaw p (project q ∘ stat q) g := by
      rw [hproject q]
    rw [hp] at hf ⊢
    obtain ⟨hfLaw, hfPos⟩ := observation_fiber_fine_of_coarse p (stat q) (project q) g f hg' hf
    rw [hfLaw]
    exact hbound q f hfPos
  have htotal :
      ∑ g, mass g * localBudget g = ∑ q, (observe p (stat q)).expect (bound q) := by
    simp only [localBudget, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    have ht := observation_fiber_readout_mixture p retained (stat q)
    have he := congrArg (fun law => FinDist.expect law (bound q)) ht
    rw [← he]
    simp only [FinDist.expect, finiteMixtureLaw_prob, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    exact (mul_assoc _ _ _).symm
  rw [← htotal, ENNReal.ofReal_sum_of_nonneg
    (fun g _ => mul_nonneg ((observe p retained).nonneg g) (hlocal_nonneg g))]
  apply Finset.sum_le_sum
  intro g _
  change ENNReal.ofReal (mass g) * _ ≤ _
  by_cases hg : mass g = 0
  · simp [hg]
  · rw [ENNReal.ofReal_mul ((observe p retained).nonneg g)]
    exact mul_le_mul (le_refl _) (hlocal g
      (lt_of_le_of_ne ((observe p retained).nonneg g) (fun h => hg h.symm))) bot_le bot_le

end
end
end QuantumMachineLearning.Papers.MassiveData26
