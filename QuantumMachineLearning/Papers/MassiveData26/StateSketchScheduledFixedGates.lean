module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledHybrid

/-!

# Fixed gates between chronological queries

A circuit can perform fixed operations before, between and after its raw
queries. Each fixed segment may depend on the retained seed and the initial
samples. On a positive-probability history, these segments are constant on the
support of the conditional record law, so they preserve each raw query budget.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open HierarchicalSamples (chronologicalPrefix)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

noncomputable section
@[expose] public section

/-- Each query is followed by its next fixed segment. The first step also
includes the initial segment. -/
def stateSketchFixedQueryStep {D Q : ℕ} (fixed : Fin (Q + 1) → QuantumChannel D D)
    (q : Fin Q) (C : QuantumChannel D D) : QuantumChannel D D :=
  (fixed q.succ).comp (C.comp (if q.val = 0 then fixed 0 else QuantumChannel.id D))

/-- Execute the fixed segments in order with the indicated raw queries. If
there are no queries, only the common initial segment is executed. -/
def stateSketchFixedQueryWord {D Q : ℕ} (fixed : Fin (Q + 1) → QuantumChannel D D)
    (raw : Fin Q → QuantumChannel D D) : QuantumChannel D D :=
  if Q = 0 then fixed 0 else run (List.ofFn fun q => stateSketchFixedQueryStep fixed q (raw q))

/-- Factor the fixed segments out of the error between two channel means. -/
private theorem oracle_mean_sandwich_diamond_le {D : ℕ} {W : Type} [Fintype W]
    (p : FinDist W) (A R P S : W → QuantumChannel D D) (pre post : QuantumChannel D D)
    (hP : ∀ w, p.prob w ≠ 0 → P w = pre)
    (hS : ∀ w, p.prob w ≠ 0 → S w = post) :
    finiteDiamondNorm
      ((oracleChannelMean p (fun w => (S w).comp ((A w).comp (P w)))).map -
        (oracleChannelMean p (fun w => (S w).comp ((R w).comp (P w)))).map) ≤
      finiteDiamondNorm ((oracleChannelMean p A).map - (oracleChannelMean p R).map) := by
  let E := (oracleChannelMean p A).map - (oracleChannelMean p R).map
  have he :
      (oracleChannelMean p (fun w => (S w).comp ((A w).comp (P w)))).map -
        (oracleChannelMean p (fun w => (S w).comp ((R w).comp (P w)))).map =
      post.map.comp (E.comp pre.map) := by
    apply LinearMap.ext
    intro ρ
    dsimp only [E]
    simp only [oracleChannelMean_map, ← Finset.sum_sub_distrib, LinearMap.comp_apply,
      QuantumChannel.comp, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_sum, map_sub, map_smul]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : p.prob w = 0
    · simp [hw]
    · rw [hP w hw, hS w hw]
  rw [he]
  exact (finiteDiamondNorm_channel_comp_le _ post).trans (finiteDiamondNorm_comp_channel_le _ pre)

set_option maxHeartbeats 800000 in
private theorem stateSketch_scheduled_fixed_step_observed {D N Q M base : ℕ} {S Z : Type}
    [Fintype S] [Fintype Z] [DecidableEq S] [DecidableEq Z]
    (hfit : base + Q * M ≤ N) (fallback : Z) (p : FinDist (S × (Fin N → Z)))
    (fixed : S → (Fin base → Z) → Fin (Q + 1) → QuantumChannel D D)
    (actual : S → (Fin base → Z) → Fin Q → (Fin M → Z) → QuantumChannel D D)
    (ideal : S → (Fin base → Z) → Fin Q → QuantumChannel D D)
    (bound : Fin Q → S × (Fin N → Option Z) → ℝ) :
    let hb : base ≤ N := by omega
    let A (q : Fin Q) (w : S × (Fin N → Z)) :=
      actual w.1 (chronologicalPrefix hb w.2) q (stateSketchScheduledWindow hfit q w.2)
    let R (q : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) q
    let F (w : S × (Fin N → Z)) := fixed w.1 (chronologicalPrefix hb w.2)
    let stat := stateSketchScheduledObservation (M := M) (base := base)
      (S := S) (Z := Z) (N := N) (Q := Q)
    (∀ q h, 0 < (observe p (stat q)).prob h →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) h) (A q)).map -
          (oracleChannelMean (observationFiberLaw p (stat q) h) (R q)).map) ≤
        ENNReal.ofReal (bound q h)) →
    ∀ q h, 0 < (observe p (stat q)).prob h →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) h)
          (fun w => stateSketchFixedQueryStep (F w) q (A q w))).map -
        (oracleChannelMean (observationFiberLaw p (stat q) h)
          (fun w => stateSketchFixedQueryStep (F w) q (R q w))).map) ≤
        ENNReal.ofReal (bound q h) := by
  let hb : base ≤ N := by omega
  let A (q : Fin Q) (w : S × (Fin N → Z)) :=
    actual w.1 (chronologicalPrefix hb w.2) q (stateSketchScheduledWindow hfit q w.2)
  let R (q : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) q
  let F (w : S × (Fin N → Z)) := fixed w.1 (chronologicalPrefix hb w.2)
  let stat := stateSketchScheduledObservation (M := M) (base := base)
    (S := S) (Z := Z) (N := N) (Q := Q)
  dsimp only
  intro hbound q h hh
  let law := observationFiberLaw p (stat q) h
  let restore (i : Fin base) := (h.2 (i.castLE hb)).getD fallback
  have hfixed (w : S × (Fin N → Z)) (hw : law.prob w ≠ 0) : F w = fixed h.1 restore := by
    have hwh : stat q w = h := by
      by_contra hne
      have hwgt := observation_fiber_weighted_prob p (stat q) h w
      rw [ite_eq_right hne] at hwgt
      exact (mul_ne_zero hh.ne' hw) hwgt
    have hseed : w.1 = h.1 := congrArg Prod.fst hwh
    have hbase : chronologicalPrefix hb w.2 = restore := by
      funext i
      have hi : i.val < base + q.val * M := by
        have := i.isLt
        omega
      have hcoord := congrFun (congrArg Prod.snd hwh) (i.castLE hb)
      change (if i.val < base + q.val * M then some (w.2 (i.castLE hb)) else none) = _ at hcoord
      rw [ite_eq_left hi] at hcoord
      change w.2 (i.castLE hb) = (h.2 (i.castLE hb)).getD fallback
      rw [← hcoord]
      rfl
    dsimp only [F]
    rw [hseed, hbase]
  let P (w : S × (Fin N → Z)) := if q.val = 0 then F w 0 else QuantumChannel.id D
  let S' (w : S × (Fin N → Z)) := F w q.succ
  let P₀ := if q.val = 0 then fixed h.1 restore 0 else QuantumChannel.id D
  let S₀ := fixed h.1 restore q.succ
  have hn := oracle_mean_sandwich_diamond_le law (A q) (R q) P S' P₀ S₀
    (fun w hw => by dsimp only [P, P₀]; rw [hfixed w hw])
    (fun w hw => by dsimp only [S', S₀]; rw [hfixed w hw])
  exact hn.trans (hbound q h hh)

set_option maxHeartbeats 800000 in
/-- Inserting the fixed circuit segments into the scheduled raw-query word
keeps the same expected conditional diamond-error budget. -/
theorem stateSketch_scheduled_fixed_word_diamond_le {D N Q M base : ℕ} {S Z : Type}
    [Fintype S] [Fintype Z] [DecidableEq S] [DecidableEq Z]
    (hfit : base + Q * M ≤ N) (fallback : Z) (p : FinDist (S × (Fin N → Z)))
    (fixed : S → (Fin base → Z) → Fin (Q + 1) → QuantumChannel D D)
    (actual : S → (Fin base → Z) → Fin Q → (Fin M → Z) → QuantumChannel D D)
    (ideal : S → (Fin base → Z) → Fin Q → QuantumChannel D D)
    (bound : Fin Q → S × (Fin N → Option Z) → ℝ) (hnonneg : ∀ q h, 0 ≤ bound q h) :
    let hb : base ≤ N := by omega
    let A (q : Fin Q) (w : S × (Fin N → Z)) :=
      actual w.1 (chronologicalPrefix hb w.2) q (stateSketchScheduledWindow hfit q w.2)
    let R (q : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) q
    let F (w : S × (Fin N → Z)) := fixed w.1 (chronologicalPrefix hb w.2)
    let stat := stateSketchScheduledObservation (M := M) (base := base)
      (S := S) (Z := Z) (N := N) (Q := Q)
    (∀ q h, 0 < (observe p (stat q)).prob h →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) h) (A q)).map -
          (oracleChannelMean (observationFiberLaw p (stat q) h) (R q)).map) ≤
        ENNReal.ofReal (bound q h)) →
    finiteDiamondNorm
      ((oracleChannelMean p (fun w => stateSketchFixedQueryWord (F w) (fun q => A q w))).map -
        (oracleChannelMean p (fun w => stateSketchFixedQueryWord (F w) (fun q => R q w))).map) ≤
      ENNReal.ofReal (∑ q, (observe p (stat q)).expect (bound q)) := by
  dsimp only
  intro hbound
  by_cases hQ : Q = 0
  · simp [stateSketchFixedQueryWord, hQ]
  simp only [stateSketchFixedQueryWord, ite_eq_right hQ]
  apply stateSketch_scheduled_word_diamond_le hfit fallback p
    (fun s b q window => stateSketchFixedQueryStep (fixed s b) q (actual s b q window))
    (fun s b q => stateSketchFixedQueryStep (fixed s b) q (ideal s b q)) bound hnonneg
  exact stateSketch_scheduled_fixed_step_observed hfit fallback p fixed actual ideal bound hbound


set_option maxHeartbeats 800000 in
/-- Inserting the fixed segments also preserves the expected conditional
error given the initial preprocessing record. -/
theorem stateSketch_scheduled_fixed_word_retained_diamond_le {D N Q M base : ℕ} {S Z : Type}
    [Fintype S] [Fintype Z] [DecidableEq S] [DecidableEq Z]
    (hfit : base + Q * M ≤ N) (fallback : Z) (p : FinDist (S × (Fin N → Z)))
    (fixed : S → (Fin base → Z) → Fin (Q + 1) → QuantumChannel D D)
    (actual : S → (Fin base → Z) → Fin Q → (Fin M → Z) → QuantumChannel D D)
    (ideal : S → (Fin base → Z) → Fin Q → QuantumChannel D D)
    (bound : Fin Q → S × (Fin N → Option Z) → ℝ) (hnonneg : ∀ q h, 0 ≤ bound q h) :
    let hb : base ≤ N := by omega
    let A (q : Fin Q) (w : S × (Fin N → Z)) :=
      actual w.1 (chronologicalPrefix hb w.2) q (stateSketchScheduledWindow hfit q w.2)
    let R (q : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) q
    let F (w : S × (Fin N → Z)) := fixed w.1 (chronologicalPrefix hb w.2)
    let stat := stateSketchScheduledObservation (M := M) (base := base)
      (S := S) (Z := Z) (N := N) (Q := Q)
    (∀ q h, 0 < (observe p (stat q)).prob h →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) h) (A q)).map -
          (oracleChannelMean (observationFiberLaw p (stat q) h) (R q)).map) ≤
        ENNReal.ofReal (bound q h)) →
    let retained := stateSketchRetainedObservation (S := S) (Z := Z) hb
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g)
          (fun w => stateSketchFixedQueryWord (F w) (fun q => A q w))).map -
        (oracleChannelMean (observationFiberLaw p retained g)
          (fun w => stateSketchFixedQueryWord (F w) (fun q => R q w))).map) ≤
      ENNReal.ofReal (∑ q, (observe p (stat q)).expect (bound q)) := by
  dsimp only
  intro hbound
  by_cases hQ : Q = 0
  · simp [stateSketchFixedQueryWord, hQ]
  simp only [stateSketchFixedQueryWord, ite_eq_right hQ]
  apply stateSketch_scheduled_word_retained_diamond_le hfit fallback p
    (fun s b q win => stateSketchFixedQueryStep (fixed s b) q (actual s b q win))
    (fun s b q => stateSketchFixedQueryStep (fixed s b) q (ideal s b q)) bound hnonneg
  exact stateSketch_scheduled_fixed_step_observed hfit fallback p fixed actual ideal bound hbound

end
end
end QuantumMachineLearning.Papers.MassiveData26
