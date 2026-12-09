module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledFixedGates
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledPhaseFiber
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchInteractionScale
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFailureBudget
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchDiamondRegister

/-!

# Aggregate sampled error of scheduled controlled phase calls

The fixed sequence of forward and inverse controlled phases uses consecutive
windows from one stream. A failed norm estimate uses the same identity
fallback in the actual and reference phase calls. The scheduled hybrid
takes the expectation of the actual conditional diamond error and adds the
D.25 budget over the windows.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open HierarchicalSamples (chronologicalPrefix chronologicalWindow)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments

noncomputable section
@[expose] public section

/-- A constant channel is unchanged by averaging over a normalized finite law. -/
private theorem oracleChannelMean_constant_map {D : ℕ} {W : Type} [Fintype W]
    (p : FinDist W) (C : QuantumChannel D D) : (oracleChannelMean p (fun _ => C)).map = C.map := by
  rw [oracleChannelMean_map, ← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_one]
  simp

/-- The uniform seed law is the seed averaging operation in D.25. -/
private theorem stateSketch_uniformLaw_expect {S : Type} [Fintype S] [Nonempty S]
    (f : S → ℝ) : (uniformLaw S).expect f = uniformMean f := by
  simp only [FinDist.expect, uniformLaw, uniformMean, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_comm _ _

/-- The common fallback contributes zero error, and the other branch has
the actual controlled phase error. -/
private theorem controlled_phase_error_with_fallback {n M : ℕ}
    (p : FinDist (Fin M → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (time : ℝ) (good : Prop) [Decidable good] :
    finiteDiamondNorm
      ((oracleChannelMean p (fun w => if good then stateSketchSampledControlledChannel b x time w
        else QuantumChannel.id (2 * 2 ^ n))).map -
        (if good then stateSketchReferenceControlledChannel b x time
          else QuantumChannel.id (2 * 2 ^ n)).map) =
      if good then stateSketchControlledPhaseError n p b x time else 0 := by
  by_cases hg : good
  · simpa only [ite_eq_left hg] using stateSketch_sampled_controlled_channel_error p b x time
  · simp only [ite_eq_right hg, oracleChannelMean_constant_map, sub_self, finiteDiamondNorm_zero]

set_option maxHeartbeats 550000 in
private theorem stateSketch_scheduled_controlled_phase_budget_core
    {A S : Type} {n k Q M base cycles D : ℕ}
    [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : base + Q * M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (sign : Fin Q → ℝ) (hsign : ∀ q, (sign q) ^ 2 = 1)
    (embed : QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n) → QuantumChannel D D)
    (hembed : ∀ {W : Type} [Fintype W] (p : FinDist W) (A R : W → QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n))
      {δ : ℝ}, 0 ≤ δ →
      finiteDiamondNorm ((oracleChannelMean p A).map - (oracleChannelMean p R).map) ≤ ENNReal.ofReal δ →
      finiteDiamondNorm ((oracleChannelMean p (fun w => embed (A w))).map -
        (oracleChannelMean p (fun w => embed (R w))).map) ≤ ENNReal.ofReal δ)
    (fixed : S → (Fin base → Fin (2 ^ n)) → Fin (Q + 1) → QuantumChannel D D) :
    let N := cycles * scales.prod
    let hbase : base ≤ N := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B := stateSketchSquaredNormEstimate b (M := base)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good (r : Fin base → Fin (2 ^ n)) := normSq / 2 ≤ B r ∧ B r ≤ 3 * normSq / 2
    let time q r := sign q * stateSketchInteractionTime n (B r) ell
    let actual s r q w := if good r then stateSketchSampledControlledChannel (M := M) b (X s) (time q r) w
      else QuantumChannel.id (2 * 2 ^ n)
    let ideal s r q := if good r then stateSketchReferenceControlledChannel b (X s) (time q r)
      else QuantumChannel.id (2 * 2 ^ n)
    let F (sw : S × (Fin N → Fin (2 ^ n))) := fixed sw.1 (chronologicalPrefix hbase sw.2)
    let A (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      embed (actual sw.1 (chronologicalPrefix hbase sw.2) q (stateSketchScheduledWindow hfit q sw.2))
    let R (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      embed (ideal sw.1 (chronologicalPrefix hbase sw.2) q)
    let retained := stateSketchRetainedObservation (S := S) (Z := Fin (2 ^ n)) hbase
    finiteDiamondNorm
      ((oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => A q sw))).map -
        (oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => R q sw))).map) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) ∧
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g)
          (fun sw => stateSketchFixedQueryWord (F sw) (fun q => A q sw))).map -
        (oracleChannelMean (observationFiberLaw p retained g)
          (fun sw => stateSketchFixedQueryWord (F sw) (fun q => R q sw))).map) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) := by
  classical
  let Z := Fin (2 ^ n)
  let N := cycles * scales.prod
  let hbase : base ≤ N := by dsimp only [N]; omega
  let p := H.chronologicalStreamLaw cycles
  let seed := uniformLaw S
  let joint := seed.independentPair p
  let B := stateSketchSquaredNormEstimate b (M := base)
  let normSq : ℝ := ∑ j, b j ^ 2
  let good (r : Fin base → Z) := normSq / 2 ≤ B r ∧ B r ≤ 3 * normSq / 2
  let time q r := sign q * stateSketchInteractionTime n (B r) ell
  let actual s r q w := if good r then stateSketchSampledControlledChannel (M := M) b (X s) (time q r) w
    else QuantumChannel.id (2 * 2 ^ n)
  let ideal s r q := if good r then stateSketchReferenceControlledChannel b (X s) (time q r)
    else QuantumChannel.id (2 * 2 ^ n)
  let smallActual (q : Fin Q) (sw : S × (Fin N → Z)) :=
    actual sw.1 (chronologicalPrefix hbase sw.2) q (stateSketchScheduledWindow hfit q sw.2)
  let smallIdeal (q : Fin Q) (sw : S × (Fin N → Z)) := ideal sw.1 (chronologicalPrefix hbase sw.2) q
  let A (q : Fin Q) (sw : S × (Fin N → Z)) := embed (smallActual q sw)
  let R (q : Fin Q) (sw : S × (Fin N → Z)) := embed (smallIdeal q sw)
  let stat := stateSketchScheduledObservation (M := M) (base := base)
    (S := S) (Z := Z) (N := N) (Q := Q)
  let err q h := finiteDiamondNorm
    ((oracleChannelMean (observationFiberLaw joint (stat q) h) (smallActual q)).map -
      (oracleChannelMean (observationFiberLaw joint (stat q) h) (smallIdeal q)).map)
  have hlocal (q : Fin Q) (h : S × (Fin N → Option Z)) :
      0 < (observe joint (stat q)).prob h → finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw joint (stat q) h) (A q)).map -
          (oracleChannelMean (observationFiberLaw joint (stat q) h) (R q)).map) ≤
            ENNReal.ofReal (err q h).toReal := by
    intro _
    have hcap : err q h ≤ ENNReal.ofReal 2 :=
      channel_diamond_distance_le_two
        (oracleChannelMean (observationFiberLaw joint (stat q) h) (smallActual q))
        (oracleChannelMean (observationFiberLaw joint (stat q) h) (smallIdeal q))
    apply hembed _ (smallActual q) (smallIdeal q) ENNReal.toReal_nonneg
    change err q h ≤ ENNReal.ofReal (err q h).toReal
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcap)]
  have hword := stateSketch_scheduled_fixed_word_diamond_le hfit (0 : Z) joint fixed
    (fun s r q w => embed (actual s r q w)) (fun s r q => embed (ideal s r q))
    (fun q h => (err q h).toReal) (fun _ _ => ENNReal.toReal_nonneg) hlocal
  have hret := stateSketch_scheduled_fixed_word_retained_diamond_le hfit (0 : Z) joint fixed
    (fun s r q w => embed (actual s r q w)) (fun s r q => embed (ideal s r q))
    (fun q h => (err q h).toReal) (fun _ _ => ENNReal.toReal_nonneg) hlocal
  have hone (q : Fin Q) : (observe joint (stat q)).expect (fun h => (err q h).toReal) ≤ ε := by
    let start := base + q.val * M
    have hstartM : start + M ≤ N := by
      have h := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.isLt)
      rw [Nat.succ_mul] at h
      dsimp only [start, N]
      omega
    let hp : start ≤ N := (Nat.le_add_right start M).trans hstartM
    let hprefix : base ≤ start := Nat.le_add_right _ _
    let hb0 : 0 + base ≤ start := by simpa only [Nat.zero_add] using hprefix
    let read := chronologicalPrefix (Z := Z) hp
    let init := chronologicalPrefix (Z := Z) hprefix
    let window := stateSketchScheduledWindow (Z := Z) hfit q
    let localLaw (y : Fin start → Z) := observe (observationFiberLaw p read y) window
    have htake (y : Fin start → Z) : chronologicalWindow 0 base hb0 y = init y := by
      funext i
      apply congrArg y
      exact Fin.ext (Nat.zero_add i.val)
    have hEq (s : S) (y : Fin start → Z) (hy : 0 < (observe p read).prob y) :
        err q (s, stateSketchPadPrefix hp y) =
          if good (init y) then stateSketchControlledPhaseError n (localLaw y) b (X s) (time q (init y))
          else 0 := by
      have hseed : 0 < seed.prob s := by dsimp [seed, uniformLaw]; positivity
      have hA := stateSketch_scheduled_window_channel_mean_map hfit q seed p s y hseed
        (fun s r w => actual s r q w) hy
      have hR := stateSketch_scheduled_window_channel_mean_map hfit q seed p s y hseed
        (fun s r _ => ideal s r q) hy
      dsimp only [err]
      rw [hA, hR, oracleChannelMean_constant_map]
      exact controlled_phase_error_with_fallback (localLaw y) b (X s) (time q (init y)) (good (init y))
    have hcalc : (observe joint (stat q)).expect (fun h => (err q h).toReal) =
        (observe p read).expect (fun y => if good (init y) then
          uniformMean (fun s => (stateSketchControlledPhaseError n (localLaw y) b (X s) (time q (init y))).toReal)
          else 0) := by
      rw [stateSketch_scheduled_observation_expect q hp seed p]
      change (∑ y, (observe p read).prob y *
        seed.expect (fun s => (err q (s, stateSketchPadPrefix hp y)).toReal)) =
        ∑ y, (observe p read).prob y * (if good (init y) then
          uniformMean (fun s => (stateSketchControlledPhaseError n (localLaw y) b (X s)
            (time q (init y))).toReal) else 0)
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : (observe p read).prob y = 0
      · rw [hy, zero_mul, zero_mul]
      apply congrArg ((observe p read).prob y * ·)
      change (uniformLaw S).expect _ = _
      rw [stateSketch_uniformLaw_expect]
      have hypos : 0 < (observe p read).prob y :=
        lt_of_le_of_ne ((observe p read).nonneg y) (Ne.symm hy)
      by_cases hg : good (init y)
      · rw [ite_eq_left hg]
        exact congrArg uniformMean (funext fun s => by rw [hEq s y hypos, ite_eq_left hg])
      · rw [ite_eq_right hg]
        have he : (fun s => (err q (s, stateSketchPadPrefix hp y)).toReal) = fun _ => 0 := by
          funext s
          rw [hEq s y hypos, ite_eq_right hg, ENNReal.toReal_zero]
        rw [he]
        simp [uniformMean]
    rw [hcalc]
    have hbudget := H.chronological_phase_sample_budget_with_sign (k := k) hH i₀ hM hb0 hstartM
      b hb hmarginal ell ε hell hOrder hε hcount (sign q) (hsign q)
      (fun law t => uniformMean (fun s => (stateSketchControlledPhaseError n law b (X s) t).toReal))
      (fun law t => state_sketch_seed_mean_controlled_phase_channel n law b t X hk hnk hX)
    have hwindow : window = chronologicalWindow (Z := Z) start M hstartM := by
      funext w j
      rfl
    change (observe p read).expect (fun y => if good (init y) then
      uniformMean (fun s => (stateSketchControlledPhaseError n
        (observe (observationFiberLaw p read y) window) b (X s) (time q (init y))).toReal)
      else 0) ≤ ε
    rw [hwindow]
    simpa only [htake] using hbudget
  have htotal : (∑ q, (observe joint (stat q)).expect (fun h => (err q h).toReal)) ≤
      (Q : ℝ) * ε := by
    calc
      _ ≤ ∑ _ : Fin Q, ε := Finset.sum_le_sum (fun q _ => hone q)
      _ = _ := by simp
  exact ⟨hword.trans (ENNReal.ofReal_le_ofReal htotal),
    hret.trans (ENNReal.ofReal_le_ofReal htotal)⟩

set_option maxHeartbeats 550000 in
/-- The actual chronological controlled phase schedule satisfies the sum of
the single-window D.25 bounds. The fixed segments may use the seed and base
samples. The bound is for the common-fallback comparison, so it charges no
query error to failed norm estimates. The embedding preserves each local
channel budget, while the fixed segments may use the entire workspace. -/
theorem HierarchicalSamples.stateSketch_scheduled_controlled_phase_budget_with_embedding
    {A S : Type} {n k Q M base cycles D : ℕ}
    [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : base + Q * M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (sign : Fin Q → ℝ) (hsign : ∀ q, (sign q) ^ 2 = 1)
    (embed : QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n) → QuantumChannel D D)
    (hembed : ∀ {W : Type} [Fintype W] (p : FinDist W) (A R : W → QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n))
      {δ : ℝ}, 0 ≤ δ →
      finiteDiamondNorm ((oracleChannelMean p A).map - (oracleChannelMean p R).map) ≤ ENNReal.ofReal δ →
      finiteDiamondNorm ((oracleChannelMean p (fun w => embed (A w))).map -
        (oracleChannelMean p (fun w => embed (R w))).map) ≤ ENNReal.ofReal δ)
    (fixed : S → (Fin base → Fin (2 ^ n)) → Fin (Q + 1) → QuantumChannel D D) :
    let N := cycles * scales.prod
    let hbase : base ≤ N := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B := stateSketchSquaredNormEstimate b (M := base)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good (r : Fin base → Fin (2 ^ n)) := normSq / 2 ≤ B r ∧ B r ≤ 3 * normSq / 2
    let time q r := sign q * stateSketchInteractionTime n (B r) ell
    let actual s r q w := if good r then stateSketchSampledControlledChannel (M := M) b (X s) (time q r) w
      else QuantumChannel.id (2 * 2 ^ n)
    let ideal s r q := if good r then stateSketchReferenceControlledChannel b (X s) (time q r)
      else QuantumChannel.id (2 * 2 ^ n)
    let F (sw : S × (Fin N → Fin (2 ^ n))) := fixed sw.1 (chronologicalPrefix hbase sw.2)
    let A (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      embed (actual sw.1 (chronologicalPrefix hbase sw.2) q (stateSketchScheduledWindow hfit q sw.2))
    let R (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      embed (ideal sw.1 (chronologicalPrefix hbase sw.2) q)
    finiteDiamondNorm
      ((oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => A q sw))).map -
        (oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => R q sw))).map) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) := by
  exact (stateSketch_scheduled_controlled_phase_budget_core
    H hH i₀ hM hfit b hb X hk hnk hX hmarginal ell ε hell hOrder hε hcount sign hsign
    embed hembed fixed).1

/-- The scheduled controlled-channel sample budget also bounds the expected
diamond error after conditioning on the retained preprocessing record. -/
theorem HierarchicalSamples.stateSketch_scheduled_controlled_phase_retained_budget_with_embedding
    {A S : Type} {n k Q M base cycles D : ℕ}
    [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : base + Q * M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (sign : Fin Q → ℝ) (hsign : ∀ q, (sign q) ^ 2 = 1)
    (embed : QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n) → QuantumChannel D D)
    (hembed : ∀ {W : Type} [Fintype W] (p : FinDist W) (A R : W → QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n))
      {δ : ℝ}, 0 ≤ δ →
      finiteDiamondNorm ((oracleChannelMean p A).map - (oracleChannelMean p R).map) ≤ ENNReal.ofReal δ →
      finiteDiamondNorm ((oracleChannelMean p (fun w => embed (A w))).map -
        (oracleChannelMean p (fun w => embed (R w))).map) ≤ ENNReal.ofReal δ)
    (fixed : S → (Fin base → Fin (2 ^ n)) → Fin (Q + 1) → QuantumChannel D D) :
    let N := cycles * scales.prod
    let hbase : base ≤ N := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B := stateSketchSquaredNormEstimate b (M := base)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good (r : Fin base → Fin (2 ^ n)) := normSq / 2 ≤ B r ∧ B r ≤ 3 * normSq / 2
    let time q r := sign q * stateSketchInteractionTime n (B r) ell
    let actual s r q w := if good r then stateSketchSampledControlledChannel (M := M) b (X s) (time q r) w
      else QuantumChannel.id (2 * 2 ^ n)
    let ideal s r q := if good r then stateSketchReferenceControlledChannel b (X s) (time q r)
      else QuantumChannel.id (2 * 2 ^ n)
    let F (sw : S × (Fin N → Fin (2 ^ n))) := fixed sw.1 (chronologicalPrefix hbase sw.2)
    let A (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      embed (actual sw.1 (chronologicalPrefix hbase sw.2) q (stateSketchScheduledWindow hfit q sw.2))
    let R (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      embed (ideal sw.1 (chronologicalPrefix hbase sw.2) q)
    let retained := stateSketchRetainedObservation (S := S) (Z := Fin (2 ^ n)) hbase
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g)
          (fun sw => stateSketchFixedQueryWord (F sw) (fun q => A q sw))).map -
        (oracleChannelMean (observationFiberLaw p retained g)
          (fun sw => stateSketchFixedQueryWord (F sw) (fun q => R q sw))).map) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) := by
  exact (stateSketch_scheduled_controlled_phase_budget_core
    H hH i₀ hM hfit b hb X hk hnk hX hmarginal ell ε hell hOrder hε hcount sign hsign
    embed hembed fixed).2

/-- The scheduled phase budget on the native controlled data register. -/
theorem HierarchicalSamples.stateSketch_scheduled_controlled_phase_budget
    {A S : Type} {n k Q M base cycles : ℕ}
    [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : base + Q * M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (sign : Fin Q → ℝ) (hsign : ∀ q, (sign q) ^ 2 = 1)
    (fixed : S → (Fin base → Fin (2 ^ n)) → Fin (Q + 1) →
      QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n)) :
    let N := cycles * scales.prod
    let hbase : base ≤ N := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B := stateSketchSquaredNormEstimate b (M := base)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good (r : Fin base → Fin (2 ^ n)) := normSq / 2 ≤ B r ∧ B r ≤ 3 * normSq / 2
    let time q r := sign q * stateSketchInteractionTime n (B r) ell
    let actual s r q w := if good r then stateSketchSampledControlledChannel (M := M) b (X s) (time q r) w
      else QuantumChannel.id (2 * 2 ^ n)
    let ideal s r q := if good r then stateSketchReferenceControlledChannel b (X s) (time q r)
      else QuantumChannel.id (2 * 2 ^ n)
    let F (sw : S × (Fin N → Fin (2 ^ n))) := fixed sw.1 (chronologicalPrefix hbase sw.2)
    let A (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      actual sw.1 (chronologicalPrefix hbase sw.2) q (stateSketchScheduledWindow hfit q sw.2)
    let R (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      ideal sw.1 (chronologicalPrefix hbase sw.2) q
    finiteDiamondNorm
      ((oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => A q sw))).map -
        (oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => R q sw))).map) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) :=
  H.stateSketch_scheduled_controlled_phase_budget_with_embedding hH i₀ hM hfit b hb X hk hnk hX
    hmarginal ell ε hell hOrder hε hcount sign hsign id (fun _ _ _ _ _ h => h) fixed

/-- The same chronological window budget applies to the whole workspace.
Each raw phase acts on the controlled data register, while the fixed gates
may act jointly on it and on the additional workspace. -/
theorem HierarchicalSamples.stateSketch_scheduled_inert_controlled_phase_budget
    {A S : Type} {n k Q M base cycles W : ℕ}
    [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : base + Q * M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (sign : Fin Q → ℝ) (hsign : ∀ q, (sign q) ^ 2 = 1)
    (fixed : S → (Fin base → Fin (2 ^ n)) → Fin (Q + 1) →
      QuantumChannel ((2 * 2 ^ n) * W) ((2 * 2 ^ n) * W)) :
    let N := cycles * scales.prod
    let hbase : base ≤ N := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B := stateSketchSquaredNormEstimate b (M := base)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good (r : Fin base → Fin (2 ^ n)) := normSq / 2 ≤ B r ∧ B r ≤ 3 * normSq / 2
    let time q r := sign q * stateSketchInteractionTime n (B r) ell
    let actual s r q w := if good r then stateSketchSampledControlledChannel (M := M) b (X s) (time q r) w
      else QuantumChannel.id (2 * 2 ^ n)
    let ideal s r q := if good r then stateSketchReferenceControlledChannel b (X s) (time q r)
      else QuantumChannel.id (2 * 2 ^ n)
    let F (sw : S × (Fin N → Fin (2 ^ n))) := fixed sw.1 (chronologicalPrefix hbase sw.2)
    let A (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      stateSketchInertChannel W
        (actual sw.1 (chronologicalPrefix hbase sw.2) q (stateSketchScheduledWindow hfit q sw.2))
    let R (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      stateSketchInertChannel W (ideal sw.1 (chronologicalPrefix hbase sw.2) q)
    finiteDiamondNorm
      ((oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => A q sw))).map -
        (oracleChannelMean p (fun sw => stateSketchFixedQueryWord (F sw) (fun q => R q sw))).map) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) :=
  H.stateSketch_scheduled_controlled_phase_budget_with_embedding hH i₀ hM hfit b hb X hk hnk hX
    hmarginal ell ε hell hOrder hε hcount sign hsign (stateSketchInertChannel W)
    (fun p A R δ hδ h => stateSketchInertChannel_mean_diamond_le p A R (δ := δ) hδ h) fixed


/-- The same expected conditional budget applies after extending the raw
phase channel by the inert workspace. -/
theorem HierarchicalSamples.stateSketch_scheduled_inert_controlled_phase_retained_budget
    {A S : Type} {n k Q M base cycles W : ℕ}
    [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : base + Q * M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (sign : Fin Q → ℝ) (hsign : ∀ q, (sign q) ^ 2 = 1)
    (fixed : S → (Fin base → Fin (2 ^ n)) → Fin (Q + 1) →
      QuantumChannel ((2 * 2 ^ n) * W) ((2 * 2 ^ n) * W)) :
    let N := cycles * scales.prod
    let hbase : base ≤ N := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B := stateSketchSquaredNormEstimate b (M := base)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good (r : Fin base → Fin (2 ^ n)) := normSq / 2 ≤ B r ∧ B r ≤ 3 * normSq / 2
    let time q r := sign q * stateSketchInteractionTime n (B r) ell
    let actual s r q w := if good r then stateSketchSampledControlledChannel (M := M) b (X s) (time q r) w
      else QuantumChannel.id (2 * 2 ^ n)
    let ideal s r q := if good r then stateSketchReferenceControlledChannel b (X s) (time q r)
      else QuantumChannel.id (2 * 2 ^ n)
    let F (sw : S × (Fin N → Fin (2 ^ n))) := fixed sw.1 (chronologicalPrefix hbase sw.2)
    let A (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      stateSketchInertChannel W
        (actual sw.1 (chronologicalPrefix hbase sw.2) q (stateSketchScheduledWindow hfit q sw.2))
    let R (q : Fin Q) (sw : S × (Fin N → Fin (2 ^ n))) :=
      stateSketchInertChannel W (ideal sw.1 (chronologicalPrefix hbase sw.2) q)
    let retained := stateSketchRetainedObservation (S := S) (Z := Fin (2 ^ n)) hbase
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g)
          (fun sw => stateSketchFixedQueryWord (F sw) (fun q => A q sw))).map -
        (oracleChannelMean (observationFiberLaw p retained g)
          (fun sw => stateSketchFixedQueryWord (F sw) (fun q => R q sw))).map) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) :=
  H.stateSketch_scheduled_controlled_phase_retained_budget_with_embedding hH i₀ hM hfit b hb X hk hnk hX
    hmarginal ell ε hell hOrder hε hcount sign hsign (stateSketchInertChannel W)
    (fun p A R δ hδ h => stateSketchInertChannel_mean_diamond_le p A R (δ := δ) hδ h) fixed

end
end
end QuantumMachineLearning.Papers.MassiveData26
