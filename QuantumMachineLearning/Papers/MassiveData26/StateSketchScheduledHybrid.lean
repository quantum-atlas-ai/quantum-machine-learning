module

public import QuantumMachineLearning.Papers.MassiveData26.CorrelatedQueryRetainedBudget
public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalPrefixDrift

/-!

# Chronological windows for the state-sketch hybrid

The retained seed and the observed prefix determine the actually executed
part of the ordered channel word and every ideal query parameter. The next
query reads precisely the next disjoint window. This supplies the prefix
and suffix hypotheses of D.17 for the chronological phase-call schedule.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open HierarchicalSamples (chronologicalPrefix chronologicalWindow)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

noncomputable section
@[expose] public section

/-- Query q reads one full consecutive window after all previous queries. -/
def stateSketchScheduledWindow {Z : Type} {N base Q M : ℕ}
    (hfit : base + Q * M ≤ N) (q : Fin Q) (w : Fin N → Z) : Fin M → Z :=
  chronologicalWindow (base + q.val * M) M (by
    have h := Nat.mul_le_mul_right M (Nat.succ_le_of_lt q.isLt)
    rw [Nat.succ_mul] at h
    omega) w

/-- The shared seed and exactly those stream positions preceding the query.
The option mask puts all query histories in one finite observation type. -/
def stateSketchScheduledObservation {S Z : Type} {N Q M base : ℕ}
    (q : Fin Q) (w : S × (Fin N → Z)) : S × (Fin N → Option Z) :=
  (w.1, fun i => if i.val < base + q.val * M then some (w.2 i) else none)

set_option maxHeartbeats 800000 in
private theorem stateSketch_scheduled_word_context {D N Q M base : ℕ} {S Z : Type}
    (hfit : base + Q * M ≤ N) (fallback : Z)
    (actual : S → (Fin base → Z) → Fin Q → (Fin M → Z) → QuantumChannel D D)
    (ideal : S → (Fin base → Z) → Fin Q → QuantumChannel D D) :
    let hb : base ≤ N := by omega
    let act (q : Fin Q) (w : S × (Fin N → Z)) :=
      actual w.1 (chronologicalPrefix hb w.2) q (stateSketchScheduledWindow hfit q w.2)
    let ref (q : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) q
    let stat := stateSketchScheduledObservation (M := M) (base := base)
      (S := S) (Z := Z) (N := N) (Q := Q)
    ∃ pre post : Fin Q → S × (Fin N → Option Z) → QuantumChannel D D,
      (∀ q w, pre q (stat q w) = run ((List.ofFn fun j => act j w).take q.val)) ∧
      (∀ q w, post q (stat q w) = run ((List.ofFn fun j => ref j w).drop q.succ.val)) := by
  let hb : base ≤ N := by omega
  let act (j : Fin Q) (w : S × (Fin N → Z)) :=
    actual w.1 (chronologicalPrefix hb w.2) j (stateSketchScheduledWindow hfit j w.2)
  let ref (j : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) j
  let stat := stateSketchScheduledObservation (M := M) (base := base)
    (S := S) (Z := Z) (N := N) (Q := Q)
  let restore (h : S × (Fin N → Option Z)) : S × (Fin N → Z) :=
    (h.1, fun i => (h.2 i).getD fallback)
  let pre (q : Fin Q) (h : S × (Fin N → Option Z)) :=
    run ((List.ofFn fun j => act j (restore h)).take q.val)
  let post (q : Fin Q) (h : S × (Fin N → Option Z)) :=
    run ((List.ofFn fun j => ref j (restore h)).drop q.succ.val)
  have hread (q : Fin Q) (w : S × (Fin N → Z)) (i : Fin N)
      (hi : i.val < base + q.val * M) : (restore (stat q w)).2 i = w.2 i := by
    simp [restore, stat, stateSketchScheduledObservation, hi]
  have hbase (q : Fin Q) (w : S × (Fin N → Z)) :
      chronologicalPrefix hb (restore (stat q w)).2 = chronologicalPrefix hb w.2 := by
    funext i
    exact hread q w (i.castLE hb) (show i.val < base + q.val * M from by
      have hi := i.isLt
      omega)
  have hearlier (q j : Fin Q) (hj : j.val < q.val) (w : S × (Fin N → Z)) :
      stateSketchScheduledWindow hfit j (restore (stat q w)).2 =
        stateSketchScheduledWindow hfit j w.2 := by
    funext i
    unfold stateSketchScheduledWindow chronologicalWindow
    apply hread
    change base + j.val * M + i.val < base + q.val * M
    have hjm := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hjm
    have hi := i.isLt
    omega
  refine ⟨pre, post, ?_, ?_⟩
  · intro q w
    unfold pre
    apply congrArg run
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_take, List.getElem_ofFn]
      have hjq : j < q.val := by
        simpa [List.length_take, List.length_ofFn, Nat.min_eq_left q.isLt.le] using hj
      change actual w.1 (chronologicalPrefix hb (restore (stat q w)).2) ⟨j, _⟩
          (stateSketchScheduledWindow hfit ⟨j, _⟩ (restore (stat q w)).2) =
        actual w.1 (chronologicalPrefix hb w.2) ⟨j, _⟩
          (stateSketchScheduledWindow hfit ⟨j, _⟩ w.2)
      rw [hbase, hearlier q ⟨j, hjq.trans q.isLt⟩ hjq w]
  · intro q w
    have he : (fun j => ref j (restore (stat q w))) = (fun j => ref j w) := by
      funext j
      change ideal w.1 (chronologicalPrefix hb (restore (stat q w)).2) j =
        ideal w.1 (chronologicalPrefix hb w.2) j
      rw [hbase]
    unfold post
    rw [he]


set_option maxHeartbeats 800000 in
/-- For this actual chronological schedule, the error of the channel word is
at most the sum of supplied conditional query budgets. The actual and ideal
channels can use the same seed and the actual initial preprocessing samples. -/
theorem stateSketch_scheduled_word_diamond_le {D N Q M base : ℕ} {S Z : Type}
    [Fintype S] [Fintype Z] [DecidableEq S] [DecidableEq Z]
    (hfit : base + Q * M ≤ N) (fallback : Z) (p : FinDist (S × (Fin N → Z)))
    (actual : S → (Fin base → Z) → Fin Q → (Fin M → Z) → QuantumChannel D D)
    (ideal : S → (Fin base → Z) → Fin Q → QuantumChannel D D)
    (bound : Fin Q → S × (Fin N → Option Z) → ℝ) (hnonneg : ∀ q h, 0 ≤ bound q h) :
    let hb : base ≤ N := by omega
    let act (q : Fin Q) (w : S × (Fin N → Z)) :=
      actual w.1 (chronologicalPrefix hb w.2) q (stateSketchScheduledWindow hfit q w.2)
    let ref (q : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) q
    let stat := stateSketchScheduledObservation (M := M) (base := base)
      (S := S) (Z := Z) (N := N) (Q := Q)
    (∀ q h, 0 < (observe p (stat q)).prob h →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) h) (act q)).map -
          (oracleChannelMean (observationFiberLaw p (stat q) h) (ref q)).map) ≤
        ENNReal.ofReal (bound q h)) →
    finiteDiamondNorm
      ((oracleChannelMean p (fun w => run (List.ofFn fun j => act j w))).map -
        (oracleChannelMean p (fun w => run (List.ofFn fun j => ref j w))).map) ≤
      ENNReal.ofReal (∑ q, (observe p (stat q)).expect (bound q)) := by
  obtain ⟨pre, post, hpre, hpost⟩ := stateSketch_scheduled_word_context hfit fallback actual ideal
  dsimp only
  intro hbound
  exact correlated_query_word_diamond_norm_observed_le p _ _ _ pre post bound
    hpre hpost hnonneg hbound


/-- Observe the seed and the actual prefix used for computing the norm estimate. -/
def stateSketchRetainedObservation {S Z : Type} {N base : ℕ} (hbase : base ≤ N)
    (w : S × (Fin N → Z)) : S × (Fin base → Z) :=
  (w.1, chronologicalPrefix hbase w.2)

set_option maxHeartbeats 800000 in
/-- The expected conditional word error given the actual preprocessing
record is bounded by the same local budgets at the chronological queries. -/
@[nolint unusedArguments]
theorem stateSketch_scheduled_word_retained_diamond_le {D N Q M base : ℕ} {S Z : Type}
    [Fintype S] [Fintype Z] [DecidableEq S] [DecidableEq Z]
    (hfit : base + Q * M ≤ N) (fallback : Z) (p : FinDist (S × (Fin N → Z)))
    (actual : S → (Fin base → Z) → Fin Q → (Fin M → Z) → QuantumChannel D D)
    (ideal : S → (Fin base → Z) → Fin Q → QuantumChannel D D)
    (bound : Fin Q → S × (Fin N → Option Z) → ℝ) (hnonneg : ∀ q h, 0 ≤ bound q h) :
    let hb : base ≤ N := by omega
    let act (q : Fin Q) (w : S × (Fin N → Z)) :=
      actual w.1 (chronologicalPrefix hb w.2) q (stateSketchScheduledWindow hfit q w.2)
    let ref (q : Fin Q) (w : S × (Fin N → Z)) := ideal w.1 (chronologicalPrefix hb w.2) q
    let stat := stateSketchScheduledObservation (M := M) (base := base)
      (S := S) (Z := Z) (N := N) (Q := Q)
    (∀ q h, 0 < (observe p (stat q)).prob h →
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p (stat q) h) (act q)).map -
          (oracleChannelMean (observationFiberLaw p (stat q) h) (ref q)).map) ≤
        ENNReal.ofReal (bound q h)) →
    let retained := stateSketchRetainedObservation (S := S) (Z := Z) hb
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g)
          (fun w => run (List.ofFn fun q => act q w))).map -
        (oracleChannelMean (observationFiberLaw p retained g)
          (fun w => run (List.ofFn fun q => ref q w))).map) ≤
      ENNReal.ofReal (∑ q, (observe p (stat q)).expect (bound q)) := by
  let hb : base ≤ N := by omega
  let stat := stateSketchScheduledObservation (M := M) (base := base)
    (S := S) (Z := Z) (N := N) (Q := Q)
  let retained := stateSketchRetainedObservation (S := S) (Z := Z) hb
  let project (_ : Fin Q) (h : S × (Fin N → Option Z)) : S × (Fin base → Z) :=
    (h.1, fun i => (h.2 (i.castLE hb)).getD fallback)
  have hproject (q : Fin Q) : project q ∘ stat q = retained := by
    funext w
    refine Prod.ext rfl ?_
    funext i
    have hi : i.val < base + q.val * M := by
      have hi' := i.isLt
      omega
    change (if i.val < base + q.val * M then some (w.2 (i.castLE hb)) else none).getD fallback =
      w.2 (i.castLE hb)
    simp only [ite_eq_left hi, Option.getD_some]
  obtain ⟨pre, post, hpre, hpost⟩ := stateSketch_scheduled_word_context hfit fallback actual ideal
  dsimp only
  intro hbound
  exact correlated_query_word_retained_diamond_norm_le p _ _ stat retained project hproject
    pre post bound hpre hpost hnonneg hbound

end
end
end QuantumMachineLearning.Papers.MassiveData26
