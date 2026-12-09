module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalConditioning

/-!
# Readable situations in the hierarchical stream

This certificate expresses the observability of the parent situations in
the full sample used by Lemma C.6 of arXiv:2604.07639v2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26.HierarchicalSamples

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Each parent label can be read from every positive-mass sample of the
corresponding child, and the same property holds recursively. -/
public inductive LabelsReadable : {scales : List ℕ} → HierarchicalSamples A Z scales → Prop
  | leaf (p : FinDist Z) : LabelsReadable (.leaf p : HierarchicalSamples A Z [])
  | branch {d : ℕ} {scales : List ℕ} (p : FinDist A)
      (child : A → HierarchicalSamples A Z scales) (read : Z → A)
      (hread : ∀ a z, (child a).marginal.prob z ≠ 0 → read z = a)
      (readable : ∀ a, LabelsReadable (child a)) :
      LabelsReadable (.level (d := d) p child)

/-- The actual hierarchical stream observed with its label register is
readable whenever no later update overwrites an earlier situation slot. -/
public theorem observedSituation_labelsReadable {B : Type} [Fintype B] {r : ℕ}
    (kernel : Fin r → (Fin r → A) → FinDist A) (leafLaw : (Fin r → A) → FinDist B)
    (schedule : List (Fin r × ℕ)) (labels : Fin r → A)
    (hnodup : (schedule.map Prod.fst).Nodup) :
    LabelsReadable (observedSituation kernel leafLaw schedule labels) := by
  induction schedule generalizing labels with
  | nil =>
    rw [observedSituation]
    exact .leaf _
  | cons head tail ih =>
    obtain ⟨slot, count⟩ := head
    change (slot :: tail.map Prod.fst).Nodup at hnodup
    obtain ⟨hslot, htail⟩ := List.nodup_cons.mp hnodup
    rw [observedSituation]
    exact .branch (d := count) (kernel slot labels) _
      (fun z => z.1 slot)
      (fun a z hz => observed_child_recovers_label kernel leafLaw tail labels slot hslot a z hz)
      (fun a => ih (Function.update labels slot a) htail)

end QuantumMachineLearning.Papers.MassiveData26.HierarchicalSamples
