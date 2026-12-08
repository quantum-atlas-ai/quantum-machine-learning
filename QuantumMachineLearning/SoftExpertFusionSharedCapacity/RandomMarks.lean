module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Counting the masks that isolate an assigned vertex

Under uniform independent marks, an edge of cardinality r contributes
exactly 2^(n-r) times to the sum over all marks once its assigned bit is
prescribed. Edges may overlap freely.

-/

open scoped BigOperators
namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Marking exactly the prescribed bit on an edge leaves all outside marks arbitrary. -/
public theorem unique_mark_count {n : ℕ} (edge : Finset (Fin n)) (v : Fin n) (hv : v ∈ edge) :
    (Finset.univ.filter fun M : Finset (Fin n) => edge ∩ M = {v}).card = 2^(n-edge.card) := by
  classical
  let free := (Finset.univ \ edge).powerset
  have away (t : Finset (Fin n)) (ht : t ∈ free) (i : Fin n) (hi : i ∈ t) : i ∉ edge :=
    (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ht hi)).2
  have hset : (Finset.univ.filter fun M : Finset (Fin n) => edge ∩ M = {v}) =
      free.image (fun t => insert v t) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hvM : v ∈ M := (Finset.mem_inter.mp (by simp [h] : v ∈ edge ∩ M)).2
      refine ⟨M.erase v, Finset.mem_powerset.mpr ?_, Finset.insert_erase hvM⟩
      intro i hi
      obtain ⟨hne, hiM⟩ := Finset.mem_erase.mp hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hie
      have hi' := Finset.mem_inter.mpr ⟨hie,hiM⟩
      rw [h] at hi'
      exact hne (Finset.mem_singleton.mp hi')
    · rintro ⟨t,ht,rfl⟩
      ext i
      by_cases hi : i = v
      · subst i
        simp [hv]
      · simp only [Finset.mem_inter, Finset.mem_insert, hi, false_or, Finset.mem_singleton]
        exact ⟨fun h => (away t ht i h.2 h.1).elim, False.elim⟩
  have inj : Set.InjOn (fun t : Finset (Fin n) => insert v t) ↑free := by
    intro a ha b hb eq
    have h := congrArg (fun M : Finset (Fin n) => M.erase v) eq
    simpa [Finset.erase_insert (fun h => away a ha v h hv),
      Finset.erase_insert (fun h => away b hb v h hv)] using h
  rw [hset, Finset.card_image_of_injOn inj, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

/-- Total charge over all mark masks exactly counts the surviving coefficient on each edge. -/
public theorem sum_unique_marks {n : ℕ} (edges : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (owner : Finset (Fin n) → Fin n)
    (ho : ∀ e ∈ edges, owner e ∈ e) :
    (∑ M : Finset (Fin n), ∑ e ∈ edges, if e ∩ M = {owner e} then |z e| else 0) =
      ∑ e ∈ edges, (2:ℝ)^(n-e.card) * |z e| := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_filter, Finset.sum_const, unique_mark_count e (owner e) (ho e he)]
  simp

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
