module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.DirectionalCover
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Selection of a predeclared family of encoder certificates

Each certificate spends its own probability budget. The training law has finite support
so the bad event can select a finite set of witnesses even for an infinite dictionary.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- A union over an arbitrary certificate index type has probability at most the sum
of summable nonnegative budgets for the individual events. -/
public theorem probEvent_exists_le_tsum {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    {ι : Type*} (p : FinDist X) (E : ι → (Fin n → X) → Prop) (budget : ι → ℝ)
    (hb : ∀ c, 0 ≤ budget c) (hs : Summable budget)
    (hE : ∀ c, p.probEvent (E c) ≤ budget c) :
    p.probEvent (fun s => ∃ c, E c s) ≤ ∑' c, budget c := by
  classical
  let bad : Finset (Fin n → X) := Finset.univ.filter (fun s => ∃ c, E c s)
  let witness (s : {s // s ∈ bad}) : ι :=
    Classical.choose ((Finset.mem_filter.mp s.2).2)
  let observed : Finset ι := bad.attach.image witness
  have hcover (s : Fin n → X) (hsamp : ∃ c, E c s) : ∃ c ∈ observed, E c s := by
    let x : {s // s ∈ bad} := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsamp⟩⟩
    exact ⟨witness x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩,
      Classical.choose_spec ((Finset.mem_filter.mp x.2).2)⟩
  calc
    _ ≤ ∑ c ∈ observed, p.probEvent (E c) := by
      simp only [FinDist.probEvent, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun s _ => ?_
      have hp : 0 ≤ p.probOf s := Finset.prod_nonneg fun i _ => p.nonneg (s i)
      by_cases h : ∃ c, E c s
      · obtain ⟨c, hc, he⟩ := hcover s h
        rw [ite_eq_left h]
        calc
          p.probOf s = if E c s then p.probOf s else 0 := by rw [ite_eq_left he]
          _ ≤ _ := Finset.single_le_sum
            (f := fun j => if E j s then p.probOf s else 0)
            (fun j _ => by split <;> first | exact hp | exact le_rfl) hc
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun i _ => by split <;> first | exact hp | exact le_rfl
    _ ≤ ∑ c ∈ observed, budget c := Finset.sum_le_sum fun c _ => hE c
    _ ≤ _ := hs.sum_le_tsum observed fun c _ => hb c

/-- All predeclared certificates may be selected on the same sample.
The result charges each certificate's deterministic budget and allows the
comparator cardinality and truncation error to depend on that certificate. -/
public theorem uniform_certificate_cover_gap {X : Type} [Fintype X] [DecidableEq X]
    {n : ℕ} {ι : Type*} {H : ι → Type*} (p : FinDist X)
    (size : ι → ℕ) (loss : (c : ι) → H c → X → ℝ)
    (center : (c : ι) → Fin (size c) → X → ℝ) (ε t budget : ι → ℝ) (hn : 0 < n)
    (ht : ∀ c, 0 < t c) (hb : ∀ c, 0 ≤ budget c) (hs : Summable budget)
    (hcost : ∀ c, (size c : ℝ) * Real.exp (-2 * (n : ℝ) * (t c) ^ 2) ≤ budget c)
    (hcenter : ∀ c j x, center c j x ∈ Set.Icc 0 1)
    (hcover : ∀ c (h : H c), ∃ j, ∀ x, |loss c h x - center c j x| ≤ ε c) :
    p.probEvent (fun s : Fin n → X =>
      ∃ c h, 2 * ε c + t c ≤ riskGap p (loss c h) s) ≤ ∑' c, budget c :=
  probEvent_exists_le_tsum p _ budget hb hs fun c =>
    (uniform_finite_cover_gap p (loss c) (center c) (ε c) (t c) hn (ht c) (hcenter c)
      (hcover c)).trans (hcost c)

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
