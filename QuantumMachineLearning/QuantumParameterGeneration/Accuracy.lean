module

public import QuantumMachineLearning.QuantumParameterGeneration.Counting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
/-! E2: the counting layer does not imply accuracy.

E1 bounds how many classical parameter vectors a quantum parameter generator
can emit by the number of measurement outcomes.  This file turns that bound
into the accuracy obstruction stated in the research draft: if the targets of a
family are pairwise exclusive (no single emitted vector is `good` for two
distinct targets), then covering every target needs at least as many emitted
vectors as there are targets, so an outcome budget smaller than the target
family always leaves some target unreachable.

Together with E1 this separates "polylog trainable parameters / few
outcomes" from "ε-accuracy for every task": the counting condition alone says
nothing about accuracy beyond the covering bound, and no optimization,
trainability or quantum-advantage statement is claimed here.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

variable {Φ O W : Type*}

/-- E2, abstract covering bound: if no emitted vector can be `good` for two
distinct targets of `T` at once, then some target of `T` is not `good` for
any emitted vector whenever the outcome space has fewer elements than `T`.

`good w t` is the accuracy predicate (for example `w = t` for exact recovery,
or a distance bound on a pairwise-separated target family); the exclusivity
hypothesis is exactly "the radius-`good` balls around distinct targets are
disjoint", which is the covering-number side of the obstruction. -/
theorem exists_target_not_good [Fintype Φ] [Fintype O] [DecidableEq O]
    [DecidableEq W] (sample : Φ → O) (g : O → W) (T : Finset W)
    (good : W → W → Prop)
    (hexcl : ∀ w : W, ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → good w t₁ → ¬ good w t₂)
    (hlt : Fintype.card O < T.card) :
    ∃ t ∈ T, ∀ φ : Φ, ¬ good (g (sample φ)) t := by
  by_contra hcon
  push_neg at hcon
  choose f hf using fun x : {x // x ∈ T} => hcon x.1 x.2
  have hinj : Function.Injective fun x : {x // x ∈ T} => g (sample (f x)) := by
    intro a b hab
    by_contra hne
    have hne' : (a : W) ≠ (b : W) := fun h => hne (Subtype.ext h)
    have h2 : good (g (sample (f a))) (b : W) := by
      have hab' : g (sample (f a)) = g (sample (f b)) := hab
      rw [hab']; exact hf b
    exact hexcl _ a.1 a.2 b.1 b.2 hne' (hf a) h2
  have h1 : (Finset.univ.image fun x : {x // x ∈ T} => g (sample (f x))).card
      = T.card := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have h3 : T.card ≤ (Finset.univ.image fun φ => g (sample φ)).card := by
    rw [← h1]
    refine Finset.card_mono ?_
    intro w hw
    simp only [Finset.mem_image] at hw ⊢
    obtain ⟨x, _, hx⟩ := hw
    exact ⟨f x, Finset.mem_univ _, hx⟩
  exact absurd (h3.trans (card_output_le_card_outcomes sample g)) (not_le.2 hlt)

/-- E2, exact recovery: with equality as the accuracy predicate, an outcome
space strictly smaller than the target family cannot emit every target, no
matter how large the trainable parameter space is. -/
theorem exists_unmatched_of_card_lt [Fintype Φ] [Fintype O] [DecidableEq O]
    [DecidableEq W] (sample : Φ → O) (g : O → W) (T : Finset W)
    (hlt : Fintype.card O < T.card) :
    ∃ t ∈ T, ∀ φ : Φ, g (sample φ) ≠ t :=
  exists_target_not_good sample g T (fun w t => w = t)
    (fun _ _ _ _ _ hne h₁ h₂ => hne (h₁.symm.trans h₂)) hlt

/-- E2 on Boolean target models: with `M` Boolean parameters there are `2 ^ M`
targets, so an outcome space with fewer than `2 ^ M` elements (for example
`2 ^ k` measurement outcomes with `k < M`) always misses some target exactly,
independently of the number of trainable circuit parameters. -/
theorem exists_unmatched_bool [Fintype Φ] [Fintype O] [DecidableEq O] (M : ℕ)
    (sample : Φ → O) (g : O → Fin M → Bool)
    (hlt : Fintype.card O < 2 ^ M) :
    ∃ t : Fin M → Bool, ∀ φ : Φ, g (sample φ) ≠ t := by
  have hcard : (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by
    rw [Finset.card_univ, Fintype.card_fun]
    simp
  obtain ⟨t, _, ht⟩ := exists_unmatched_of_card_lt sample g Finset.univ
    (by rw [hcard]; exact hlt)
  exact ⟨t, ht⟩

end Qatlib.QuantumParameterGeneration
