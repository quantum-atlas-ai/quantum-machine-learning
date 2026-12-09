module

public import QuantumMachineLearning.QuantumParameterGeneration.Readout
public import Mathlib.Data.Fintype.Card
/-! Finite-record counting results supporting the unfinished E5 target.

These theorems concern arbitrary finite records, with no probability law,
estimator, loss, circuit, mapper evaluation or materialization-cost model.
Fewer observations than outcomes leave an unobserved outcome. Conversely,
covering every outcome requires at least as many observations as outcomes.
Full coverage is an explicit premise, not a proved requirement of estimation.

The historical names `pipeline_cost_lower_bound` and
`l1_error_lower_bound_uniform_basis` are retained for compatibility. Their
types assert respectively a full-coverage counting bound and a complement
cardinality bound. Neither is a pipeline-cost or real-valued ℓ₁-error theorem.
The original E5 precision and cost obligations remain in the research plan.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

variable {Φ O V : Type*}

/-- E5, pigeonhole form: with fewer shots than outcomes, some outcome is
never observed (its count in the shot record is zero). -/
theorem exists_unobserved [Fintype O] [_nonemptyO : Nonempty O] [DecidableEq O]
    (T : ℕ) (shots : Fin T → O) (h : T < Fintype.card O) :
    ∃ o : O, ∀ t : Fin T, shots t ≠ o := by
  by_contra hcon
  push_neg at hcon
  choose f hf using hcon
  have hinj : Function.Injective f := by
    intro a b hab
    rw [← hf a, ← hf b, hab]
  have hcard : Fintype.card O ≤ Fintype.card (Fin T) :=
    Fintype.card_le_of_injective f hinj
  simp [Fintype.card_fin] at hcard
  omega

/-- E5, counting form: the total number of distinct outcomes observed is at
most the number of shots, so the empirical estimate can assign nonzero
probability to at most `T` of the `Fintype.card O` slots. -/
theorem observed_le_shots [_fintypeO : Fintype O] [DecidableEq O]
    (T : ℕ) (shots : Fin T → O) :
    (Finset.univ.image shots).card ≤ T := by
  calc (Finset.univ.image shots).card ≤ (Finset.univ : Finset (Fin T)).card :=
    Finset.card_image_le
  _ = T := by simp

/-- On a basis of size `2^N`, fewer than `2^N` entries leave an unobserved
slot. This does not rule out estimating that slot from prior structure. -/
theorem exists_unobserved_of_lt_basis (N T : ℕ)
    (shots : Fin T → Fin (2 ^ N)) (h : T < 2 ^ N) :
    ∃ i : Fin (2 ^ N), ∀ t : Fin T, shots t ≠ i :=
  exists_unobserved T shots (by simpa [Fintype.card_fin] using h)

/-- Full-coverage counting bound, under the explicit premise `hcover`.
The historical name does not denote a modeled execution or pipeline cost. -/
theorem pipeline_cost_lower_bound [Fintype O] [_nonemptyO : Nonempty O] [DecidableEq O]
    (T : ℕ) (shots : Fin T → O) (hcover : Fintype.card O ≤ (Finset.univ.image shots).card) :
    Fintype.card O ≤ T := by
  exact hcover.trans (observed_le_shots T shots)

/-- Complement cardinality for the observed image. The right-hand side is
exactly `M - card(image shots)`; no probability or estimation error occurs. -/
theorem card_unobserved_ge (M T : ℕ) [DecidableEq (Fin M)]
    (shots : Fin T → Fin M) :
    M - (Finset.univ.image shots).card ≤ (Finset.univ.image shots)ᶜ.card := by
  have h1 : (Finset.univ.image shots).card ≤ T := observed_le_shots T shots
  have h2 : (Finset.univ.image shots)ᶜ.card = M - (Finset.univ.image shots).card := by
    rw [Finset.card_compl]
    simp [Fintype.card_fin]
  omega

/-- The preceding complement-cardinality fact on `Fin (2^N)`.
Despite its historical name, this statement contains no ℓ₁ norm, uniform
distribution or empirical estimator. Those bridges remain unproved here. -/
theorem l1_error_lower_bound_uniform_basis (N T : ℕ)
    (shots : Fin T → Fin (2 ^ N)) :
    2 ^ N - (Finset.univ.image shots).card ≤ (Finset.univ.image shots)ᶜ.card :=
  card_unobserved_ge (2 ^ N) T shots

/-- Observing every basis element forces `2^N ≤ T`. Full coverage is assumed;
the theorem does not assert it is necessary for a particular estimator or
derive a lower bound from a source's sufficient sampling budget. -/
theorem source_shot_bound_necessity (N T : ℕ)
    (shots : Fin T → Fin (2 ^ N))
    (hfull : ∀ i : Fin (2 ^ N), ∃ t : Fin T, shots t = i) :
    2 ^ N ≤ T := by
  by_contra hlt
  obtain ⟨i, hi⟩ := exists_unobserved_of_lt_basis N T shots (by omega)
  obtain ⟨t, ht⟩ := hfull i
  exact hi t ht

end Qatlib.QuantumParameterGeneration
