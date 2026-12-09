module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
/-! E1 counting core for quantum parameter generation.

A quantum parameter generator trains a parameterized circuit (parameters in
`Φ`), reads a measurement outcome (in `O`), and maps it through a classical
map `g` to a full classical parameter vector (in `W`).  **Scope:** this is
the *single-outcome* submodel — one measurement outcome selects one whole
vector.  The source's actual model (eq. (2)) reads out the whole probability
vector, one coordinate per basis slot; `Readout.lean` is the faithful bridge
for that model, and `Readout.two_outcomes_three_vectors` is the witness that
the `|O|`-bound below does not transport to it.  Only the counting layer of
this submodel is formalized here: the set of vectors a generator can emit is
bounded by the number of measurement outcomes, independently of how many
trainable circuit parameters `Φ` carries.

Circuit semantics are deliberately NOT encoded: which outcomes are reachable
from a given `φ` is an explicit hypothesis (`sample`), matching the source's
own assumption that the count is conditional on reachability.  Nothing here
asserts accuracy, trainability, or any quantum advantage; the accuracy side
(E2) is a separate target in `OPEN-QUESTIONS/quantum-parameter-generation`.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

variable {Φ O W : Type*}

/-- E1 core: the number of distinct classical parameter vectors emitted by a
generator is at most the number of measurement outcomes, no matter how large
the trainable parameter space `Φ` is. -/
theorem card_output_le_card_outcomes [Fintype Φ] [Fintype O] [DecidableEq O]
    [DecidableEq W] (sample : Φ → O) (g : O → W) :
    (Finset.univ.image fun φ => g (sample φ)).card ≤ Fintype.card O := by
  show (Finset.image (g ∘ sample) Finset.univ).card ≤ Fintype.card O
  rw [← Finset.image_image]
  refine (Finset.card_image_le).trans ?_
  exact Finset.card_le_univ _

/-- E1 with an explicit outcome budget `n` (for example `n = 2 ^ k` for `k`
measurement bits): the trainable parameter count never enters the bound. -/
theorem card_output_le [Fintype Φ] [Fintype O] [DecidableEq O] [DecidableEq W]
    (sample : Φ → O) (g : O → W) {n : ℕ} (hO : Fintype.card O ≤ n) :
    (Finset.univ.image fun φ => g (sample φ)).card ≤ n :=
  (card_output_le_card_outcomes sample g).trans hO

/-- E1, `2 ^ k` form: `k` measurement bits bound the emitted classical
parameter vectors by `2 ^ k`, independently of the trainable parameter
count. -/
theorem card_output_le_two_pow [Fintype Φ] [Fintype O] [DecidableEq O]
    [DecidableEq W] (sample : Φ → O) (g : O → W) (k : ℕ)
    (hO : Fintype.card O = 2 ^ k) :
    (Finset.univ.image fun φ => g (sample φ)).card ≤ 2 ^ k := by
  rw [← hO]
  exact card_output_le_card_outcomes sample g

/-- E1 sharpness: if every outcome is reachable and the classical map is
injective on outcomes, the outcome budget is attained, so the bound is a
genuine property of the outcome space and not of the circuit parameters. -/
theorem card_output_eq_card_outcomes [Fintype Φ] [Fintype O] [_decidableEqO : DecidableEq O]
    [DecidableEq W] (sample : Φ → O) (g : O → W)
    (hsurj : Function.Surjective sample) (hinj : Function.Injective g) :
    (Finset.univ.image fun φ => g (sample φ)).card = Fintype.card O := by
  have himg : (Finset.univ.image fun φ => g (sample φ)) = Finset.univ.image g := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨φ, _, hφ⟩
      exact ⟨sample φ, Finset.mem_univ _, hφ⟩
    · rintro ⟨o, _, ho⟩
      obtain ⟨φ, hφ⟩ := hsurj o
      exact ⟨φ, Finset.mem_univ _, by rw [hφ]; exact ho⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- The finite single-outcome counting contract: the general bound, its
budget and bit forms, and sharpness under the stated reachability assumptions.
This groups the existing results without adding circuit or sampling semantics. -/
theorem counting_bound_and_sharpness [Fintype Φ] [Fintype O] [DecidableEq O]
    [DecidableEq W] (sample : Φ → O) (g : O → W) :
    (Finset.univ.image fun φ => g (sample φ)).card ≤ Fintype.card O ∧
    (∀ n : ℕ, Fintype.card O ≤ n →
      (Finset.univ.image fun φ => g (sample φ)).card ≤ n) ∧
    (∀ k : ℕ, Fintype.card O = 2 ^ k →
      (Finset.univ.image fun φ => g (sample φ)).card ≤ 2 ^ k) ∧
    (Function.Surjective sample → Function.Injective g →
      (Finset.univ.image fun φ => g (sample φ)).card = Fintype.card O) :=
  ⟨card_output_le_card_outcomes sample g,
    fun _ hn => card_output_le sample g hn,
    fun k hk => card_output_le_two_pow sample g k hk,
    fun hs hg => card_output_eq_card_outcomes sample g hs hg⟩

end Qatlib.QuantumParameterGeneration
