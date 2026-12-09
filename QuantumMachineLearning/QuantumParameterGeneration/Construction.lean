module

public import QuantumMachineLearning.QuantumParameterGeneration.Counting
public import QuantumMachineLearning.QuantumParameterGeneration.Accuracy
/-! E3: the counting threshold of the single-outcome submodel.

**Scope correction (review 2026-10-15):** the source (2410.09846v2, §3.1) does
not generate one whole parameter vector per measurement outcome; eq. (2)
produces each coordinate from its own basis slot's probability through a
mapper with its own trainable parameters, and `2 ^ ⌈log₂ m⌉ ≥ m` counts
coordinate slots, not the cardinality of the generatable vector family.  The
faithful bridge for that model is `Readout.lean`, and
`Readout.two_outcomes_three_vectors` shows why the `|O|`-bound of
`Counting.lean` does not transport to it.  What this file fixes is the
threshold of the single-outcome submodel (one outcome selects one whole
vector):

* `exists_exact_cover_of_card_le` (sufficiency): a target family of size at
  most the outcome space can be covered exactly by an index generator; the
  witness uses `Fintype.equivFinOfCardEq` transport and `Fin.castLE`, so the
  classical map is a retraction of an injective sampling function.
* `card_le_of_exact_cover` (necessity): every generator (in this submodel)
  that covers a target family exactly needs at least that many outcomes (E2).
* `exact_cover_bool_iff`: for `M` Boolean parameters (hence `2 ^ M` targets)
  exact representation is possible exactly when the outcome space has at
  least `2 ^ M` elements — a threshold of this submodel, NOT the source's
  slot-counting claim.  The source's depth/layer assumption remains an
  explicit hypothesis and is NOT proved here.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

variable {Φ O W : Type*}

/-- E3 sufficiency: if the target family has at most as many elements as the
outcome space, an index generator covers it exactly.  The parameters are the
targets themselves (an upper bound on what any generator can do), sampling is
an injection into the outcomes, and the classical map is the retraction of
that injection, so no optimization, reachability or circuit assumption is
used.  A nonempty parameter universe `W` is only needed to define the
retraction off the image when the target family is empty. -/
theorem exists_exact_cover_of_card_le [Fintype O] [_decidableEqO : DecidableEq O] [_nonemptyW : Nonempty W]
    (T : Finset W) (hT : T.Nonempty) (h : T.card ≤ Fintype.card O) :
    ∃ (sample : {x // x ∈ T} → O) (g : O → W),
      ∀ t : {x // x ∈ T}, g (sample t) = (t : W) := by
  classical
  obtain ⟨t0, ht0⟩ := hT
  haveI : Nonempty {x // x ∈ T} := ⟨⟨t0, ht0⟩⟩
  have hcard : Fintype.card {x // x ∈ T} = T.card := Fintype.card_coe _
  set eT : {x // x ∈ T} ≃ Fin T.card := Fintype.equivFinOfCardEq hcard with heTdef
  set eO : O ≃ Fin (Fintype.card O) := Fintype.equivFin O with heOdef
  set sample : {x // x ∈ T} → O := fun t => eO.symm (Fin.castLE h (eT t)) with hsampledef
  have hinj : Function.Injective sample := by
    intro a b hab
    refine eT.injective ((Fin.strictMono_castLE h).injective ?_)
    exact eO.symm.injective hab
  refine ⟨sample, fun o => ((Function.invFun sample o : {x // x ∈ T}) : W), ?_⟩
  intro t
  exact congrArg Subtype.val (Function.leftInverse_invFun hinj t)

/-- E3 necessity: any generator (any parameter space, any sampling, any
classical map) that covers every target of `T` exactly forces `T.card` to be
at most the number of measurement outcomes.  This is E2 restated as a lower
bound. -/
theorem card_le_of_exact_cover [Fintype Φ] [Fintype O] [DecidableEq O]
    [DecidableEq W] (sample : Φ → O) (g : O → W) (T : Finset W)
    (hcover : ∀ t ∈ T, ∃ φ, g (sample φ) = t) : T.card ≤ Fintype.card O := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨t, htT, ht⟩ := exists_unmatched_of_card_lt sample g T hlt
  obtain ⟨φ, hφ⟩ := hcover t htT
  exact ht φ hφ

/-- E3, Boolean target models (necessity): covering all `2 ^ M` Boolean
parameter vectors exactly needs at least `2 ^ M` measurement outcomes,
whatever the trainable parameter count is. -/
theorem card_le_of_exact_cover_bool [Fintype Φ] [Fintype O] [DecidableEq O]
    (M : ℕ) (sample : Φ → O) (g : O → Fin M → Bool)
    (hcover : ∀ t : Fin M → Bool, ∃ φ, g (sample φ) = t) :
    2 ^ M ≤ Fintype.card O := by
  have hc : (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by
    rw [Finset.card_univ, Fintype.card_fun]; simp
  have h := card_le_of_exact_cover sample g Finset.univ (fun t _ => hcover t)
  rwa [hc] at h

/-- E3, Boolean target models (sufficiency): with at least `2 ^ M` outcomes
an index generator covers every Boolean target exactly. -/
theorem exists_exact_cover_all_bool_of_le [Fintype O] [DecidableEq O] (M : ℕ)
    (h : 2 ^ M ≤ Fintype.card O) :
    ∃ (sample : {t // t ∈ (Finset.univ : Finset (Fin M → Bool))} → O)
      (g : O → Fin M → Bool), ∀ t : Fin M → Bool, ∃ φ, g (sample φ) = t := by
  haveI : Nonempty (Fin M → Bool) := ⟨fun _ => false⟩
  have hc : (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by
    rw [Finset.card_univ, Fintype.card_fun]; simp
  have h' : (Finset.univ : Finset (Fin M → Bool)).card ≤ Fintype.card O := by
    rw [hc]; exact h
  obtain ⟨sample, g, hg⟩ := exists_exact_cover_of_card_le Finset.univ
    ⟨fun _ => false, Finset.mem_univ _⟩ h'
  exact ⟨sample, g, fun t => ⟨⟨t, Finset.mem_univ _⟩, hg ⟨t, Finset.mem_univ _⟩⟩⟩

/-- E3 threshold (single-outcome submodel): for `M` Boolean parameters (a
target family of size `2 ^ M`) exact representation is possible **exactly
when** the outcome space has at least `2 ^ M` elements; with `2 ^ k` outcomes
the Boolean model is exactly representable iff `2 ^ M ≤ 2 ^ k`.  This is a
statement about the submodel where one outcome selects one whole vector — it
is NOT the content of the source's `2 ^ ⌈log₂ m⌉ ≥ m`, which counts
coordinate slots of the probability-readout model of eq. (2) (see
`Readout.lean`).  The source's layer/depth assumption (polynomially many
layers in the qubit count) is an explicit hypothesis of its construction and
is deliberately not asserted here. -/
theorem exact_cover_bool_iff [Fintype O] [DecidableEq O] (M : ℕ) :
    2 ^ M ≤ Fintype.card O ↔
      ∃ (sample : {t // t ∈ (Finset.univ : Finset (Fin M → Bool))} → O)
        (g : O → Fin M → Bool), ∀ t : Fin M → Bool, ∃ φ, g (sample φ) = t := by
  constructor
  · exact exists_exact_cover_all_bool_of_le M
  · rintro ⟨sample, g, hcover⟩
    exact card_le_of_exact_cover_bool M sample g hcover

end Qatlib.QuantumParameterGeneration
