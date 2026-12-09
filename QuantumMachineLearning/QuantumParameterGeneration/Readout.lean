module

public import QuantumMachineLearning.QuantumParameterGeneration.Counting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
/-! Representation bridge for the source's probability-readout model.

2410.09846v2 §3.1 does NOT generate one full parameter vector per single
measurement outcome.  Equation (2) reads `G_b(|φ_i⟩, |⟨φ_i|ψ(θ)⟩|²) = a_i`
for every `i ≤ m`: each coordinate of the target vector is produced from the
measurement probability of its own basis slot, the mapper `G_b` carries its
own trainable parameters `b`, and `2 ^ ⌈log₂ m⌉ ≥ m` counts available
coordinate slots — not the cardinality of the family of generatable vectors.

Consequences formalized here:

* `readoutVec` is the faithful shape of that readout (per-slot mapper applied
  to per-slot probability).
* `card_readout_le_card_params` is the honest counting bound for this model:
  the emitted family is indexed by the trainable parameter space, so it is
  bounded by `Fintype.card Φ` when `Φ` is finite,
  NOT by the number of measurement outcomes.  This is why the `|O|`-bound of
  `Counting.card_output_le_card_outcomes` (the single-outcome submodel, where
  one outcome selects one whole vector) cannot be transported to the source
  model.
* `two_outcomes_three_vectors` is the three-angle witness of the review:
  a single-qubit `RY(θ)` (equation (1) at `N = 1`, amplitudes `cos(θ/2)`,
  `sin(θ/2)`) at `θ ∈ {0, π/2, π}` yields three pairwise distinct full
  probability vectors from a measurement basis with only two elements.

Here `G` is fixed throughout the parameter family. Jointly varying mapper
parameters is not modeled. The finite-space cardinality is not the number
of real trainable coordinates, and an infinite parameter domain alone does
not imply an infinite image. The abstract `p` need not be normalized; the
three-angle consumer uses explicit trigonometric probability vectors.

No accuracy, trainability or quantum-advantage statement is claimed here;
the earlier `Counting`/`Accuracy`/`Construction` results are retained
unchanged as results about the single-outcome submodel.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

variable {Φ O V : Type*}

/-- Source §3.1 eq. (2) readout shape: parameters `θ` give the measurement
probability `p θ o` of each basis slot; each slot passes through its own
mapper `G o` (the mapper's own trainable parameters `b` are abstracted into
the map family) and becomes one coordinate of the generated vector. -/
def readoutVec (p : Φ → O → ℝ) (G : O → ℝ → V) (θ : Φ) : O → V :=
  fun o => G o (p θ o)

/-- Honest counting bound of the probability-readout model: the family of
emitted vectors is indexed by the trainable parameter space, hence bounded by
`Fintype.card Φ` — not by the number `Fintype.card O` of measurement
outcomes (contrast `card_output_le_card_outcomes` for the single-outcome
submodel). -/
theorem card_readout_le_card_params [Fintype Φ] [DecidableEq (O → V)]
    (p : Φ → O → ℝ) (G : O → ℝ → V) :
    (Finset.univ.image (readoutVec p G)).card ≤ Fintype.card Φ :=
  Finset.card_image_le

/-- The three angles of the review, `θ ∈ {0, π/2, π}` (source eq. (1) at
`N = 1`: a single-qubit `RY(θ)`). -/
noncomputable def ryAngle : Fin 3 → ℝ :=
  fun θ => if θ = 0 then 0 else if θ = 1 then Real.pi / 2 else Real.pi

/-- Their measurement-probability vectors `(cos²(θ/2), sin²(θ/2))`. -/
noncomputable def ryProb : Fin 3 → Fin 2 → ℝ :=
  fun θ o => if o = 0 then (Real.cos (ryAngle θ / 2)) ^ 2
    else (Real.sin (ryAngle θ / 2)) ^ 2

theorem ryProb_zero_zero : ryProb 0 0 = 1 := by
  simp [ryProb, ryAngle]

theorem ryProb_one_zero : ryProb 1 0 = 1 / 2 := by
  have h1 : ryAngle 1 = Real.pi / 2 := by simp [ryAngle]
  have h2 : ryAngle 1 / 2 = Real.pi / 4 := by rw [h1, div_div]; norm_num
  have h3 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  simp only [ryProb, h2, h3]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem ryProb_two_zero : ryProb 2 0 = 0 := by
  have h1 : ryAngle 2 = Real.pi := by simp [ryAngle]
  have h2 : ryAngle 2 / 2 = Real.pi / 2 := by rw [h1]
  simp [ryProb, h2, Real.cos_pi_div_two]

/-- The three probability vectors are pairwise distinct (already at the
first coordinate: `1 ≠ 1/2 ≠ 0`). -/
theorem ryProb_injective : Function.Injective ryProb := by
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by rw [div_div]; norm_num
  have hq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  intro a b hab
  have h0 : ryProb a 0 = ryProb b 0 := congrFun hab 0
  fin_cases a <;> fin_cases b <;>
    simp_all [ryProb, ryAngle, hdiv, hq, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] <;>
    norm_num at h0

/-- Three-angle consumer: two measurement-basis elements already carry three
pairwise distinct full readout vectors, so the `|O|`-bound of the
single-outcome submodel (`card_output_le_card_outcomes`) does not transport
to the source's probability-readout model; the latter's family is bounded by
the trainable parameters (`card_readout_le_card_params`), not by `|O|`. -/
theorem two_outcomes_three_vectors :
    Fintype.card (Fin 2) < (Finset.univ.image (readoutVec ryProb (fun _ x => x))).card := by
  have h : readoutVec ryProb (fun _ x => x) = ryProb := rfl
  rw [h, Finset.card_image_of_injective _ ryProb_injective]
  simp

end Qatlib.QuantumParameterGeneration
