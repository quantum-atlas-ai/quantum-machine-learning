module

public import QuantumMachineLearning.QuantumParameterGeneration.Readout
public import QuantumMachineLearning.QuantumParameterGeneration.Incompressibility
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
/-! G4: an explicit Born law and the joint (φ, b) parameter family.

Round 1 formalized the source's readout shape abstractly (`Readout.readoutVec`,
`Readout.ryProb`). This module connects it to an explicit legal circuit:

* `bornProb U` is the Born law of a matrix `U` acting on the all-zero input
  (slot `0`): `p i = |U i 0|²`.
* `sum_bornProb_eq_one`: if `Uᴴ * U = 1` then the Born vector is normalized.
* `ryMat θ` is the single-qubit `RY(θ)`; `ryMat_isUnitary` is its unitarity
  certificate and `bornProb_ryMat_ryAngle` shows the three-angle witness of
  round 1 (`Readout.ryProb`) is exactly the Born family of `ryMat` — so the
  non-transport consumer `three_born_vectors` now runs on a legal circuit.
* `jointReadout p idx G` is the joint-parameter readout `a i (φ, β) =
  G β i (p φ (idx i))`, where `idx` maps the `M` output coordinates into the
  `2 ^ N` measurement slots (`M ≤ 2 ^ N`); `card_joint_readout_le` is the
  honest joint bound `≤ card Φ * card B` — not `card Φ` alone and never a
  bound by the number of outcomes. This is a bound on parameter
  *configurations*; it is vacuous for infinite (e.g. continuous) parameter
  spaces, and the number of configurations is not the number of real
  trainable coordinates.
* `no_joint_readout_cover_boolCube`: combining the joint family with the G10
  covering obstruction — an ε-cover of the Boolean cube with `2 ε < 1`
  forces `2 ^ M ≤ card Φ * card B`.

No sampling model, accuracy guarantee or quantum-advantage claim is made
here; shots, estimation and materialization costs live in `Estimation`. -/

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace Qatlib.QuantumParameterGeneration

section Born

variable {M : ℕ}

/-- Born law of a matrix `U` prepared on the all-zero input (slot `0`):
the probability of outcome slot `i` is `|U i 0|²`. -/
def bornProb [NeZero M] (U : Matrix (Fin M) (Fin M) ℂ) : Fin M → ℝ :=
  fun i => (U i 0).normSq

/-- A unitary matrix has a normalized Born vector (column isometry). -/
theorem sum_bornProb_eq_one [NeZero M] (U : Matrix (Fin M) (Fin M) ℂ)
    (hU : Uᴴ * U = 1) :
    ∑ i, bornProb U i = 1 := by
  have h00 : (Uᴴ * U) 0 0 = 1 := by
    rw [hU]; simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h00
  have hcast : ∀ k : Fin M, ((U k 0).normSq : ℂ) = star (U k 0) * U k 0 := by
    intro k
    rw [Complex.star_def]
    exact Complex.normSq_eq_conj_mul_self
  have h2 : Complex.ofReal (∑ k, (U k 0).normSq) = Complex.ofReal 1 := by
    rw [Complex.ofReal_one, Complex.ofReal_sum]
    rw [Finset.sum_congr rfl fun k _ => hcast k]
    exact h00
  exact Complex.ofReal_injective h2

end Born

section RY

/-- The single-qubit rotation `RY(θ)`, as a `2×2` complex matrix. -/
noncomputable def ryMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then (Real.cos (θ / 2) : ℂ)
    else if i = 1 ∧ j = 0 then (Real.sin (θ / 2) : ℂ)
    else if i = 0 ∧ j = 1 then (-(Real.sin (θ / 2) : ℂ))
    else (Real.cos (θ / 2) : ℂ)

theorem ryMat_0_0 (θ : ℝ) : ryMat θ 0 0 = (Real.cos (θ / 2) : ℂ) := by
  simp [ryMat]

theorem ryMat_1_0 (θ : ℝ) : ryMat θ 1 0 = (Real.sin (θ / 2) : ℂ) := by
  simp [ryMat]

theorem ryMat_0_1 (θ : ℝ) : ryMat θ 0 1 = -(Real.sin (θ / 2) : ℂ) := by
  simp [ryMat]

theorem ryMat_1_1 (θ : ℝ) : ryMat θ 1 1 = (Real.cos (θ / 2) : ℂ) := by
  simp [ryMat]

/-- `star` of a real-coerced complex number is itself. -/
theorem star_ofReal (r : ℝ) : (star (r : ℂ)) = (r : ℂ) := by
  rw [Complex.star_def]
  exact Complex.conj_ofReal r

/-- Legality certificate: `ryMat θ` is unitary. -/
theorem ryMat_isUnitary (θ : ℝ) : (ryMat θ)ᴴ * ryMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply,
      ryMat_0_0, ryMat_0_1, ryMat_1_0, ryMat_1_1,
      if_true, star_neg, star_ofReal,
      neg_neg, neg_mul, mul_neg]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_eq_one]
    linear_combination Real.sin_sq_add_cos_sq (θ / 2)
  · norm_num
    ring
  · norm_num
    ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_eq_one]
    linear_combination Real.sin_sq_add_cos_sq (θ / 2)

theorem bornProb_ryMat_zero (θ : ℝ) :
    bornProb (ryMat θ) 0 = (Real.cos (θ / 2)) ^ 2 := by
  rw [bornProb, ryMat_0_0, Complex.normSq_ofReal, pow_two]

theorem bornProb_ryMat_one (θ : ℝ) :
    bornProb (ryMat θ) 1 = (Real.sin (θ / 2)) ^ 2 := by
  rw [bornProb, ryMat_1_0, Complex.normSq_ofReal, pow_two]

/-- The round-1 three-angle witness `ryProb` is exactly the Born family of
the legal circuit `ryMat` at the three angles. -/
theorem bornProb_ryMat_ryAngle (t : Fin 3) :
    bornProb (ryMat (ryAngle t)) = ryProb t := by
  funext o
  by_cases ho : o = 0
  · rw [ho, bornProb_ryMat_zero]
    rfl
  · have hval : o.val = 1 := by
      have h1 : o.val < 2 := o.isLt
      have h2 : o.val ≠ 0 := by
        intro h
        exact ho (Fin.val_injective h)
      omega
    have ho1 : o = 1 := Fin.val_injective hval
    rw [ho1, bornProb_ryMat_one]
    simp [ryProb]

/-- Non-transport consumer on a legal circuit: the two-element measurement
basis still carries three pairwise distinct full Born readout vectors, so the
`|O|`-bound of the single-outcome submodel does not transport to the
probability-readout model (`Readout.card_readout_le_card_params` is the
honest bound). -/
theorem three_born_vectors :
    Fintype.card (Fin 2) <
      (Finset.univ.image
        (readoutVec (fun t => bornProb (ryMat (ryAngle t))) (fun _ x => x))).card := by
  have h : (fun t => bornProb (ryMat (ryAngle t))) = ryProb :=
    funext bornProb_ryMat_ryAngle
  simp only [h]
  exact two_outcomes_three_vectors

end RY

section Joint

variable {Φ B : Type*} {N M : ℕ}

/-- Joint-parameter readout of G4: coordinates `i : Fin M` read their value
from slot `idx i` of the Born distribution configured by `φ`, through the
mapper configured by `β`: `a i (φ, β) = G β i (p φ (idx i))`. -/
def jointReadout (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin M → Fin (2 ^ N))
    (G : B → Fin M → ℝ → ℝ) : Φ × B → Fin M → ℝ :=
  fun x i => G x.2 i (p x.1 (idx i))

/-- Honest joint bound: the emitted family is indexed by parameter
configurations `(φ, β)`, hence bounded by `card Φ * card B` — neither by
`card Φ` alone nor by the number `2 ^ N` of measurement slots. Vacuous for
infinite parameter spaces; counts configurations, not real coordinates. -/
theorem card_joint_readout_le [Fintype Φ] [Fintype B] [DecidableEq (Fin M → ℝ)]
    (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin M → Fin (2 ^ N)) (G : B → Fin M → ℝ → ℝ) :
    (Finset.univ.image (jointReadout p idx G)).card ≤ Fintype.card Φ * Fintype.card B := by
  rw [← Fintype.card_prod]
  exact Finset.card_image_le

/-- G4 + G10 bridge: if a slot-indexed joint readout family ε-covers the
Boolean cube in ℓ₁ with `2 ε < 1`, then `2 ^ M ≤ card Φ * card B`.
Contrapositive reading: with fewer parameter configurations than corners, no
assignment of trainable parameters and mappers covers `{0,1}^M` to that
accuracy — a representation obstruction, independent of training. -/
theorem no_joint_readout_cover_boolCube [Fintype Φ] [Fintype B]
    (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin M → Fin (2 ^ N)) (G : B → Fin M → ℝ → ℝ)
    {ε : ℝ} (hε : 2 * ε < 1)
    (hcover : ∀ b : Fin M → Bool, ∃ φ : Φ, ∃ β : B,
      l1dist (jointReadout p idx G (φ, β)) (boolCube b) ≤ ε) :
    2 ^ M ≤ Fintype.card Φ * Fintype.card B := by
  have hc : ∀ b : Fin M → Bool, ∃ x : Φ × B,
      l1dist (jointReadout p idx G x) (boolCube b) ≤ ε := by
    intro b
    obtain ⟨φ, β, h⟩ := hcover b
    exact ⟨(φ, β), h⟩
  have h := card_le_of_hits_boolCube (A := jointReadout p idx G) hε hc
  rwa [Fintype.card_prod] at h

end Joint

/-- The complete faithful-readout bridge of G4, assembled from the original
Born, RY and joint-family proofs. The finite bound counts joint parameter
configurations, not continuous trainable coordinates; no statistical or
training conclusion is added. -/
theorem faithful_born_readout_bridge {Φ B : Type*} [Fintype Φ] [Fintype B]
    {N M : ℕ} [DecidableEq (Fin M → ℝ)]
    (U : Φ → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (hU : ∀ φ, (U φ)ᴴ * U φ = 1)
    (idx : Fin M → Fin (2 ^ N)) (G : B → Fin M → ℝ → ℝ) :
    (∀ φ, ∑ i, bornProb (U φ) i = 1) ∧
    (∀ φ β i, jointReadout (fun φ => bornProb (U φ)) idx G (φ, β) i =
      G β i (bornProb (U φ) (idx i))) ∧
    ((Finset.univ.image (jointReadout (fun φ => bornProb (U φ)) idx G)).card ≤
      Fintype.card Φ * Fintype.card B) ∧
    (∀ θ : ℝ, (ryMat θ)ᴴ * ryMat θ = 1) ∧
    (∀ t : Fin 3, bornProb (ryMat (ryAngle t)) = ryProb t) ∧
    (Fintype.card (Fin 2) < (Finset.univ.image
      (readoutVec (fun t => bornProb (ryMat (ryAngle t))) (fun _ x => x))).card) := by
  exact ⟨fun φ => sum_bornProb_eq_one (U φ) (hU φ), fun _ _ _ => rfl,
    card_joint_readout_le _ _ _, ryMat_isUnitary, bornProb_ryMat_ryAngle,
    three_born_vectors⟩

end Qatlib.QuantumParameterGeneration
