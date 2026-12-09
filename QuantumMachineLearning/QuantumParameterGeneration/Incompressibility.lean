module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
/-! G10, inverse direction: an ℓ₁ covering obstruction on the Boolean cube.

This module is model-free: no circuit, no Born law, no sampling. Fix a
finite parameter-configuration space `ι` and any output family
`A : ι → (Fin M → ℝ)`. The Boolean cube `{0,1}^M ⊆ ℝ^M` (embedded by
`boolCube`) is pairwise at ℓ₁ distance ≥ 1. Hence, if `A` ε-covers every
corner with `2 ε < 1`, the corner index injects into `ι`, forcing
`2 ^ M ≤ Fintype.card ι`.

Consequences:

* `no_bitstring_cover_boolCube`: quantum parameters `φ` and mapper
  parameters `b` given as bit strings of total length `nφ + nb < M` cannot
  cover `{0,1}^M` to ℓ₁ error `1/4`. Reading: exponential-in-`M` targets
  require linear-in-`M` description bits, so any generator whose trainable
  parameters carry only `O(polylog M)` bits fails this accuracy on this
  family. This is a representation/covering obstruction only — it says
  nothing about structured target families, continuous parameter spaces
  (whose output families are not bounded by any finite counting), training
  dynamics, or classical-vs-quantum comparison.
* `card_le_of_hits_boolCube`: the general counting form, applicable to any
  readout family including the joint (φ, b) model of `Born.jointReadout`.

The Boolean-cube family is chosen as the explicit non-trivial target family
(binary weight vectors); the error norm is ℓ₁. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

/-- ℓ₁ distance between real vectors indexed by `Fin M`. -/
def l1dist {M : ℕ} (x y : Fin M → ℝ) : ℝ :=
  ∑ i, |x i - y i|

/-- The Boolean cube `{0,1}^M`, embedded as the `0/1` vectors of `ℝ^M`. -/
def boolCube {M : ℕ} (b : Fin M → Bool) : Fin M → ℝ :=
  fun i => if b i then 1 else 0

theorem abs_sub_triangle (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by
  have h := abs_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem l1dist_symm {M : ℕ} (x y : Fin M → ℝ) : l1dist x y = l1dist y x := by
  unfold l1dist
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

theorem l1dist_triangle {M : ℕ} (x y z : Fin M → ℝ) :
    l1dist x z ≤ l1dist x y + l1dist y z := by
  unfold l1dist
  calc ∑ i, |x i - z i| ≤ ∑ i, (|x i - y i| + |y i - z i|) :=
        Finset.sum_le_sum fun i _ => abs_sub_triangle (x i) (y i) (z i)
    _ = ∑ i, |x i - y i| + ∑ i, |y i - z i| := Finset.sum_add_distrib

/-- Distinct corners of the Boolean cube are at ℓ₁ distance at least `1`
(the distance is the Hamming distance). -/
theorem l1dist_boolCube_ge_one {M : ℕ} {b c : Fin M → Bool} (h : b ≠ c) :
    1 ≤ l1dist (boolCube b) (boolCube c) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : |boolCube b i - boolCube c i| = 1 := by
    by_cases hb : b i = true
    · have hc : c i = false := by
        cases hc : c i with
        | false => rfl
        | true => exact absurd (hb.trans hc.symm) hi
      unfold boolCube
      rw [hb, hc]
      norm_num
    · have hb' : b i = false := by
        cases hbb : b i with
        | false => rfl
        | true => exact absurd hbb hb
      have hc : c i = true := by
        cases hcc : c i with
        | false => exact absurd (hb'.trans hcc.symm) hi
        | true => rfl
      unfold boolCube
      rw [hb', hc]
      norm_num
  have hmem : i ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ i
  calc (1 : ℝ) = |boolCube b i - boolCube c i| := h1.symm
    _ ≤ |boolCube b i - boolCube c i| +
        ∑ j ∈ (Finset.univ.erase i), |boolCube b j - boolCube c j| :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ j, |boolCube b j - boolCube c j| :=
        Finset.add_sum_erase (Finset.univ : Finset (Fin M))
          (fun j => |boolCube b j - boolCube c j|) (a := i) hmem

/-- Covering obstruction, counting form: if a family `A` indexed by a finite
configuration space `ι` ε-covers every corner of the Boolean cube in ℓ₁ with
`2 ε < 1`, then `2 ^ M ≤ Fintype.card ι`. The corner-to-parameter map is
injective because two corners cannot share an ε-ball of radius below half
their mutual distance. -/
theorem card_le_of_hits_boolCube {ι : Type*} [Fintype ι] {M : ℕ}
    (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1)
    (hcover : ∀ b : Fin M → Bool, ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε) :
    2 ^ M ≤ Fintype.card ι := by
  classical
  choose f hf using hcover
  have hinj : Function.Injective f := by
    intro b c hab
    by_contra hne
    have h1 : 1 ≤ l1dist (boolCube b) (boolCube c) := l1dist_boolCube_ge_one hne
    have hb := hf b
    rw [l1dist_symm] at hb
    have hc := hf c
    rw [← hab] at hc
    have h2 : l1dist (boolCube b) (boolCube c)
        ≤ l1dist (boolCube b) (A (f b)) + l1dist (A (f b)) (boolCube c) :=
      l1dist_triangle _ _ _
    have h3 := h2.trans (add_le_add hb hc)
    linarith
  have h := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h

/-- G10 inverse direction, bitstring form: quantum parameters `φ` of `nφ`
bits and mapper parameters `b` of `nb` bits, with `nφ + nb < M`, leave some
corner of `{0,1}^M` at ℓ₁ distance strictly above `1/4` from every emitted
vector `G β i (p φ i)`. So `O(polylog M)` parameter bits cannot represent
this `M`-coordinate family at constant ℓ₁ accuracy: representing the cube
needs at least `M` parameter bits. -/
theorem no_bitstring_cover_boolCube {M nφ nb : ℕ} (hsum : nφ + nb < M)
    (p : (Fin nφ → Bool) → Fin M → ℝ)
    (G : (Fin nb → Bool) → Fin M → ℝ → ℝ) :
    ∃ b : Fin M → Bool, ∀ φ : Fin nφ → Bool, ∀ β : Fin nb → Bool,
      1 / 4 < l1dist (fun i => G β i (p φ i)) (boolCube b) := by
  by_contra hcon
  push Not at hcon
  have hcover : ∀ b : Fin M → Bool, ∃ x : (Fin nφ → Bool) × (Fin nb → Bool),
      l1dist (fun i => G x.2 i (p x.1 i)) (boolCube b) ≤ 1 / 4 := by
    intro b
    obtain ⟨φ, β, h⟩ := hcon b
    exact ⟨(φ, β), h⟩
  have hcard := card_le_of_hits_boolCube
    (A := fun x : (Fin nφ → Bool) × (Fin nb → Bool) => fun i => G x.2 i (p x.1 i))
    (by norm_num : (2 : ℝ) * (1 / 4) < 1) hcover
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] at hcard
  rw [← pow_add] at hcard
  have : M ≤ nφ + nb := (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard
  omega

end Qatlib.QuantumParameterGeneration
