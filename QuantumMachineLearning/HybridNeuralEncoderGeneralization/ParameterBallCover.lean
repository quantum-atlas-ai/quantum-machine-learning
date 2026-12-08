module

public import Qatlib.Foundations.MatrixGeometry.SphereNets.Packing
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cardinality of covers for bounded classical parameter sets

The centers may be chosen from any bounded feasible set. Rescaling gives the
unit-ball packing estimate in the locked Qatlib library. A largest finite
separated subset covers the original parameter set at the required radius.

-/

open scoped Classical
open Qatlib.Foundations.MatrixGeometry.SphereNets.Packing

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A separated finite parameter family fits in the volume ratio of the two relevant balls. -/
private theorem boundedPacking_card_le (s : Finset E) {R ε : ℝ}
    (hR : 0 < R) (he : 0 < ε) (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < dist x y) :
    (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E := by
  let e : E ↪ E :=
    ⟨fun x => R⁻¹ • x, fun x y h => by
      have hh := congrArg (fun z : E => R • z) h
      simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using hh⟩
  have heps : 0 < ε / R := div_pos he hR
  have hunit (x : E) (hx : x ∈ s.map e) : ‖x‖ ≤ 1 := by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    rw [← hyx]
    change ‖R⁻¹ • y‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    calc
      R⁻¹ * ‖y‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (hs y hy) (inv_nonneg.mpr hR.le)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hsep' (x : E) (hx : x ∈ s.map e) (y : E) (hy : y ∈ s.map e) (hne : x ≠ y) :
      ε / R ≤ ‖x - y‖ := by
    obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp hy
    rw [← hax, ← hby] at hne ⊢
    have hne' : a ≠ b := fun h => hne (congrArg e h)
    change ε / R ≤ ‖R⁻¹ • a - R⁻¹ • b‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    simpa only [div_eq_mul_inv, mul_comm R⁻¹] using
      mul_le_mul_of_nonneg_left (show ε ≤ ‖a - b‖ by
        simpa only [dist_eq_norm] using (hsep a ha b hb hne').le) (inv_nonneg.mpr hR.le)
  have h := separated_card_bound (s.map e) (ε / R) heps hunit hsep'
  rw [Finset.card_map] at h
  have hr : (1 + (ε / R) / 2) / ((ε / R) / 2) = 1 + 2 * R / ε := by
    field_simp [hR.ne', he.ne']
    ring
  simpa only [hr] using h

/-- A bounded feasible set has internal centers and a volumetric cardinality bound. -/
public theorem parameterBall_internal_cover (S : Set E) {R ε : ℝ}
    (hR : 0 ≤ R) (he : 0 < ε) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ s : Finset E, (∀ x ∈ s, x ∈ S) ∧
      (∀ x ∈ S, ∃ y ∈ s, dist x y ≤ ε) ∧
      (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E := by
  rcases hR.eq_or_lt with hR₀ | hRpos
  · have hall (x : E) (hx : x ∈ S) : x = 0 :=
      norm_le_zero_iff.mp ((hS x hx).trans_eq hR₀.symm)
    by_cases hS₀ : (0 : E) ∈ S
    · refine ⟨{0}, by simpa using hS₀, ?_, ?_⟩
      · intro x hx
        exact ⟨0, Finset.mem_singleton_self 0, by simpa [hall x hx] using he.le⟩
      · simp [← hR₀]
    · refine ⟨∅, by simp, ?_, by simp [← hR₀]⟩
      intro x hx
      exact (hS₀ (hall x hx ▸ hx)).elim
  let admissible (s : Finset E) :=
    (∀ x ∈ s, x ∈ S) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < dist x y
  let sizes (n : ℕ) : Prop := ∃ s, admissible s ∧ s.card = n
  let m := Nat.ceil ((1 + 2 * R / ε) ^ Module.finrank ℝ E)
  have hcard (s : Finset E) (hs : admissible s) :
      (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E :=
    boundedPacking_card_le s hRpos he (fun x hx => hS x (hs.1 x hx)) hs.2
  have hceil (s : Finset E) (hs : admissible s) : s.card ≤ m :=
    Nat.cast_le.mp ((hcard s hs).trans (Nat.le_ceil _))
  have hzero : sizes 0 := ⟨∅, ⟨by simp, by simp⟩, Finset.card_empty⟩
  obtain ⟨s, hs, hsize⟩ := Nat.findGreatest_spec (P := sizes) (Nat.zero_le m) hzero
  refine ⟨s, hs.1, ?_, hcard s hs⟩
  intro x hx
  by_contra! hfar
  have hxs : x ∉ s := fun h => (not_lt_of_ge he.le) (by simpa using hfar x h)
  have hins : admissible (insert x s) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs.1 y hy
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hax | ha'
      · subst a
        rcases Finset.mem_insert.mp hb with hbx | hb'
        · exact (hab hbx.symm).elim
        · exact hfar b hb'
      · rcases Finset.mem_insert.mp hb with hbx | hb'
        · subst b
          simpa only [dist_comm] using hfar a ha'
        · exact hs.2 a ha' b hb' hab
  have hmax := Nat.le_findGreatest (P := sizes) (hceil _ hins) ⟨insert x s, hins, rfl⟩
  rw [← hsize, Finset.card_insert_of_notMem hxs] at hmax
  exact (Nat.not_succ_le_self _) hmax

/-- One affine layer admits spectral-norm weight centers and Euclidean bias
centers with the exact input-width times output-width and output-width exponents. -/
public theorem affineLayer_parameter_covers (m n : ℕ) {S B η ξ : ℝ}
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hη : 0 < η) (hξ : 0 < ξ) :
    let U := EuclideanSpace ℝ (Fin m)
    let V := EuclideanSpace ℝ (Fin n)
    (∃ W : Finset (U →L[ℝ] V), (∀ a ∈ W, ‖a‖ ≤ S) ∧
      (∀ a : U →L[ℝ] V, ‖a‖ ≤ S → ∃ c ∈ W, ‖a - c‖ ≤ η) ∧
      (W.card : ℝ) ≤ (1 + 2 * S / η) ^ (m * n)) ∧
    (∃ b : Finset V, (∀ a ∈ b, ‖a‖ ≤ B) ∧
      (∀ a : V, ‖a‖ ≤ B → ∃ c ∈ b, ‖a - c‖ ≤ ξ) ∧
      (b.card : ℝ) ≤ (1 + 2 * B / ξ) ^ n) := by
  dsimp only
  let U := EuclideanSpace ℝ (Fin m)
  let V := EuclideanSpace ℝ (Fin n)
  let e : (U →ₗ[ℝ] V) ≃ₗ[ℝ] (U →L[ℝ] V) := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ (U →L[ℝ] V) := e.finiteDimensional
  have hd : Module.finrank ℝ (U →L[ℝ] V) = m * n := by
    rw [← e.finrank_eq, Module.finrank_linearMap]
    simp [U, V]
  constructor
  · obtain ⟨W, hc, hnet, hcard⟩ := parameterBall_internal_cover
      {a : U →L[ℝ] V | ‖a‖ ≤ S} hS hη (fun _ ha => ha)
    rw [hd] at hcard
    exact ⟨W, hc, fun a ha => by simpa only [dist_eq_norm] using hnet a ha, hcard⟩
  · obtain ⟨b, hc, hnet, hcard⟩ := parameterBall_internal_cover
      {a : V | ‖a‖ ≤ B} hB hξ (fun _ ha => ha)
    rw [show Module.finrank ℝ V = n from finrank_euclideanSpace_fin] at hcard
    exact ⟨b, hc, fun a ha => by simpa only [dist_eq_norm] using hnet a ha, hcard⟩

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
