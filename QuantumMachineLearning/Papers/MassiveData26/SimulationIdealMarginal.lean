module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationIdealCoupling
import Mathlib.Tactic.FieldSimp

/-!

# The ideal active side as a conditioned product marginal

Uniform independent table draws, conditioned on encoding the actual
oracle, give the same law as a uniform valid pair. This identifies the
marginal in the simulation with the Bayes marginal of E.19.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Under independent uniform draws, the mass of the validity event is
the fraction of pairs in the support product which encode the oracle. -/
theorem orientedRectangle_validity_mass (situation : Bool) (oracle : Fin N → Bool)
    (A B : Finset task.SideTable) (hA : A.Nonempty) (hB : B.Nonempty) :
    (uniformOnSupport A hA).expect (rowLikelihood (uniformOnSupport B hB)
      (task.matchesOracle situation oracle)) =
      ((task.orientedRectangle situation oracle A B).card : ℝ) *
        ((A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹) := by
  let p := uniformOnSupport A hA
  let q := uniformOnSupport B hB
  let K := task.orientedRectangle situation oracle A B
  let E := task.matchesOracle situation oracle
  have he (a d : task.SideTable) :
      p.prob a * (if E a d then q.prob d else 0) =
        if (a, d) ∈ K then (A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ else 0 := by
    have hK : (a, d) ∈ K ↔ a ∈ A ∧ d ∈ B ∧ E a d := mem_orientedRectangle
    change (if a ∈ A then (A.card : ℝ)⁻¹ else 0) *
      (if E a d then (if d ∈ B then (B.card : ℝ)⁻¹ else 0) else 0) = _
    by_cases ha : a ∈ A <;> by_cases hd : d ∈ B <;> by_cases ho : E a d <;>
      simp [hK, ha, hd, ho]
  change p.expect (rowLikelihood q E) = _
  simp only [FinDist.expect, rowLikelihood, Finset.mul_sum]
  simp_rw [he]
  rw [← Fintype.sum_prod_type (fun z : task.SideTable × task.SideTable =>
    if z ∈ K then (A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ else 0)]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun z => z ∈ K) = K := by ext z; simp
  rw [hfilter, Finset.sum_const, nsmul_eq_mul]

/-- The ideal marginal is exactly the posterior of the independent uniform
supports given the validity event. -/
theorem FixedSimulationState.idealActiveLaw_eq_posterior (state : task.FixedSimulationState params S)
    (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty)
    (hpos : 0 < (uniformOnSupport state.active state.active_nonempty).expect
      (rowLikelihood (uniformOnSupport state.inactive state.inactive_nonempty)
        (task.matchesOracle state.situation oracle))) :
    state.idealActiveLaw oracle h =
      posteriorProductMarginal (uniformOnSupport state.active state.active_nonempty)
        (uniformOnSupport state.inactive state.inactive_nonempty)
        (task.matchesOracle state.situation oracle) hpos := by
  let A := state.active
  let B := state.inactive
  let p := uniformOnSupport A state.active_nonempty
  let q := uniformOnSupport B state.inactive_nonempty
  let K := task.orientedRectangle state.situation oracle A B
  let E := task.matchesOracle state.situation oracle
  let c := (A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹
  have hm : p.expect (rowLikelihood q E) = (K.card : ℝ) * c :=
    task.orientedRectangle_validity_mass _ _ _ _ state.active_nonempty state.inactive_nonempty
  have hc : c ≠ 0 := by
    have hA : (A.card : ℝ) ≠ 0 := by exact_mod_cast state.active_nonempty.card_pos.ne'
    have hB : (B.card : ℝ) ≠ 0 := by exact_mod_cast state.inactive_nonempty.card_pos.ne'
    exact mul_ne_zero (inv_ne_zero hA) (inv_ne_zero hB)
  have hz (a d : task.SideTable) : (uniformOnSupport K h).prob (a, d) =
      (p.prob a * (if E a d then q.prob d else 0)) / p.expect (rowLikelihood q E) := by
    have hK : (a, d) ∈ K ↔ a ∈ A ∧ d ∈ B ∧ E a d := mem_orientedRectangle
    rw [hm]
    change (if (a, d) ∈ K then (K.card : ℝ)⁻¹ else 0) =
      ((if a ∈ A then (A.card : ℝ)⁻¹ else 0) *
        (if E a d then (if d ∈ B then (B.card : ℝ)⁻¹ else 0) else 0)) / ((K.card : ℝ) * c)
    by_cases ha : a ∈ A <;> by_cases hd : d ∈ B <;> by_cases ho : E a d <;>
      simp only [hK, ha, hd, ho, and_true, and_false, ite_true, ite_false,
        zero_mul, mul_zero, zero_div]
    change (K.card : ℝ)⁻¹ = c / ((K.card : ℝ) * c)
    rw [mul_comm _ c, div_mul_eq_div_div, div_self hc, one_div]
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro a
  change (observe (uniformOnSupport K h) Prod.fst).prob a =
    p.prob a * rowLikelihood q E a / p.expect (rowLikelihood q E)
  rw [observe_mass, Fintype.sum_prod_type]
  have hs (x : task.SideTable) :
      (∑ y, if x = a then (uniformOnSupport K h).prob (x, y) else 0) =
        if x = a then p.prob a * rowLikelihood q E a / p.expect (rowLikelihood q E) else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [ite_true, hz, ← Finset.sum_div, ← Finset.mul_sum, rowLikelihood]
    · simp only [hx, ite_false, Finset.sum_const_zero]
  simp_rw [hs]
  simp

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
