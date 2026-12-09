module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalConditioning
import Mathlib.Tactic.Ring

/-!
# A finite observation tower from joint moments

In the reduction to a reference sample in equation (71) of
arXiv:2604.07639v2, the history and the future payoff interact through a
cross-multiplied identity at each reference value. The finite tower here
turns that identity into the corresponding statement about conditional
expectations, including impossible reference values.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_mass)
open scoped BigOperators Classical

noncomputable section
public section

/-- The mass of an observation times a posterior expectation is the
unconditional expectation of the payoff restricted to that observation. -/
theorem observation_fiber_weighted_expect {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (read : X → Y) (y : Y) (f : X → ℝ) :
    (observe p read).prob y * (observationFiberLaw p read y).expect f =
      p.expect (fun x => if read x = y then f x else 0) := by
  unfold FinDist.expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, observation_fiber_weighted_prob]
  by_cases hx : read x = y <;> simp [hx]

/-- If the joint payoff factors at every reference value, the expected
payoff conditional on the history is obtained by averaging the reference
posterior with the actual reference law conditional on the history. -/
theorem observation_fiber_expect_of_reference_moments
    {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    (p : FinDist X) (history : X → Y) (reference : X → R)
    (y : Y) (f : X → ℝ) (hy : (observe p history).prob y ≠ 0)
    (hmom : ∀ r : R,
      p.expect (fun x => if history x = y ∧ reference x = r then f x else 0) *
          (observe p reference).prob r =
        p.expect (fun x => if history x = y ∧ reference x = r then (1 : ℝ) else 0) *
          p.expect (fun x => if reference x = r then f x else 0)) :
    (observationFiberLaw p history y).expect f =
      (observe (observationFiberLaw p history y) reference).expect
        (fun r => (observationFiberLaw p reference r).expect f) := by
  let py := (observe p history).prob y
  let posterior := observationFiberLaw p history y
  let q := observe posterior reference
  let pay (r : R) := (observationFiberLaw p reference r).expect f
  let restricted (r : R) (g : X → ℝ) :=
    p.expect (fun x => if history x = y ∧ reference x = r then g x else 0)
  have hmass (r : R) : py * q.prob r = restricted r (fun _ => 1) := by
    have hq : q.prob r = posterior.expect (fun x => if reference x = r then (1 : ℝ) else 0) := by
      rw [show q = observe posterior reference from rfl, observe_mass]
      unfold FinDist.expect
      apply Finset.sum_congr rfl
      intro x _
      by_cases hr : reference x = r <;> simp [hr]
    rw [hq]
    change (observe p history).prob y * (observationFiberLaw p history y).expect _ = _
    rw [observation_fiber_weighted_expect]
    apply congrArg p.expect
    funext x
    by_cases hxy : history x = y <;> simp [hxy]
  have hpoint (r : R) : restricted r f = (py * q.prob r) * pay r := by
    by_cases hr : (observe p reference).prob r = 0
    · have hz (g : X → ℝ) : restricted r g = 0 := by
        have h := observation_fiber_weighted_expect p reference r
          (fun x => if history x = y then g x else 0)
        rw [hr, zero_mul] at h
        refine (congrArg p.expect ?_).trans h.symm
        funext x
        by_cases hh : history x = y <;> by_cases href : reference x = r <;> simp [hh, href]
      rw [hz f, hmass, hz, zero_mul]
    · apply mul_right_cancel₀ hr
      calc
        _ = restricted r (fun _ => 1) * p.expect (fun x => if reference x = r then f x else 0) :=
          hmom r
        _ = _ := by
          rw [← hmass, ← observation_fiber_weighted_expect]
          change (py * q.prob r) * ((observe p reference).prob r * pay r) = _
          ring
  change posterior.expect f = q.expect pay
  apply mul_left_cancel₀ hy
  calc
    _ = p.expect (fun x => if history x = y then f x else 0) :=
      observation_fiber_weighted_expect p history y f
    _ = ∑ r, restricted r f := by
      unfold restricted FinDist.expect
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      congr 1
      by_cases hxy : history x = y
      · simp [hxy, eq_comm]
      · simp [hxy]
    _ = _ := by
      unfold FinDist.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [hpoint, mul_assoc]

end
end
end QuantumMachineLearning.Papers.MassiveData26
