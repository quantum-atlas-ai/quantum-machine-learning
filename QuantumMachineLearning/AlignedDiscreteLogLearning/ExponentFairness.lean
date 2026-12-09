module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.GroupModel
public import Mathlib.Tactic.FieldSimp

/-!

# Fairness of the half-exponent bit

An odd-prime group has even exponent modulus.  The explicit equivalence below
separates a canonical exponent into its half-exponent bit and an independent
lower-half residue.  Transporting the product law along this equivalence proves
that the uniform exponent has exactly the required fair-bit marginal.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

noncomputable section
@[expose] public section

namespace PrimeGroup

/-- A first-coordinate event has its original mass in an independent pair law. -/
theorem independentPair_eventMass_left {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (event : X → Prop) [DecidablePred event] :
    eventMass (p.independentPair q) (fun xy => event xy.1) = eventMass p event := by
  simp only [eventMass, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : event x
  · simp only [hx, ite_true, FinDist.independentPair_sum_left]
  · simp [hx]

/-- The exponent modulus of an odd-prime group is even. -/
theorem modulus_even (G : PrimeGroup) : Even G.modulus := by
  have hp := G.hp
  obtain ⟨k, hk⟩ := G.prime.odd_of_ne_two (by omega)
  refine ⟨k, ?_⟩
  dsimp [modulus]
  omega

/-- The two half-moduli add up to the full exponent modulus. -/
theorem half_add_half (G : PrimeGroup) : G.modulus / 2 + G.modulus / 2 = G.modulus := by
  obtain ⟨k, hk⟩ := G.modulus_even
  omega

/-- The half-modulus is positive. -/
theorem half_pos (G : PrimeGroup) : 0 < G.modulus / 2 := by
  have hp := G.hp
  have h := G.half_add_half
  dsimp [modulus] at *
  omega

/-- The positive half-modulus is nonzero. -/
instance neZeroHalfModulus (G : PrimeGroup) : NeZero (G.modulus / 2) where
  out := by
    have h := G.half_pos
    omega

/-- Map a canonical exponent to its half bit and lower-half residue. -/
def exponentHalfTo (G : PrimeGroup) (r : Fin G.modulus) : Bool × Fin (G.modulus / 2) :=
  if h : r.val < G.modulus / 2 then
    (false, ⟨r.val, h⟩)
  else
    (true, ⟨r.val - G.modulus / 2, by
      have hr := r.isLt
      have hm := G.half_add_half
      omega⟩)

/-- Reassemble a half bit and a lower-half residue into a canonical exponent. -/
def exponentHalfInv (G : PrimeGroup) (pair : Bool × Fin (G.modulus / 2)) : Fin G.modulus :=
  match pair with
  | (false, r) => ⟨r.val, by
      have hr := r.isLt
      have hm := G.half_add_half
      have hp := G.half_pos
      omega⟩
  | (true, r) => ⟨r.val + G.modulus / 2, by
      have hr := r.isLt
      have hm := G.half_add_half
      omega⟩

/-- Split a canonical exponent into its fair half bit and a lower-half residue. -/
def exponentHalfEquiv (G : PrimeGroup) : Fin G.modulus ≃ Bool × Fin (G.modulus / 2) where
  toFun := G.exponentHalfTo
  invFun := G.exponentHalfInv
  left_inv r := by
    by_cases h : r.val < G.modulus / 2
    · simp [exponentHalfTo, exponentHalfInv, h]
    · simp [exponentHalfTo, exponentHalfInv, h]
      apply Fin.ext
      dsimp
      omega
  right_inv pair := by
    rcases pair with ⟨b, r⟩
    cases b
    · have hr := r.isLt
      simp [exponentHalfTo, exponentHalfInv, hr]
    · have hr := r.isLt
      have hm := G.half_add_half
      have hnot : ¬ r.val + G.modulus / 2 < G.modulus / 2 := by omega
      simp [exponentHalfTo, exponentHalfInv, hnot]

/-- The first component of the explicit split is precisely the hidden half-exponent bit. -/
theorem hiddenBit_eq_exponentHalfEquiv_fst (G : PrimeGroup) (r : Fin G.modulus) :
    G.hiddenBit r = (G.exponentHalfEquiv r).1 := by
  by_cases h : r.val < G.modulus / 2
  · have hn : ¬ G.modulus / 2 ≤ r.val := by omega
    simp [hiddenBit, exponentHalfEquiv, exponentHalfTo, h, hn]
  · have hn : G.modulus / 2 ≤ r.val := by omega
    simp [hiddenBit, exponentHalfEquiv, exponentHalfTo, h, hn]

/-- Uniform exponents are exactly a fair half bit paired with an independent
uniform lower-half residue, transported by `exponentHalfEquiv`. -/
theorem uniformFin_eq_relabel_exponentHalf (G : PrimeGroup) :
    uniformFin G.modulus =
      relabel G.exponentHalfEquiv.symm
        (FinDist.independentPair fairBit (uniformFin (G.modulus / 2))) := by
  apply FinDist.ext
  intro r
  have hm : G.modulus = 2 * (G.modulus / 2) := by
    have hsum := G.half_add_half
    omega
  have hmr : (G.modulus : ℝ) = 2 * (G.modulus / 2 : ℕ) := by exact_mod_cast hm
  have hp : (0 : ℝ) < (G.modulus / 2 : ℕ) := by exact_mod_cast G.half_pos
  simp only [uniformFin, relabel, Equiv.symm_symm, FinDist.independentPair, fairBit]
  rw [hmr]
  field_simp [ne_of_gt hp]

/-- Either value of the hidden half-exponent bit has probability exactly one half. -/
theorem eventMass_hiddenBit (G : PrimeGroup) (b : Bool) :
    eventMass (uniformFin G.modulus) (fun r => G.hiddenBit r = b) = 1 / 2 := by
  rw [uniformFin_eq_relabel_exponentHalf, relabel_eventMass]
  simp only [hiddenBit_eq_exponentHalfEquiv_fst, Equiv.apply_symm_apply]
  rw [independentPair_eventMass_left fairBit (uniformFin (G.modulus / 2))
    (fun bit : Bool => bit = b)]
  cases b <;> norm_num [eventMass, fairBit, Fintype.sum_bool] <;> decide

end PrimeGroup
end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
