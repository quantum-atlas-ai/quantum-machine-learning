module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic

/-!
# Bounded interaction ownership and single-mark projection

The density inequalities are equivalent to assigning each edge to a distinct
copy of an incident bit. Taking coefficient one of the marked Walsh polynomial
extracts exactly those sample terms that contain one mark.

-/

open scoped BigOperators Polynomial

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The permitted load is feasible precisely when all subfamilies satisfy the density bound. -/
public theorem bounded_assignment_iff {E V : Type*} [Finite E] [DecidableEq V]
    (edge : E → Finset V) (a : ℕ) :
    (∀ F : Finset E, F.card ≤ (F.biUnion edge).card * a) ↔
    ∃ owner : E → V × Fin a, Function.Injective owner ∧ ∀ e, (owner e).1 ∈ edge e := by
  classical
  let slots : E → Finset (V × Fin a) := fun e => (edge e).product Finset.univ
  have hslots (F : Finset E) : F.biUnion slots = (F.biUnion edge).product Finset.univ := by
    ext i
    simp [slots, Finset.mem_biUnion, Finset.mem_product]
  have hcard (F : Finset E) : (F.biUnion slots).card = (F.biUnion edge).card * a := by
    rw [hslots, Finset.product_eq_sprod, Finset.card_product]
    simp
  rw [← show (∀ F : Finset E, F.card ≤ (F.biUnion slots).card) ↔
      (∀ F : Finset E, F.card ≤ (F.biUnion edge).card * a) by simp_rw [hcard]]
  simpa [slots, Finset.mem_product] using
    (Finset.all_card_le_biUnion_card_iff_existsInjective' slots)

/-- The scalar polynomial after assigning marks a common noise mean. -/
@[expose] public noncomputable def markedPolynomial {E V : Type*} [DecidableEq V]
    (active : Finset E) (edge : E → Finset V) (marks : Finset V) (value : E → ℝ) :
    Polynomial ℝ :=
  ∑ e ∈ active, Polynomial.monomial ((edge e) ∩ marks).card (value e)

/-- Its first-order coefficient directly extracts the signed mixed-order terms with one mark. -/
public theorem coefficient_one_marked {E V : Type*} [DecidableEq V]
    (active : Finset E) (edge : E → Finset V) (marks : Finset V) (value : E → ℝ) :
    (markedPolynomial active edge marks value).coeff 1 =
      ∑ e ∈ active, if ((edge e) ∩ marks).card = 1 then value e else 0 := by
  classical
  simp [markedPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
