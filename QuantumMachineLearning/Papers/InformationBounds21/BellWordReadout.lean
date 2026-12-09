module

public import QuantumMachineLearning.Papers.InformationBounds21.SinglePairBell
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Pairwise Bell readout for Pauli words

The input state is an arbitrary matrix on the whole qubit register.
Pairing the two copies qubit by qubit gives a single outcome record,
whose scores have the means in Eq. (E10) of arXiv:2101.02464v2
and Eq. (D6) of arXiv:2112.00778v1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open scoped BigOperators Matrix Kronecker

noncomputable section
@[expose] public section

/-- Whole-register computational labels indexed by the qubits. -/
abbrev BellRegister (n : ℕ) := Fin n → Fin 2

/-- The underlying Pauli word, using the same qubit order as the outcome record. -/
def pauliWord {n : ℕ} (a : Fin n → Fin 4) : Matrix (BellRegister n) (BellRegister n) ℂ :=
  fun i j => ∏ k, bellPauli (a k) (i k) (j k)

/-- One tensor product of Bell effects, evaluated in two-copy register order. -/
def bellWordEffect {n : ℕ} (o : Fin n → Bool × Bool) :
    Matrix (BellRegister n × BellRegister n) (BellRegister n × BellRegister n) ℂ :=
  fun i j => ∏ k, bellEffect (o k) (i.1 k, i.2 k) (j.1 k, j.2 k)

/-- Postprocessing for a requested Pauli word, using the same physical outcome record. -/
def bellWordScore {n : ℕ} (a : Fin n → Fin 4) (o : Fin n → Bool × Bool) : ℝ :=
  ∏ k, bellScore (a k) (o k)

/-- The full score is a sign even when the state is entangled across register coordinates. -/
theorem abs_bellWordScore {n : ℕ} (a : Fin n → Fin 4) (o : Fin n → Bool × Bool) :
    |bellWordScore a o| = 1 := by
  simp [bellWordScore, Finset.abs_prod, abs_bellScore]

/-- The tensor Bell measurement resolves the tensor square of every Pauli word with the
corresponding signed weights. -/
theorem bellWordEffect_signed_resolution {n : ℕ} (a : Fin n → Fin 4) :
    (∑ o, (bellWordScore a o : ℂ) • bellWordEffect o) = pauliWord a ⊗ₖ pauliWord a := by
  ext i j
  let term : Fin n → Bool × Bool → ℂ :=
    fun k o => (bellScore (a k) o : ℂ) * bellEffect o (i.1 k, i.2 k) (j.1 k, j.2 k)
  calc
    _ = ∑ o : Fin n → Bool × Bool, ∏ k, term k (o k) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bellWordScore,
        Complex.ofReal_prod, bellWordEffect, ← Finset.prod_mul_distrib, term]
    _ = ∏ k, ∑ o, term k o := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset (Bool × Bool)))
          (f := term)).symm
    _ = _ := by
      change (∏ k, ∑ o, term k o) =
        (∏ k, bellPauli (a k) (i.1 k) (j.1 k)) * ∏ k, bellPauli (a k) (i.2 k) (j.2 k)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have h := congrArg (fun B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
        B (i.1 k, i.2 k) (j.1 k, j.2 k)) (bellEffect_signed_resolution (a k))
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, term] using h

/-- The unsigned sum of the Bell measurement effects is the identity on the two-copy register. -/
theorem sum_bellWordEffect (n : ℕ) :
    (∑ o : Fin n → Bool × Bool, bellWordEffect o) = 1 := by
  classical
  have hId : pauliWord (fun _ : Fin n => (0 : Fin 4)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [pauliWord, bellPauli]
    · have hne : ∃ k, i k ≠ j k := by simpa only [funext_iff, not_forall] using h
      obtain ⟨k, hk⟩ := hne
      rw [Matrix.one_apply_ne h]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [bellPauli, hk])
  have h := bellWordEffect_signed_resolution (fun _ : Fin n => (0 : Fin 4))
  rw [hId, Matrix.one_kronecker_one] at h
  simpa [bellWordScore, bellScore] using h

/-- A word in the local Pauli matrices is Hermitian on the whole register. -/
theorem pauliWord_conjTranspose {n : ℕ} (a : Fin n → Fin 4) : (pauliWord a)ᴴ = pauliWord a := by
  ext i j
  change starRingEnd ℂ (∏ k, bellPauli (a k) (j k) (i k)) =
    ∏ k, bellPauli (a k) (i k) (j k)
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B (i k) (j k))
    (bellPauli_conjTranspose (a k))

/-- The common readout yields the squared one-copy expectation for every Pauli word. -/
theorem bellWord_signed_mean {n : ℕ} (ρ : Matrix (BellRegister n) (BellRegister n) ℂ)
    (a : Fin n → Fin 4) :
    (∑ o, (bellWordScore a o : ℂ) * twoCopyWeight ρ (bellWordEffect o)) =
      Matrix.trace (pauliWord a * ρ) ^ 2 :=
  twoCopyWeight_signed_sum ρ (pauliWord a) bellWordEffect (bellWordScore a)
    (bellWordEffect_signed_resolution a)

end
end
end QuantumMachineLearning.Papers.InformationBounds21
