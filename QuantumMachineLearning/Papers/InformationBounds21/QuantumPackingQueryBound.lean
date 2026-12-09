module

public import QuantumMachineLearning.Papers.InformationBounds21.PauliDepolarization
public import Mathlib.Analysis.Matrix.Order
import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
import Mathlib.Tactic.Ring

/-!
# A dimension bound for quantum learning queries

This gives the query lower bound of Appendix C.1 on a finite model of
sequential quantum queries with a retained memory. The proof uses
Pauli depolarization and positive-semidefinite order to bound guessing
probability. It does not require a quantum entropy library.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint word_unitary)
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- Joint output and memory matrices after a query. -/
abbrev QueryMemoryMatrix (n : ℕ) (R : Type*) := Matrix (Reg n × R) (Reg n × R) ℂ

variable {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]

/-- A returned-register Pauli acting trivially on the memory. -/
def returnedPauli (R : Type*) [DecidableEq R] (a : Fin n → Fin 4) : QueryMemoryMatrix n R :=
  pauliWord a ⊗ₖ (1 : Matrix R R ℂ)

omit [Fintype R] in
private theorem returnedPauli_adjoint (a : Fin n → Fin 4) :
    (returnedPauli R a)ᴴ = returnedPauli R a := by
  simp only [returnedPauli, conjTranspose_kronecker, conjTranspose_one, word_adjoint]

private theorem returnedPauli_sq (a : Fin n → Fin 4) :
    returnedPauli R a * returnedPauli R a = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (word_unitary a)
  rw [Matrix.star_eq_conjTranspose, word_adjoint] at h
  rw [returnedPauli, ← mul_kronecker_mul, h, one_mul, one_kronecker_one]

/-- Completely depolarize the returned register and preserve the memory. -/
def averageReturnedPauli (n : ℕ) (R : Type*) [Fintype R] [DecidableEq R] :
    QueryMemoryMatrix n R →ₗ[ℂ] QueryMemoryMatrix n R :=
  ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → Fin 4,
    (LinearMap.mulRight ℂ (returnedPauli R a)).comp (LinearMap.mulLeft ℂ (returnedPauli R a))

theorem averageReturnedPauli_apply (A : QueryMemoryMatrix n R) :
    averageReturnedPauli n R A = ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → Fin 4,
      returnedPauli R a * A * returnedPauli R a := by
  simp only [averageReturnedPauli, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

private theorem pauliConjugate_pos (A : QueryMemoryMatrix n R) (hA : A.PosSemidef)
    (a : Fin n → Fin 4) : (returnedPauli R a * A * returnedPauli R a).PosSemidef := by
  simpa only [returnedPauli_adjoint] using hA.mul_mul_conjTranspose_same (returnedPauli R a)

/-- The actual joint state is bounded by the average multiplied by the square
of the return dimension. The identity word is one summand in the average. -/
theorem le_scaled_averageReturnedPauli (A : QueryMemoryMatrix n R) (hA : A.PosSemidef) :
    A ≤ ((4 : ℂ) ^ n) • averageReturnedPauli n R A := by
  classical
  let a₀ : Fin n → Fin 4 := fun _ => 0
  let f (a : Fin n → Fin 4) := returnedPauli R a * A * returnedPauli R a
  have h0 : f a₀ = A := by
    change returnedPauli R a₀ * A * returnedPauli R a₀ = A
    have hI : pauliWord a₀ = 1 := by
      ext i j
      simp only [pauliWord, a₀, Qatlib.Concepts.GateVocabulary.GateVocab.pauliBool,
        Fin.val_zero, ite_true, Matrix.one_apply, Fintype.prod_boole, funext_iff]
      split_ifs <;> rfl
    simp [returnedPauli, hI]
  rw [averageReturnedPauli_apply, smul_smul, mul_inv_cancel₀ (by positivity : (4 : ℂ) ^ n ≠ 0),
    one_smul, Matrix.le_iff]
  change ((∑ a, f a) - A).PosSemidef
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ a₀), h0, add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ (fun a _ => pauliConjugate_pos A hA a)

/-- Two bipartite outputs with the same memory marginal have the same
depolarized reference state. -/
theorem averageReturnedPauli_eq_of_memory {A B : QueryMemoryMatrix n R}
    (h : ∀ r s, (returnedRegisterBlock A r s).trace = (returnedRegisterBlock B r s).trace) :
    averageReturnedPauli n R A = averageReturnedPauli n R B := by
  have he : (fun r s => (returnedRegisterBlock A r s).trace) =
      (fun r s => (returnedRegisterBlock B r s).trace) := funext fun r => funext (h r)
  rw [averageReturnedPauli_apply, averageReturnedPauli_apply]
  simp only [returnedPauli]
  rw [returnedRegister_pauli_conjugate_sum, returnedRegister_pauli_conjugate_sum, he]

private theorem averageReturnedPauli_pos (A : QueryMemoryMatrix n R) (hA : A.PosSemidef) :
    (averageReturnedPauli n R A).PosSemidef := by
  rw [averageReturnedPauli_apply]
  have hscale : 0 ≤ ((4 : ℂ) ^ n)⁻¹ := by
    have h : ((4 : ℂ) ^ n)⁻¹ = (↑(((4 : ℝ) ^ n)⁻¹) : ℂ) := by push_cast; rfl
    rw [h]
    exact Complex.zero_le_real.mpr (by positivity)
  exact (Matrix.posSemidef_sum _ (fun a _ => pauliConjugate_pos A hA a)).smul hscale

private theorem averageReturnedPauli_trace (A : QueryMemoryMatrix n R) :
    (averageReturnedPauli n R A).trace = A.trace := by
  have h (a : Fin n → Fin 4) :
      (returnedPauli R a * A * returnedPauli R a).trace = A.trace := by
    rw [trace_mul_cycle, returnedPauli_sq, one_mul]
  rw [averageReturnedPauli_apply, trace_smul, trace_sum, smul_eq_mul]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (4 : ℂ) ^ n ≠ 0), one_mul]

omit [Fintype R] [DecidableEq R] in
private theorem map_mono_of_pos
    (F : QueryMemoryMatrix n R →ₗ[ℂ] QueryMemoryMatrix n R)
    (hF : ∀ A, A.PosSemidef → (F A).PosSemidef) {A B : QueryMemoryMatrix n R} (hAB : A ≤ B) :
    F A ≤ F B := by
  rw [Matrix.le_iff, ← map_sub]
  exact hF _ (Matrix.le_iff.mp hAB)

/-- Finite adaptive quantum processing before each query can be included in the
round maps. The equality of their retained marginals expresses the
trace-preserving action of the unknown channel on the queried register. -/
theorem quantum_query_guessing_bound {J : Type*} [Fintype J] [Nonempty J]
    (initial : QueryMemoryMatrix n R) (hinit : initial.PosSemidef) (htrace : initial.trace = 1)
    (query : ℕ → J → QueryMemoryMatrix n R →ₗ[ℂ] QueryMemoryMatrix n R)
    (hpos : ∀ i j A, A.PosSemidef → (query i j A).PosSemidef)
    (htr : ∀ i j A, (query i j A).trace = A.trace)
    (hmemory : ∀ i (j k : J) A r s,
      (returnedRegisterBlock (query i j A) r s).trace =
        (returnedRegisterBlock (query i k A) r s).trace)
    (T : ℕ) (E : J → QueryMemoryMatrix n R) (hE : ∀ j, (E j).PosSemidef) (hcomplete : ∑ j, E j = 1) :
    let state j := Nat.rec initial (fun i A => query i j A) T
    (∑ j, (trace (E j * state j)).re) ≤ (4 : ℝ) ^ (n * T) := by
  classical
  let j₀ : J := Classical.ofNonempty
  let ref (i : ℕ) := (averageReturnedPauli n R).comp (query i j₀)
  let state (j : J) (k : ℕ) : QueryMemoryMatrix n R := Nat.rec initial (fun i A => query i j A) k
  let baseline (k : ℕ) : QueryMemoryMatrix n R := Nat.rec initial (fun i A => ref i A) k
  let D : ℝ := (4 : ℝ) ^ n
  have hD : 0 < D := by dsimp [D]; positivity
  have hstate (j : J) (k : ℕ) : (state j k).PosSemidef := by
    induction k with
    | zero => exact hinit
    | succ k ih => exact hpos k j _ ih
  have hbase_trace (k : ℕ) : (baseline k).trace = 1 := by
    induction k with
    | zero => exact htrace
    | succ k ih =>
      change (averageReturnedPauli n R (query k j₀ (baseline k))).trace = 1
      rw [averageReturnedPauli_trace, htr, ih]
  have hdom (j : J) (k : ℕ) : state j k ≤ (↑(D ^ k) : ℂ) • baseline k := by
    induction k with
    | zero => simp [state, baseline]
    | succ k ih =>
      have havg : averageReturnedPauli n R (query k j (state j k)) = ref k (state j k) :=
        averageReturnedPauli_eq_of_memory (hmemory k j j₀ (state j k))
      have hmono := map_mono_of_pos (ref k)
        (fun A hA => averageReturnedPauli_pos _ (hpos k j₀ A hA)) ih
      have hscale : (↑D : ℂ) = (4 : ℂ) ^ n := by simp [D]
      calc
        state j (k + 1) ≤ (↑D : ℂ) • ref k (state j k) := by
          rw [hscale, ← havg]
          exact le_scaled_averageReturnedPauli _ (hstate j (k + 1))
        _ ≤ (↑D : ℂ) • ref k ((↑(D ^ k) : ℂ) • baseline k) := by
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp hmono).smul (Complex.zero_le_real.mpr hD.le)
        _ = (↑(D ^ (k + 1)) : ℂ) • baseline (k + 1) := by
          change _ = (↑(D ^ (k + 1)) : ℂ) • ref k (baseline k)
          rw [map_smul, smul_smul, ← Complex.ofReal_mul, pow_succ']
  have hprob (j : J) : (trace (E j * state j T)).re ≤
      (D ^ T) * (trace (E j * baseline T)).re := by
    have h := trace_mul_nonneg (hE j) (Matrix.le_iff.mp (hdom j T))
    simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul] at h
    linarith
  change (∑ j, (trace (E j * state j T)).re) ≤ _
  calc
    _ ≤ ∑ j, D ^ T * (trace (E j * baseline T)).re :=
      Finset.sum_le_sum fun j _ => hprob j
    _ = D ^ T := by
      rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hcomplete, one_mul,
        hbase_trace, Complex.one_re, mul_one]
    _ = _ := by
      change ((4 : ℝ) ^ n) ^ T = _
      rw [pow_mul]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
