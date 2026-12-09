module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTestBudget
public import Qatlib.Concepts.PepsTransfer.OpenGridPeps.Basic
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Papers.MatProdVerify04.MainResults.HadamardTest
public import Qatlib.Foundations.PureStateMath.Tensor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The alternating oracle word evaluates the source Forrelation statistic

Bansal–Sinha use an alternating product of diagonal sign queries and the
normalized Hadamard. The identity here relates its matrix element on the
uniform vector to the full path sum of equation (1.1).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Papers.KForrelation20.MainResults (forrK toSign)
open Qatlib.Concepts.PepsTransfer.OpenGridPeps (matrix_product_paths)

noncomputable section
@[expose] public section

/-- Each block supplies one sign query. There is a Hadamard transform
between successive queries. -/
def forrelationQueryFactor {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin (k + 1) → Fin N → Bool) (i : Fin (k + 1)) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal (fun a => (toSign (z i a) : ℂ)) *
    (if i.val < k then H.map Complex.ofReal else 1)

private theorem forrelation_word_sum_last {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin (k + 1) → Fin N → Bool) (u : Fin N) (v : Fin k → Fin N) :
    ∑ w : Fin N, ∏ i : Fin (k + 1),
      forrelationQueryFactor H z i (Fin.cons (α := fun _ => Fin N) u v i) (Fin.snoc (α := fun _ => Fin N) v w i) =
        let a := Fin.cons (α := fun _ => Fin N) u v
        (∏ i, (toSign (z i (a i)) : ℂ)) *
          ∏ i : Fin (k + 1), if h : i.val + 1 < k + 1 then
            (H (a i) (a ⟨i.val + 1, h⟩) : ℂ) else 1 := by
  let a : Fin (k + 1) → Fin N := Fin.cons (α := fun _ => Fin N) u v
  have hregular (j : Fin k) (w : Fin N) :
      forrelationQueryFactor H z j.castSucc (a j.castSucc) (Fin.snoc (α := fun _ => Fin N) v w j.castSucc) =
        (toSign (z j.castSucc (a j.castSucc)) : ℂ) * (H (a j.castSucc) (v j) : ℂ) := by
    have hj : j.castSucc.val < k := j.isLt
    rw [forrelationQueryFactor, ite_eq_left hj, Matrix.diagonal_mul]
    simp
  have hlast (w : Fin N) :
      forrelationQueryFactor H z (Fin.last k) (a (Fin.last k)) (Fin.snoc (α := fun _ => Fin N) v w (Fin.last k)) =
        if a (Fin.last k) = w then (toSign (z (Fin.last k) (a (Fin.last k))) : ℂ) else 0 := by
    have hk : ¬ (Fin.last k).val < k := Nat.lt_irrefl k
    unfold forrelationQueryFactor
    rw [ite_eq_right hk, Matrix.mul_one, Fin.snoc_last]
    rfl
  change ∑ w : Fin N, ∏ i : Fin (k + 1),
    forrelationQueryFactor H z i (a i) (Fin.snoc (α := fun _ => Fin N) v w i) = _
  have hprod (w : Fin N) : (∏ i : Fin (k + 1),
      forrelationQueryFactor H z i (a i) (Fin.snoc (α := fun _ => Fin N) v w i)) =
        (∏ j : Fin k, (toSign (z j.castSucc (a j.castSucc)) : ℂ) * (H (a j.castSucc) (v j) : ℂ)) *
          (if a (Fin.last k) = w then (toSign (z (Fin.last k) (a (Fin.last k))) : ℂ) else 0) := by
    rw [Fin.prod_univ_castSucc, hlast]
    simp_rw [hregular]
  simp_rw [hprod]
  rw [← Finset.mul_sum, Fintype.sum_ite_eq, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_castSucc (fun i => (toSign (z i (a i)) : ℂ)),
    Fin.prod_univ_castSucc (fun i => if h : i.val + 1 < k + 1 then
      (H (a i) (a ⟨i.val + 1, h⟩) : ℂ) else 1)]
  simp only [Fin.val_last, Nat.lt_irrefl, dite_false, mul_one]
  have hinter : (∏ j : Fin k, if h : j.castSucc.val + 1 < k + 1 then
        (H (a j.castSucc) (a ⟨j.castSucc.val + 1, h⟩) : ℂ) else 1) =
        ∏ j : Fin k, (H (a j.castSucc) (v j) : ℂ) := by
    apply Finset.prod_congr rfl
    intro j _
    have hj : j.castSucc.val + 1 < k + 1 := Nat.succ_lt_succ j.isLt
    rw [dite_eq_left hj]
    have hi : (⟨j.castSucc.val + 1, hj⟩ : Fin (k + 1)) = j.succ := Fin.ext rfl
    have ha : a j.succ = v j := Fin.cons_succ (α := fun _ => Fin N) u v j
    rw [hi, ha]
  rw [hinter]
  ac_rfl

/-- The matrix word built from the block sign queries gives exactly the
paper's statistic upon taking the normalized sum of matrix entries. -/
theorem forrelation_word_uniform_overlap {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin (k + 1) → Fin N → Bool) :
    (forrK (k + 1) H z : ℂ) = (N : ℂ)⁻¹ *
      ∑ u : Fin N, ∑ w : Fin N, (List.ofFn (forrelationQueryFactor H z)).prod u w := by
  unfold forrK
  push_cast
  congr 1
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin N)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [matrix_product_paths k (forrelationQueryFactor H z)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simpa only [Fin.consEquiv, Equiv.coe_fn_mk, apply_dite, Complex.ofReal_one] using
    (forrelation_word_sum_last H z u v).symm

/-- A real orthogonal matrix acts unitarily on complex amplitudes. -/
theorem real_orthogonal_complex_unitary {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : Hᵀ * H = 1) : H.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  have hadj : (H.map Complex.ofReal)ᴴ = Hᵀ.map Complex.ofReal := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hadj]
  change Hᵀ.map Complex.ofRealHom * H.map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, hH]
  exact Matrix.map_one _ (by simp) (by simp)

/-- The alternating oracle word is unitary on the address register. -/
theorem forrelation_word_unitary {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (hH : Hᵀ * H = 1)
    (z : Fin (k + 1) → Fin N → Bool) :
    (List.ofFn (forrelationQueryFactor H z)).prod ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  apply (Matrix.unitaryGroup (Fin N) ℂ).list_prod_mem
  intro G hG
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hG
  unfold forrelationQueryFactor
  apply (Matrix.unitaryGroup (Fin N) ℂ).mul_mem
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext j
    cases hj : z i j <;> norm_num [toSign, hj, Complex.star_def]
  · split
    · exact real_orthogonal_complex_unitary H hH
    · exact (Matrix.unitaryGroup (Fin N) ℂ).one_mem

open Qatlib.Concepts.BlockEncoding.Postselection (stateVector normalized_iff_stateVector_norm)
open Qatlib.Foundations.PureStateMath
  (Uniform ApplyGate Ket QState TensorState normalized_uniform normalized_applyGate)
open Qatlib.Papers.MatProdVerify04.MainResults (hadamardFirstQubit hadamard_test_probability)

private theorem uniform_matrix_entry_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    inner ℂ (stateVector (Uniform (Fin N))) (stateVector (ApplyGate A (Uniform (Fin N)))) =
      (N : ℂ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, A i j := by
  let c : ℂ := ((Real.sqrt (N : ℝ)) : ℂ)⁻¹
  have hstar : star c = c := by simp [c]
  have hsq : c * c = (N : ℂ)⁻¹ := by
    unfold c
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : 0 ≤ (N : ℝ))]
    simp
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Uniform, Fintype.card_fin, ApplyGate, Matrix.mulVec, dotProduct, Pi.star_apply]
  change (∑ i, (∑ j, A i j * c) * star c) = _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hstar, mul_assoc, hsq, mul_comm]

/-- The difference branch of the Hadamard readout has the exact Born
weight needed for a signed score with mean equal to the source statistic. -/
theorem forrelation_word_hadamard_readout {N k : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℝ)
    (hH : Hᵀ * H = 1) (z : Fin (k + 1) → Fin N → Bool) :
    let ψ := stateVector (Uniform (Fin N))
    let φ := stateVector (ApplyGate (List.ofFn (forrelationQueryFactor H z)).prod (Uniform (Fin N)))
    ‖(hadamardFirstQubit ((Real.sqrt 2)⁻¹ • ψ) ((Real.sqrt 2)⁻¹ • φ)).2‖ ^ 2 =
      (1 / 2) * (1 - forrK (k + 1) H z) := by
  have hn := normalized_uniform (I := Fin N) (by simpa using hN)
  have hψ := (normalized_iff_stateVector_norm _).mp hn
  have hφ := (normalized_iff_stateVector_norm _).mp (normalized_applyGate (forrelation_word_unitary H hH z) hn)
  dsimp only
  rw [hadamard_test_probability _ _ hψ hφ, uniform_matrix_entry_sum,
    ← forrelation_word_uniform_overlap H z, Complex.ofReal_re]

/-- A single query to the numbered block oracle applies the corresponding
sign gate when its block register is prepared in the chosen basis state. -/
theorem forrelation_block_query {N k : ℕ} (z : Fin (k + 1) → Fin N → Bool)
    (i : Fin (k + 1)) (ψ : QState (Fin N)) :
    ApplyGate (diagonal (fun a : Fin (k + 1) × Fin N => (toSign (z a.1 a.2) : ℂ)))
      (TensorState (Ket i) ψ) =
      TensorState (Ket i) (ApplyGate (diagonal (fun a => (toSign (z i a) : ℂ))) ψ) := by
  funext a
  rcases a with ⟨j, x⟩
  simp only [ApplyGate, Matrix.mulVec_diagonal, Qatlib.Foundations.PureStateMath.tensorState_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [Qatlib.Foundations.PureStateMath.Ket, h]

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore)

/-- The two control-bit outcomes of the Forrelation Hadamard readout. -/
def forrelationOneShotLaw (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) : FinDist Bool where
  prob b := if b then (1 + forrelationOracleScore n (k + 1) o) / 2
    else (1 - forrelationOracleScore n (k + 1) o) / 2
  nonneg b := by
    have h := abs_le.mp (forrelationOracleScore_abs_le_one n (k + 1) o)
    cases b <;> simp <;> linarith [h.1, h.2]
  sum_one := by simp; ring

/-- The false outcome of the recorded law is the actual squared norm
of the difference component at the end of the query word. -/
theorem forrelationOneShotLaw_false_readout (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    let ψ := stateVector (Uniform (Fin (2 ^ n)))
    let H := forrelationHadamard n
    let z := fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))
    let φ := stateVector (ApplyGate (List.ofFn (forrelationQueryFactor H z)).prod (Uniform (Fin (2 ^ n))))
    (forrelationOneShotLaw n k o).prob false =
      ‖(hadamardFirstQubit ((Real.sqrt 2)⁻¹ • ψ) ((Real.sqrt 2)⁻¹ • φ)).2‖ ^ 2 := by
  dsimp only
  rw [forrelation_word_hadamard_readout (by positivity) _ (forrelationHadamard_orthogonal n)]
  change (1 - forrelationOracleScore n (k + 1) o) / 2 =
    (1 / 2) * (1 - forrelationOracleScore n (k + 1) o)
  ring

/-- The physical one-shot readout followed by the independent score
estimator solves the Forrelation promise with error at most one third. -/
theorem forrelationWord_constant_error (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hm : 0 < m) (ho : o ∈ forrelationOraclePromise n (k + 1) δ)
    (hbudget : 32 * Real.log 6 ≤ (m : ℝ) * δ ^ 2) :
    (forrelationOneShotLaw n k o).probEvent (fun record : Fin m → Bool =>
      decide (3 * δ / 4 ≤ empiricalScore toSign record) ≠ forrelationOracleLabel n (k + 1) δ o) ≤ 1 / 3 := by
  have hmean : (forrelationOneShotLaw n k o).expect toSign = forrelationOracleScore n (k + 1) o := by
    simp [FinDist.expect, forrelationOneShotLaw, toSign]
    ring
  exact forrelation_constant_error_of_signed_test (forrelationOneShotLaw n k o) toSign o hδ hm ho
    (fun a => by cases a <;> norm_num [toSign]) hmean hbudget

end
end
end QuantumMachineLearning.Papers.MassiveData26
