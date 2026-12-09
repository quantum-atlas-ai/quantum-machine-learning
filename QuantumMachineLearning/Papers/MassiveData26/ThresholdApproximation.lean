module

public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Concepts.CopyEvolution.Discriminate.ParallelQSVT
public import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed
public import Qatlib.Concepts.QsvtCore.ApproxToolkit.QsvtCore
public import Qatlib.Concepts.QsvtCore.LinearSystems.RealPolynomialCompletionClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The coherent threshold response of the Forrelation amplifier

The quantum step of Lemma E.39 of arXiv:2604.07639v2 requires amplitudes
whose acceptance probabilities are at most 1/3 or at least 2/3 to be
separated with error η. The phase synthesis is the real-polynomial
construction of Gilyén–Su–Low–Wiebe, arXiv:1806.01838, Corollary 18.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Polynomial
open Qatlib.Concepts.QsvtCore.ApproxToolkit (exists_odd_gap_sign_approximation_with_degree_bound)
open Qatlib.Concepts.QsvtCore.LinearSystems (exists_phases_of_bounded)
open Qatlib.Concepts.QspSimulation.Achievability (HasRealParity)
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Qatlib.Concepts.TrotterFormula.SuzukiFourth (responseP)

noncomputable section
@[expose] public section

/-- Convert an amplitude to its centered acceptance probability, apply the
sign approximation, then rescale to an acceptance amplitude in [0,1]. -/
def acceptanceThresholdPolynomial (p : Polynomial ℝ) : Polynomial ℝ :=
  C (1 / 2) * (1 + p.comp (C 2 * X ^ 2 - 1))

@[simp] theorem acceptanceThresholdPolynomial_eval (p : Polynomial ℝ) (x : ℝ) :
    (acceptanceThresholdPolynomial p).eval x = (1 + p.eval (2 * x ^ 2 - 1)) / 2 := by
  simp only [acceptanceThresholdPolynomial, eval_mul, eval_C, eval_add, eval_one,
    eval_comp, eval_sub, eval_pow, eval_X]
  ring

theorem acceptanceThresholdPolynomial_degree (p : Polynomial ℝ) :
    (acceptanceThresholdPolynomial p).natDegree ≤ 2 * p.natDegree := by
  have hinner : (C (2 : ℝ) * X ^ 2 - 1).natDegree ≤ 2 := by
    have htwo : (C (2 : ℝ) * X ^ 2).natDegree ≤ 0 + 2 :=
      natDegree_mul_le_of_le (by simp) (by simp)
    exact (natDegree_sub_le_of_le htwo (by simp : (1 : Polynomial ℝ).natDegree ≤ 0)).trans (by decide)
  have hcomp := natDegree_comp_le (p := p) (q := C (2 : ℝ) * X ^ 2 - 1)
  have hdeg : (p.comp (C (2 : ℝ) * X ^ 2 - 1)).natDegree ≤ 2 * p.natDegree := by
    simpa only [Nat.mul_comm p.natDegree 2] using
      hcomp.trans (Nat.mul_le_mul_left p.natDegree hinner)
  unfold acceptanceThresholdPolynomial
  have hsum : (1 + p.comp (C 2 * X ^ 2 - 1)).natDegree ≤ 2 * p.natDegree :=
    natDegree_add_le_of_degree_le (by simp) hdeg
  exact (natDegree_mul_le_of_le (by simp : (C (1 / 2 : ℝ)).natDegree ≤ 0) hsum).trans (by simp)

theorem acceptanceThresholdPolynomial_even (p : Polynomial ℝ) :
    HasRealParity (2 * p.natDegree) (acceptanceThresholdPolynomial p) := by
  unfold HasRealParity
  rw [pow_mul]
  norm_num
  apply Polynomial.funext
  intro x
  simp

/-- A real-part QSVT phase list with logarithmic length separates the
two acceptance bands of E.39. The squared response has error at most η. -/
theorem exists_forrelation_threshold_phases {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    ∃ (base : ℂ) (phases : List ℂ), IsPhase base ∧ (∀ z ∈ phases, IsPhase z) ∧
      phases.length % 2 = 0 ∧
      (phases.length : ℝ) ≤ 144 * Real.log (6 / η) + 6 ∧
      ∀ x : ℝ, |x| ≤ 1 →
        let amplified := (((responseP base phases).eval (x : ℂ)).re) ^ 2
        (x ^ 2 ≤ 1 / 3 → amplified ≤ η) ∧ (2 / 3 ≤ x ^ 2 → 1 - η ≤ amplified) := by
  obtain ⟨p, _, _, hdeg, _, hb, hgap⟩ :=
    exists_odd_gap_sign_approximation_with_degree_bound (1 / 3) η (by norm_num)
      (by norm_num) hη (by linarith)
  let q := acceptanceThresholdPolynomial p
  have harg (x : ℝ) (hx : |x| ≤ 1) : |2 * x ^ 2 - 1| ≤ 2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, one_pow] at hs
    exact abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith⟩
  have hbounded (x : ℝ) (hx : |x| ≤ 1) : q.eval x ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_le.mp (hb _ (harg x hx))
    rw [show q.eval x = _ from acceptanceThresholdPolynomial_eval p x]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨base, phases, hbase, hphases, hlen, _, hresponse⟩ := exists_phases_of_bounded
    (degree_le_of_natDegree_le (acceptanceThresholdPolynomial_degree p))
    (acceptanceThresholdPolynomial_even p)
    (fun x hx => by
      have h := hbounded x (abs_le.mpr hx)
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩)
  refine ⟨base, phases, hbase, hphases, ?_, ?_, ?_⟩
  · rw [hlen]
    omega
  · rw [hlen]
    push_cast
    have he : 2 / (η * (1 / 3)) = 6 / η := by ring_nf
    rw [he] at hdeg
    norm_num at hdeg
    linarith
  · intro x hx
    dsimp only
    rw [hresponse x]
    have hq := hbounded x hx
    constructor
    · intro hlo
      have ht : 2 * x ^ 2 - 1 ≤ -(1 / 3) := by linarith
      have ha := hgap _ (harg x hx) ((by linarith : (1 : ℝ) / 3 ≤ -(2 * x ^ 2 - 1)).trans
        (neg_le_abs _))
      rw [Real.sign_of_neg (by linarith : 2 * x ^ 2 - 1 < 0)] at ha
      have hval := (abs_le.mp ha).2
      have hqhi : q.eval x ≤ η / 2 := by
        rw [acceptanceThresholdPolynomial_eval]
        linarith
      have hsq : q.eval x ^ 2 ≤ q.eval x := by
        rw [pow_two]
        exact mul_le_of_le_one_right hq.1 hq.2
      exact hsq.trans (by linarith)
    · intro hhi
      have ht : (1 : ℝ) / 3 ≤ 2 * x ^ 2 - 1 := by linarith
      have ha := hgap _ (harg x hx) (ht.trans (le_abs_self _))
      rw [Real.sign_of_pos (by linarith : 0 < 2 * x ^ 2 - 1)] at ha
      have hval := (abs_le.mp ha).1
      have hqlo : 1 - η / 2 ≤ q.eval x := by
        rw [acceptanceThresholdPolynomial_eval]
        linarith
      nlinarith [sq_nonneg (q.eval x - 1)]

open Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.WalkSearch.Spectral

/-- Choose one threshold circuit for a pair of fixed frames. Its gates
and phase sequence work for every projected unitary on those frames. -/
theorem forrelation_threshold_uniform_compiled {H I O : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {L : Matrix H O ℂ} {R : Matrix H I ℂ} (hL : IsIsometry L) (hR : IsIsometry R)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    ∃ (word : List (AdjointStep (Bool × H))) (amplitude : ℝ → ℝ),
      WellFormedAdjointCircuit word ∧
      (adjointQueryCount word : ℝ) ≤ 144 * Real.log (6 / η) + 6 ∧
      adjointGateCount word = adjointQueryCount word + 1 ∧
      (∀ x : ℝ, |x| ≤ 1 →
        (x ^ 2 ≤ 1 / 3 → amplitude x ^ 2 ≤ η) ∧
        (2 / 3 ≤ x ^ 2 → 1 - η ≤ amplitude x ^ 2)) ∧
      ∀ {A : Matrix O I ℂ} {U : Matrix H H ℂ}, ProjectedUnitaryEncoding A U L R →
        ProjectedUnitaryEncoding (rightSingularTransform A (fun x => (amplitude x : ℂ)))
          (evaluate (parallelOracle Uᴴ) word) (averageFrame R) (averageFrame R) := by
  obtain ⟨base, phases, hb, hphases, heven, hcost, hacc⟩ :=
    exists_forrelation_threshold_phases hη hη₁
  let word := compileRealPartQSVT (rangeProjector L) (rangeProjector R) base phases
  let amp (x : ℝ) : ℝ := ((responseP base phases).eval (x : ℂ)).re
  have hcnt := counts_compileRealPartQSVT (rangeProjector L) (rangeProjector R) base phases
  refine ⟨word, amp, ?_, ?_, ?_, hacc, ?_⟩
  · exact compileRealPartQSVT_wellFormed
      (rangeProjector_isOrthogonalProjector hL)
      (rangeProjector_isOrthogonalProjector hR) hb phases hphases
  · change (adjointQueryCount (compileRealPartQSVT _ _ _ _) : ℝ) ≤ _
    rwa [hcnt.1]
  · exact hcnt.2.trans (congrArg (fun n => n + 1) hcnt.1.symm)
  · intro A U h
    have henc := realPartQSVT_even_right_projectedEncoding h hb phases hphases heven
    rw [realPartResponse_even_right_eq_singularTransform h base phases heven] at henc
    simpa only [word, evaluate_compileRealPartQSVT, amp] using henc

/-- Compile the E.39 threshold amplifier on a projected-unitary input.
Its compression applies the threshold response in the right singular
basis, with an explicit logarithmic query count and one additional fixed gate. -/
theorem forrelation_threshold_compiled {H I O : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {A : Matrix O I ℂ} {U : Matrix H H ℂ} {L : Matrix H O ℂ} {R : Matrix H I ℂ}
    (h : ProjectedUnitaryEncoding A U L R) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    ∃ (word : List (AdjointStep (Bool × H))) (amplitude : ℝ → ℝ),
      WellFormedAdjointCircuit word ∧
      ProjectedUnitaryEncoding (rightSingularTransform A (fun x => (amplitude x : ℂ)))
        (evaluate (parallelOracle Uᴴ) word) (averageFrame R) (averageFrame R) ∧
      (adjointQueryCount word : ℝ) ≤ 144 * Real.log (6 / η) + 6 ∧
      adjointGateCount word = adjointQueryCount word + 1 ∧
      ∀ x : ℝ, |x| ≤ 1 →
        (x ^ 2 ≤ 1 / 3 → amplitude x ^ 2 ≤ η) ∧
        (2 / 3 ≤ x ^ 2 → 1 - η ≤ amplitude x ^ 2) := by
  obtain ⟨word, amp, hwf, hcnt, hgate, hacc, hencode⟩ :=
    forrelation_threshold_uniform_compiled h.left_isometry h.right_isometry hη hη₁
  exact ⟨word, amp, hwf, hencode h, hcnt, hgate, hacc⟩

open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-- The squared singular value of a one-column encoding is its Gram scalar. -/
private theorem threshold_column_singular_value {O : Type} [Fintype O] [DecidableEq O]
    (A : Matrix O (Fin 1) ℂ) {p : ℝ} (hgram : Aᴴ * A = (p : ℂ) • 1)
    (j : Fin (Fintype.card (Fin 1))) : matrixSingularValues A j ^ 2 = p := by
  let v := rightSingularBasis A j
  have hv := norm_rightSingularBasis A j
  have hv0 : v ≠ 0 := by
    intro he
    change ‖v‖ = 1 at hv
    simp [he] at hv
  have he := gram_apply_rightSingularBasis A j
  rw [hgram, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply] at he
  have hz : ((p : ℂ) - (matrixSingularValues A j : ℂ) ^ 2) • v = 0 := by
    exact (sub_smul _ _ _).trans (sub_eq_zero.mpr he)
  have h := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv0)
  exact_mod_cast h.symm

/-- A right singular transform on a one-column encoding yields the squared
response at the square root of its Gram scalar as a physical Born probability. -/
theorem threshold_column_born_probability {H O : Type} [Fintype H] [DecidableEq H]
    [Fintype O] [DecidableEq O] (A : Matrix O (Fin 1) ℂ) {p : ℝ}
    (hgram : Aᴴ * A = (p : ℂ) • 1) (amp : ℝ → ℝ)
    {W : Matrix H H ℂ} {L R : Matrix H (Fin 1) ℂ}
    (henc : ProjectedUnitaryEncoding (rightSingularTransform A (fun y => (amp y : ℂ))) W L R) :
    postselectionProbability W L R (Ket (0 : Fin 1)) = amp (Real.sqrt p) ^ 2 := by
  let x := Real.sqrt p
  have hvalue (j : Fin (Fintype.card (Fin 1))) : matrixSingularValues A j = x := by
    have he := congrArg Real.sqrt (threshold_column_singular_value A hgram j)
    simpa only [Real.sqrt_sq (matrixSingularValues_nonneg A j)] using he
  have htransform : rightSingularTransform A (fun y => (amp y : ℂ)) =
      (amp x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    unfold rightSingularTransform
    simp_rw [hvalue]
    exact spectralDiagonal_const _ _
  let ψ := Ket (0 : Fin 1)
  have hvec : postselectionVector W L R ψ = (amp x : ℂ) • ψ := by
    unfold postselectionVector
    rw [henc.encoded, htransform, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hnorm : ‖stateVector ψ‖ = 1 := (normalized_iff_stateVector_norm _).mp (normalized_ket _)
  rw [postselectionProbability_eq_norm_sq henc.left_isometry, hvec]
  change ‖(amp x : ℂ) • stateVector ψ‖ ^ 2 = _
  rw [norm_smul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The threshold is read as a Born probability for any one-column
projected encoding, with one word shared across the possible oracles. -/
theorem forrelation_threshold_uniform_column_readout {H O : Type}
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    {L : Matrix H O ℂ} {R : Matrix H (Fin 1) ℂ}
    (hL : IsIsometry L) (hR : IsIsometry R) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    ∃ word : List (AdjointStep (Bool × H)),
      WellFormedAdjointCircuit word ∧
      (adjointQueryCount word : ℝ) ≤ 144 * Real.log (6 / η) + 6 ∧
      adjointGateCount word = adjointQueryCount word + 1 ∧
      ∀ {A : Matrix O (Fin 1) ℂ} {U : Matrix H H ℂ} {p : ℝ},
        ProjectedUnitaryEncoding A U L R → Aᴴ * A = (p : ℂ) • 1 → p ∈ Set.Icc 0 1 →
        let probability := postselectionProbability (evaluate (parallelOracle Uᴴ) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (p ≤ 1 / 3 → probability ≤ η) ∧ (2 / 3 ≤ p → 1 - η ≤ probability) := by
  obtain ⟨word, amp, hwf, hcnt, hgate, hacc, hencode⟩ :=
    forrelation_threshold_uniform_compiled hL hR hη hη₁
  refine ⟨word, hwf, hcnt, hgate, ?_⟩
  intro A U p h hgram hp
  let x := Real.sqrt p
  have hx0 : 0 ≤ x := Real.sqrt_nonneg p
  have hsq : x ^ 2 = p := Real.sq_sqrt hp.1
  have hx : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hp.2⟩)
  dsimp only
  rw [threshold_column_born_probability A hgram amp (hencode h)]
  simpa only [hsq] using hacc x hx

/-- For a scalar projected encoding of a nonnegative acceptance amplitude,
the E.39 threshold bounds are actual Born probabilities of a single
projective readout at the end of the counted circuit. -/
theorem forrelation_threshold_scalar_readout {H : Type} [Fintype H] [DecidableEq H]
    {U : Matrix H H ℂ} {L R : Matrix H (Fin 1) ℂ} {x η : ℝ}
    (h : ProjectedUnitaryEncoding ((x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) U L R)
    (hx : x ∈ Set.Icc 0 1) (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    ∃ word : List (AdjointStep (Bool × H)),
      WellFormedAdjointCircuit word ∧
      (adjointQueryCount word : ℝ) ≤ 144 * Real.log (6 / η) + 6 ∧
      adjointGateCount word = adjointQueryCount word + 1 ∧
      let probability := postselectionProbability (evaluate (parallelOracle Uᴴ) word)
        (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
      (x ^ 2 ≤ 1 / 3 → probability ≤ η) ∧
      (2 / 3 ≤ x ^ 2 → 1 - η ≤ probability) := by
  obtain ⟨word, amp, hwf, henc, hcnt, hgate, hacc⟩ := forrelation_threshold_compiled h hη hη₁
  let A := (x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hvalue (i : Fin (Fintype.card (Fin 1))) : matrixSingularValues A i = x := by
    have hn := norm_apply_rightSingularBasis A i
    have hlin : A.toEuclideanLin (rightSingularBasis A i) = (x : ℂ) • rightSingularBasis A i := by
      dsimp only [A]
      rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hlin, norm_smul, norm_rightSingularBasis, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx.1] at hn
    exact hn.symm
  have htransform : rightSingularTransform A (fun y => (amp y : ℂ)) =
      (amp x : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    unfold rightSingularTransform
    simp_rw [hvalue]
    exact spectralDiagonal_const _ _
  let ψ := Ket (0 : Fin 1)
  let W := evaluate (parallelOracle Uᴴ) word
  have hvec : postselectionVector W (averageFrame R) (averageFrame R) ψ =
      (amp x : ℂ) • ψ := by
    unfold postselectionVector
    rw [henc.encoded, htransform, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hnorm : ‖stateVector ψ‖ = 1 := (normalized_iff_stateVector_norm _).mp (normalized_ket _)
  have hprob : postselectionProbability W (averageFrame R) (averageFrame R) ψ = amp x ^ 2 := by
    rw [postselectionProbability_eq_norm_sq henc.left_isometry, hvec]
    change ‖(amp x : ℂ) • stateVector ψ‖ ^ 2 = _
    rw [norm_smul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨word, hwf, hcnt, hgate, ?_⟩
  change (x ^ 2 ≤ 1 / 3 → postselectionProbability W _ _ ψ ≤ η) ∧
    (2 / 3 ≤ x ^ 2 → 1 - η ≤ postselectionProbability W _ _ ψ)
  rw [hprob]
  exact hacc x (by simpa only [abs_of_nonneg hx.1] using hx.2)

end
end
end QuantumMachineLearning.Papers.MassiveData26
