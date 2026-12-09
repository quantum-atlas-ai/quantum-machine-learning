module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessLocalGateNet
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessLearningFromNet
public import Qatlib.Concepts.ReferenceError.DensityToRaw.ChannelTraceContraction
public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
import Mathlib.Tactic.Linarith

/-!
# A finite output cover for physical process circuits

A process initializes the auxiliary register in a basis state, applies
the designated circuit, and takes the partial trace. The same cover
point works for every mixed input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Concepts.ReferenceError.RefTraceError (l2_norm_unitary_eq_one)
open Qatlib.Concepts.ReferenceError.DensityToRaw (traceRight_hermitian_trace_contraction)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (diamond_traceNorm_reindex)

noncomputable section
@[expose] public section

variable {Wire S A : Type} [Fintype Wire] [DecidableEq Wire]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- Evaluate a two-qubit process word with an initialized auxiliary register. -/
def processWordOutput (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G : List (TwoQubitProcessGate Wire)) (ρ : MState S) : MState S :=
  let input := (ρ.prod (MState.pure (Ket.basis zero))).relabel e
  let U : Matrix.unitaryGroup (Wire → Bool) ℂ :=
    ⟨twoQubitProcessWord G, twoQubitProcessWord_unitary G⟩
  ((input.uConj U).relabel e.symm).traceRight

private theorem conjugation_traceNorm_error {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ : MState I) (U V : Matrix.unitaryGroup I ℂ) :
    ((ρ.uConj U).m - (ρ.uConj V).m).traceNorm ≤ 2 * ‖U.val - V.val‖ := by
  let B := U.val - V.val
  have hU : ‖U.val.conjTranspose‖ = 1 :=
    (Matrix.l2_opNorm_conjTranspose _).trans (l2_norm_unitary_eq_one U.property)
  have hV : ‖V.val‖ = 1 := l2_norm_unitary_eq_one V.property
  have hB : ‖B.conjTranspose‖ = ‖B‖ := Matrix.l2_opNorm_conjTranspose _
  have hsplit : (ρ.uConj U).m - (ρ.uConj V).m =
      B * (ρ.m * U.val.conjTranspose) + V.val * (ρ.m * B.conjTranspose) := by
    change U.val * ρ.m * U.val.conjTranspose - V.val * ρ.m * V.val.conjTranspose = _
    simp only [B, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hleft : (B * (ρ.m * U.val.conjTranspose)).traceNorm ≤ ‖B‖ := by
    have hmul := Matrix.traceNorm_mul_le_traceNorm_opNorm ρ.m U.val.conjTranspose
    rw [ρ.traceNorm_eq_one, hU, mul_one] at hmul
    exact (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      ((mul_le_mul_of_nonneg_left hmul (norm_nonneg B)).trans_eq (mul_one _))
  have hright : (V.val * (ρ.m * B.conjTranspose)).traceNorm ≤ ‖B‖ := by
    have hmul := Matrix.traceNorm_mul_le_traceNorm_opNorm ρ.m B.conjTranspose
    rw [ρ.traceNorm_eq_one, hB, one_mul] at hmul
    have h := Matrix.traceNorm_mul_le_opNorm_traceNorm V.val (ρ.m * B.conjTranspose)
    rw [hV, one_mul] at h
    exact h.trans hmul
  rw [hsplit]
  exact (Matrix.traceNorm_add_le _ _).trans
    ((add_le_add hleft hright).trans_eq (by rw [two_mul]))

/-- The reduced output distance is at most the operator-norm distance of the
two full circuit matrices, for any fixed input and auxiliary initialization. -/
theorem processWordOutput_traceDistance_le (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G H : List (TwoQubitProcessGate Wire)) (ρ : MState S) :
    TrDistance (processWordOutput e zero G ρ) (processWordOutput e zero H ρ) ≤
      ‖twoQubitProcessWord G - twoQubitProcessWord H‖ := by
  let input := (ρ.prod (MState.pure (Ket.basis zero))).relabel e
  let U : Matrix.unitaryGroup (Wire → Bool) ℂ := ⟨_, twoQubitProcessWord_unitary G⟩
  let V : Matrix.unitaryGroup (Wire → Bool) ℂ := ⟨_, twoQubitProcessWord_unitary H⟩
  let X := (input.uConj U).m - (input.uConj V).m
  let Y := Matrix.reindex e e X
  have hrel (μ : MState (Wire → Bool)) :
      ((μ.relabel e.symm).traceRight).m = (Matrix.reindex e e μ.m).traceRight := rfl
  have hHerm : Y.IsHermitian := by
    change (X.submatrix e.symm e.symm).IsHermitian
    exact ((input.uConj U).psd.isHermitian.sub (input.uConj V).psd.isHermitian).submatrix _
  have hdiff : (processWordOutput e zero G ρ).m - (processWordOutput e zero H ρ).m =
      Y.traceRight := by
    change ((input.uConj U).relabel e.symm).traceRight.m -
      ((input.uConj V).relabel e.symm).traceRight.m = _
    rw [hrel, hrel, ← Matrix.traceRight_sub]
    rfl
  have hpartial := traceRight_hermitian_trace_contraction Y hHerm
  have hnorm : Y.traceNorm = X.traceNorm := diamond_traceNorm_reindex e X
  have hconj : X.traceNorm ≤ 2 * ‖twoQubitProcessWord G - twoQubitProcessWord H‖ :=
    conjugation_traceNorm_error input U V
  rw [TrDistance, hdiff]
  linarith

/-- A quantitative net of actual process outputs is uniform over all input states. -/
theorem processWordOutput_finite_net (e : (Wire → Bool) ≃ S × A) (zero : A)
    (p : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1 / 2) :
    ∃ (K : Type) (f : Fintype K) (net : K → Fin p → TwoQubitProcessGate Wire),
      (@Fintype.card K f : ℝ) ≤ (((Fintype.card Wire : ℝ) ^ 2) * (2 / r) ^ (256 : ℕ)) ^ p ∧
      ∀ G : Fin p → TwoQubitProcessGate Wire, ∃ k, ∀ ρ : MState S,
        TrDistance (processWordOutput e zero (List.ofFn G) ρ)
          (processWordOutput e zero (List.ofFn (net k)) ρ) ≤ (p : ℝ) * r := by
  obtain ⟨K, f, net, hCard, hCover⟩ := twoQubitProcessWord_finite_net (Wire := Wire) p hr hr₁
  refine ⟨K, f, net, hCard, fun G => ?_⟩
  obtain ⟨k, hk⟩ := hCover G
  exact ⟨k, fun ρ => (processWordOutput_traceDistance_le e zero _ _ ρ).trans hk⟩

open QuantumMachineLearning.Papers.ImprovedQuantumData20 (ThresholdSearchTree)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

/-- A counted learner that returns a circuit with the same physical model
and gate count. The bound is for independent inputs drawn from a finite law. -/
theorem learn_twoQubitProcessWord {X : Type} [Fintype X] [DecidableEq X]
    (e : (Wire → Bool) ≃ S × A) (zero : A) {p m : ℕ} (hm : 0 < m)
    (fallbackWord : Fin p → TwoQubitProcessGate Wire)
    (law : FinDist X) (input : X → MState S)
    {r ε δ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1 / 2)
    (hcoverBudget : (p : ℝ) * r ≤ (1 / 512 : ℝ) / (m : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hmε : 2 ≤ (m : ℝ) * (ε / 2) ^ 2) :
    ∃ (k : ℕ) (net : Fin k → Fin p → TwoQubitProcessGate Wire),
      0 < k ∧ (k : ℝ) ≤ (((Fintype.card Wire : ℝ) ^ 2) * (2 / r) ^ (256 : ℕ)) ^ p ∧
      ∀ {n q : ℕ}, 0 < n → 0 < q →
        let d := Nat.clog 2 (Fintype.card (Fin k))
        let η := δ / ((d : ℝ) + 1)
        let u := 1 / (10 * ((d : ℝ) + 1))
        128 * Real.log (20 * (k : ℝ)) ≤ (n : ℝ) →
        (2 / u ^ 2) * Real.log (8 * (k : ℝ) / η ^ 2) ≤ (q : ℝ) →
        open scoped Classical in
        ∃ T : (Fin m → X) → ThresholdSearchTree (Fin n → Fin m → S) (Fin k) q d,
          (∀ record path, (T record).copiesUsed path * (n * m) = d * q * n * m) ∧
          ∀ G : Fin p → TwoQubitProcessGate Wire,
            let actual := fun x => processWordOutput e zero (List.ofFn G) (input x)
            let candidate := fun j x => processWordOutput e zero (List.ofFn (net j)) (input x)
            (∑ record, law.probOf record *
              (T record).eventWeight ((MState.piProd (fun i => actual (record i))).npow n)
                (fun j => ε ≤ law.expect (fun x => TrDistance (actual x) (candidate j x)))) ≤
              δ + k * (2 * Real.exp (-(m : ℝ) * (ε / 2) ^ 2 / 2)) := by
  classical
  obtain ⟨K, f, net, hCard, hCover⟩ := processWordOutput_finite_net e zero p hr hr₁
  let _ : Fintype K := f
  let k := Fintype.card K
  let index : K ≃ Fin k := Fintype.equivFin K
  let fallback := index (hCover fallbackWord).choose
  let gates := fun j : Fin k => net (index.symm j)
  let candidate := fun j x => processWordOutput e zero (List.ofFn (gates j)) (input x)
  refine ⟨k, gates, Nat.zero_lt_of_lt fallback.isLt, hCard, ?_⟩
  intro n q hn hq
  dsimp only
  intro hnBudget hqBudget
  obtain ⟨T, hCopies, hErr⟩ :=
    process_learning_from_finite_net hm hn hq fallback law candidate hε hδ hδ₁ hmε hnBudget hqBudget
  refine ⟨T, hCopies, fun G => ?_⟩
  obtain ⟨good, hgood⟩ := hCover G
  exact hErr (fun x => processWordOutput e zero (List.ofFn G) (input x)) (index good)
    (fun x => by
      change TrDistance (processWordOutput e zero (List.ofFn G) (input x))
        (processWordOutput e zero (List.ofFn (net (index.symm (index good)))) (input x)) ≤ _
      rw [index.symm_apply_apply]
      exact (hgood (input x)).trans hcoverBudget)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
