module

public import QuantumMachineLearning.Papers.InformationBounds21.BoundedClassComparison
public import QuantumMachineLearning.Papers.InformationBounds21.LocalQueryMarginal
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
public import QuantumInfo.Channels.CPTP
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The average-case comparison for alternating physical channel queries

Appendix C of arXiv:2101.02464v2 treats arbitrary distributions over
n-bit inputs and squared prediction loss. Here the unknown CPTP map
can change the register size. A target-independent preparation channel
precedes every call, and a fixed observable on its return register gives
actual two-outcome training measurements.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Foundations.PureStateMath (Reg Ket normalized_ket)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Foundations.PureStateMath.BornBridge (outerProduct_density)
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped ComplexOrder

noncomputable section
@[expose] public section

@[nolint unusedArguments]
private theorem lifted_channel_map {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    [DecidableEq I] [DecidableEq J] [DecidableEq R] (T : CPTPMap I J) :
    (T.prod (CPTPMap.id (dIn := R))).map = liftLocalQuery T.map := by
  apply LinearMap.ext
  intro A
  ext ⟨i, a⟩ ⟨j, b⟩
  change (MatrixMap.kron T.map (LinearMap.id : MatrixMap R R ℂ)) A (i, a) (j, b) =
    T.map (fun x y => A (x, a) (y, b)) i j
  calc
    _ = ∑ x : I, ∑ y : I, T.map (Matrix.single x y 1) i j * A (x, a) (y, b) := by
      rw [MatrixMap.kron_def]
      simp [Matrix.single, ite_and, mul_ite, ite_mul]
    _ = _ := by
      have h := congrArg (fun S : MatrixMap I J ℂ => S (fun x y => A (x, a) (y, b)) i j)
        (MatrixMap.choi_map_inv T.map)
      change (∑ x : I, ∑ y : I, A (x, a) (y, b) * T.map (Matrix.single x y 1) i j) =
        T.map (fun x y => A (x, a) (y, b)) i j at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The source's Hermitian norm bound makes both signed effects positive. -/
theorem observable_signed_effects_pos {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    (1 + A).PosSemidef ∧ (1 - A).PosSemidef := by
  have hs : algebraMap ℝ (Matrix I I ℂ) ‖A‖ ≤ 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one, one_smul] using
      smul_le_smul_of_nonneg_right hn (zero_le_one : (0 : Matrix I I ℂ) ≤ 1)
  have hlo : -(1 : Matrix I I ℂ) ≤ A :=
    (neg_le_neg hs).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self A hA.isSelfAdjoint)
  have hhi : A ≤ (1 : Matrix I I ℂ) := (IsSelfAdjoint.le_algebraMap_norm_self A hA.isSelfAdjoint).trans hs
  exact ⟨by simpa only [sub_neg_eq_add, add_comm] using Matrix.le_iff.mp hlo, Matrix.le_iff.mp hhi⟩

/-- The fixed observable measured as a two-outcome POVM. -/
def observableBitEffect {I : Type} [DecidableEq I] (A : Matrix I I ℂ) (b : Bool) :
    Matrix I I ℂ :=
  (1 / 2 : ℂ) • if b then 1 + A else 1 - A

/-- The actual Born law of the two-outcome measurement on a density matrix. -/
def observableBitLaw {I : Type} [Fintype I] [DecidableEq I] (A σ : Matrix I I ℂ)
    (hplus : (1 + A).PosSemidef) (hminus : (1 - A).PosSemidef)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) : FinDist Bool where
  prob b := (trace (observableBitEffect A b * σ)).re
  nonneg b := by
    apply trace_mul_nonneg _ hσ
    unfold observableBitEffect
    apply Matrix.PosSemidef.smul _ (by norm_num [Complex.nonneg_iff])
    cases b
    · exact hminus
    · exact hplus
  sum_one := by
    simp [observableBitEffect, Matrix.add_mul, Matrix.sub_mul, trace_smul, trace_add, trace_sub,
      htr, smul_eq_mul, Complex.mul_re]
    ring

/-- The signed payoff on the two observable outcomes. -/
def observableBitScore (b : Bool) : ℝ := if b then 1 else -1

/-- The signed Born mean is the observable expectation in Appendix C. -/
theorem observableBitLaw_expect {I : Type} [Fintype I] [DecidableEq I] (A σ : Matrix I I ℂ)
    (hplus : (1 + A).PosSemidef) (hminus : (1 - A).PosSemidef)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    (observableBitLaw A σ hplus hminus hσ htr).expect observableBitScore =
      (trace (A * σ)).re := by
  simp [observableBitLaw, observableBitScore, observableBitEffect, FinDist.expect, Matrix.add_mul,
    Matrix.sub_mul, trace_smul, trace_add, trace_sub, htr, smul_eq_mul, Complex.mul_re]
  ring

/-- The source prediction on a computational-basis input to the channel. -/
def physicalChannelPrediction {n m : ℕ} (T : CPTPMap (Reg n) (Reg m))
    (A : Matrix (Reg m) (Reg m) ℂ) (x : Reg n) : ℝ :=
  (trace (A * T.map (outerProduct (Ket x)))).re

/-- An oracle call at the end of one target-independent preparation round. -/
def physicalLearningRound {n m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (T : CPTPMap (Reg n) (Reg m)) (prepare : CPTPMap (Reg m × R) (Reg n × R)) :
    CPTPMap (Reg m × R) (Reg m × R) :=
  (T.prod (CPTPMap.id (dIn := R))).compose prepare

/-- Theorem 1 with the actual channel experiments and a finite final POVM.
The output register has `m` qubits. Training draws an n-bit input from the
specified distribution, runs the channel once, and measures the observable. -/
theorem physical_average_case_classical_comparison {C O R : Type} [Nonempty C]
    [Fintype O] [Fintype R] [DecidableEq R] {n m : ℕ} (T : ℕ) (input : FinDist (Reg n))
    (channel : C → CPTPMap (Reg n) (Reg m)) (A : Matrix (Reg m) (Reg m) ℂ)
    (hplus : (1 + A).PosSemidef) (hminus : (1 - A).PosSemidef) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (initial : QueryMemoryMatrix m R) (hinit : initial.PosSemidef) (htr : initial.trace = 1)
    (prepare : ℕ → CPTPMap (Reg m × R) (Reg n × R))
    (E : O → QueryMemoryMatrix m R) (hE : ∀ o, (E o).PosSemidef) (hcomplete : ∑ o, E o = 1)
    (prediction : O → Reg n → ℝ)
    (hquantum : ∀ c, (2 : ℝ) / 3 ≤ ∑ o, if predictionRisk input
        (physicalChannelPrediction (channel c) A) (prediction o) ≤ ε
      then (trace (E o * Nat.rec (motive := fun _ => QueryMemoryMatrix m R)
        initial (fun i σ => (physicalLearningRound (channel c) (prepare i)).map σ) T)).re else 0) :
    let σ (c : C) (x : Reg n) := (channel c).map (outerProduct (Ket x))
    let law (c : C) (x : Reg n) := observableBitLaw A (σ c x) hplus hminus
      ((channel c).cp.IsPositive (outerProduct_density (normalized_ket x)).1)
      (((channel c).TP _).trans (outerProduct_density (normalized_ket x)).2)
    let M := ⌈128 * ((m * T : ℕ) * Real.log 4 + Real.log (3 / δ)) / ε⌉₊
    ∃ learner : (Fin M → Reg n × Bool) → Reg n → ℝ, ∀ c,
      (trainingPairLaw input (law c)).probEvent (fun record =>
        12 * ε ≤ predictionRisk input (learner record) (physicalChannelPrediction (channel c) A)) ≤ δ := by
  let σ (c : C) (x : Reg n) := (channel c).map (outerProduct (Ket x))
  let law (c : C) (x : Reg n) := observableBitLaw A (σ c x) hplus hminus
    ((channel c).cp.IsPositive (outerProduct_density (normalized_ket x)).1)
    (((channel c).TP _).trans (outerProduct_density (normalized_ket x)).2)
  let target (c : C) := physicalChannelPrediction (channel c) A
  let query i c := physicalLearningRound (channel c) (prepare i)
  have hmean (c : C) (x : Reg n) : (law c x).expect observableBitScore = target c x :=
    observableBitLaw_expect _ _ _ _ _ _
  have hb (c : C) (x : Reg n) : |target c x| ≤ 1 := by
    have hsum := (law c x).sum_one
    have ha := (law c x).nonneg false
    have hb := (law c x).nonneg true
    have hm := hmean c x
    simp only [Fintype.sum_bool] at hsum
    simp only [FinDist.expect, Fintype.sum_bool, observableBitScore, Bool.false_eq_true, ite_false, ite_true,
      mul_neg, mul_one] at hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmem (i : ℕ) (c d : C) (M : QueryMemoryMatrix m R) (r s : R) :
      (returnedRegisterBlock ((query i c).map M) r s).trace =
        (returnedRegisterBlock ((query i d).map M) r s).trace := by
    change (returnedRegisterBlock (((channel c).prod (CPTPMap.id (dIn := R))).map ((prepare i).map M)) r s).trace =
      (returnedRegisterBlock (((channel d).prod (CPTPMap.id (dIn := R))).map ((prepare i).map M)) r s).trace
    rw [lifted_channel_map, lifted_channel_map]
    exact localQuery_agrees_on_retained_memory (channel c).map (channel d).map (channel c).TP (channel d).TP
      ((prepare i).map M) r s
  exact bounded_class_average_case_comparison T input target hb ε δ hε hδ initial hinit htr
    (fun i c => (query i c).map) (fun i c _ h => (query i c).cp.IsPositive h)
    (fun i c => (query i c).TP) hmem E hE hcomplete prediction hquantum
    observableBitScore (fun y => by cases y <;> norm_num [observableBitScore]) law hmean

end
end
end QuantumMachineLearning.Papers.InformationBounds21
