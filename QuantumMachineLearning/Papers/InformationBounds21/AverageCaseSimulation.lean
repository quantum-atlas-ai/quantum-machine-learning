module

public import QuantumMachineLearning.Papers.InformationBounds21.PackedQuantumPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite average-case quantum-to-classical sample comparison

This combines the two parts of Appendix C of arXiv:2101.02464v2 in a finite
prediction-class model. The classical rule is shared by all possible
targets. The numeric rate is the source's rate with explicit constants
from an exponential-tilt proof of the classical concentration result.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators Classical ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- If the quantum learner succeeds on the whole packed class, a uniform restricted
classical learner needs at most the displayed ceiling of a linear function of the
quantum output-qubit query budget divided by ε. Under the single-copy observation
model, its squared-risk failure probability is at most δ for every covered target. -/
theorem finite_average_case_classical_comparison {X Y O R : Type}
    [Fintype X] [Fintype Y] [Fintype O] [Fintype R] [DecidableEq X] [DecidableEq Y] [DecidableEq R]
    {k n : ℕ} (hk : 0 < k) (T : ℕ) (input : FinDist X) (candidate : Fin k → X → ℝ)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hpack : ∀ i j, i ≠ j → 4 * ε < predictionRisk input (candidate i) (candidate j))
    (initial : QueryMemoryMatrix n R) (hinit : initial.PosSemidef) (htrace : initial.trace = 1)
    (query : ℕ → Fin k → QueryMemoryMatrix n R →ₗ[ℂ] QueryMemoryMatrix n R)
    (hpos : ∀ i j A, A.PosSemidef → (query i j A).PosSemidef)
    (htr : ∀ i j A, (query i j A).trace = A.trace)
    (hmemory : ∀ i j k A r s,
      (returnedRegisterBlock (query i j A) r s).trace =
        (returnedRegisterBlock (query i k A) r s).trace)
    (E : O → QueryMemoryMatrix n R) (hE : ∀ o, (E o).PosSemidef) (hcomplete : ∑ o, E o = 1)
    (prediction : O → X → ℝ)
    (hquantum : ∀ j, (2 : ℝ) / 3 ≤ ∑ o, if predictionRisk input (candidate j) (prediction o) ≤ ε
      then (trace (E o * Nat.rec (motive := fun _ => QueryMemoryMatrix n R) initial (fun i A => query i j A) T)).re else 0)
    (readout : Y → ℝ) (hread : ∀ y, |readout y| ≤ 1) (hf : ∀ j x, |candidate j x| ≤ 1) :
    let M := ⌈128 * ((n * T : ℕ) * Real.log 4 + Real.log (3 / δ)) / ε⌉₊
    ∃ learner : (Fin M → X × Y) → X → ℝ,
      ∀ (target : X → ℝ) (_ht : ∀ x, |target x| ≤ 1)
        (_hcover : ∃ j, predictionRisk input (candidate j) target ≤ 4 * ε)
        (outcome : X → FinDist Y) (_hmean : ∀ x, (outcome x).expect readout = target x),
        (trainingPairLaw input outcome).probEvent (fun record =>
          12 * ε ≤ predictionRisk input (learner record) target) ≤ δ := by
  let M := ⌈128 * ((n * T : ℕ) * Real.log 4 + Real.log (3 / δ)) / ε⌉₊
  let chooseIndex := finiteLeastSquaresLearner (m := M) hk readout candidate
  refine ⟨fun record => candidate (chooseIndex record), ?_⟩
  intro target ht hcover outcome hmean
  have hc : (2 : ℝ) / 3 * k ≤ (4 : ℝ) ^ (n * T) :=
    packed_quantum_prediction_query_bound hk T input candidate ε hpack initial hinit htrace
      query hpos htr hmemory E hE hcomplete prediction hquantum
  have hsize : (k : ℝ) + 1 ≤ 3 * (4 : ℝ) ^ (n * T) := by
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  have hlog : Real.log (((k : ℝ) + 1) / δ) ≤
      (n * T : ℕ) * Real.log 4 + Real.log (3 / δ) := by
    calc
      _ ≤ Real.log (3 * (4 : ℝ) ^ (n * T) / δ) :=
        Real.log_le_log (div_pos hkpos hδ) (div_le_div_of_nonneg_right hsize hδ.le)
      _ = Real.log ((4 : ℝ) ^ (n * T) * (3 / δ)) := by congr 1; ring
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hM : 128 * ((n * T : ℕ) * Real.log 4 + Real.log (3 / δ)) / ε ≤ (M : ℝ) := Nat.le_ceil _
  have hb : Real.log (((k : ℝ) + 1) / δ) ≤ (M : ℝ) * ε / 128 := by
    have hM' := (div_le_iff₀ hε).mp hM
    linarith
  have htail : Real.exp (-(M : ℝ) * ε / 128) ≤ δ / ((k : ℝ) + 1) := by
    calc
      _ ≤ Real.exp (-Real.log (((k : ℝ) + 1) / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (div_pos hkpos hδ), inv_div]
  have h := finiteCover_empiricalRisk (m := M) hk input outcome readout candidate target
    hread hf ht hmean ε hε hcover
  calc
    _ ≤ _ := h
    _ ≤ ((k : ℝ) + 1) * (δ / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left htail hkpos.le
    _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hkpos.ne']

end
end
end QuantumMachineLearning.Papers.InformationBounds21
