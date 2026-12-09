module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessPhysicalNet
public import Qatlib.Papers.QMetropolis11.GibbsMixing.UniquenessErgodicity.SourceUniquenessErgodicity
import Mathlib.Tactic.Linarith

/-!
# Input stability of physical process prediction

The process circuit is a CPTP map with a fixed auxiliary input. Its
trace-distance contraction bounds the change of the prediction loss
when both the actual and candidate circuits receive a rounded input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.ReferenceError.DensityToRaw (positive_trace_preserving_hermitian_trace_contraction)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (diamond_traceNorm_reindex)
open Qatlib.Papers.QMetropolis11.GibbsMixing.UniquenessErgodicity (continuous_traceNorm)

noncomputable section
@[expose] public section

variable {Wire S A : Type} [Fintype Wire] [DecidableEq Wire] [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A]

/-- Append the same auxiliary state to every input of a process. -/
def processInputWithAncilla (σ : MState A) : CPTPMap S (S × A) where
  toFun M := M ⊗ₖ σ.m
  map_add' := by simp [Matrix.add_kronecker]
  map_smul' := by simp [Matrix.smul_kronecker]
  cp := MatrixMap.kron_kronecker_const σ.psd
  TP := by intro; simp [Matrix.trace_kronecker]

@[simp] theorem processInputWithAncilla_apply (σ : MState A) (ρ : MState S) :
    processInputWithAncilla (S := S) σ ρ = ρ.prod σ := by
  apply MState.ext_m
  rfl

/-- The channel named by a word includes both auxiliary initialization and discard. -/
def processWordChannel (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G : List (TwoQubitProcessGate Wire)) : CPTPMap S S :=
  let U : Matrix.unitaryGroup (Wire → Bool) ℂ :=
    ⟨twoQubitProcessWord G, twoQubitProcessWord_unitary G⟩
  (CPTPMap.traceRight (d₁ := S) (d₂ := A)).compose ((CPTPMap.ofEquiv e).compose
    ((CPTPMap.ofUnitary U).compose ((CPTPMap.ofEquiv e.symm).compose
      (processInputWithAncilla (MState.pure (Ket.basis zero))))))

@[simp] theorem processWordChannel_apply (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G : List (TwoQubitProcessGate Wire)) (ρ : MState S) :
    processWordChannel e zero G ρ = processWordOutput e zero G ρ := by
  simp only [processWordChannel, CPTPMap.compose_eq, CPTPMap.traceRight_eq_MState_traceRight,
    CPTPMap.ofEquiv_apply, CPTPMap.ofUnitary_eq_conj, processInputWithAncilla_apply, processWordOutput, Equiv.symm_symm]

/-- Padding preserves the output on every input, including after
initialization and discard of the auxiliary register. -/
theorem processWordOutput_pad (e : (Wire → Bool) ≃ S × A) (zero : A) (u v : Wire) (huv : u ≠ v)
    (G : List (TwoQubitProcessGate Wire)) {p : ℕ} (hp : G.length ≤ p) :
    ∃ H : Fin p → TwoQubitProcessGate Wire, ∀ ρ : MState S,
      processWordOutput e zero (List.ofFn H) ρ = processWordOutput e zero G ρ := by
  obtain ⟨H, hH⟩ := twoQubitProcessWord_pad u v huv G hp
  refine ⟨H, fun ρ => ?_⟩
  have hU :
      (⟨_, twoQubitProcessWord_unitary (List.ofFn H)⟩ : Matrix.unitaryGroup (Wire → Bool) ℂ) =
        ⟨_, twoQubitProcessWord_unitary G⟩ :=
    Subtype.ext hH
  unfold processWordOutput
  rw [hU]

/-- The trace norm on any finite matrix basis is continuous. -/
theorem process_traceNorm_continuous :
    Continuous (fun B : Matrix S S ℂ => B.traceNorm) := by
  let idx := Fintype.equivFin S
  have hr : Continuous (fun B : Matrix S S ℂ => Matrix.reindex idx idx B) := by
    apply continuous_matrix
    intro i j
    exact continuous_apply_apply (idx.symm i) (idx.symm j)
  convert (continuous_traceNorm (Fintype.card S)).comp hr using 1
  funext B
  exact (diamond_traceNorm_reindex idx B).symm

/-- Trace distance to a fixed mixed state is continuous. -/
theorem process_traceDistance_fixed_continuous (σ : MState S) :
    Continuous (fun ρ : MState S => TrDistance ρ σ) := by
  have h : Continuous (fun ρ : MState S => ρ.m - σ.m) :=
    MState.Continuous_Matrix.sub continuous_const
  simpa only [TrDistance, Function.comp_apply] using
    (process_traceNorm_continuous.comp h).const_mul (1 / 2 : ℝ)

/-- Any pair of states has trace distance in the unit interval. -/
theorem process_traceDistance_unit (ρ σ : MState S) : TrDistance ρ σ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold TrDistance
  refine ⟨mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _), ?_⟩
  have h := Matrix.traceNorm_add_le ρ.m (-σ.m)
  rw [← sub_eq_add_neg, Matrix.traceNorm_neg, ρ.traceNorm_eq_one, σ.traceNorm_eq_one] at h
  linarith

/-- The same process contracts trace distance between any two inputs. -/
theorem processWordOutput_contract (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G : List (TwoQubitProcessGate Wire)) (ρ σ : MState S) :
    TrDistance (processWordOutput e zero G ρ) (processWordOutput e zero G σ) ≤ TrDistance ρ σ := by
  let T := processWordChannel e zero G
  have h := positive_trace_preserving_hermitian_trace_contraction T.map T.pos T.TP
    (ρ.psd.isHermitian.sub σ.psd.isHermitian)
  rw [map_sub, ← T.mat_coe_eq_apply_mat ρ, ← T.mat_coe_eq_apply_mat σ] at h
  simpa only [T, processWordChannel_apply, TrDistance] using
    mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 / 2 : ℝ))

private theorem process_traceDistance_triangle (ρ σ τ : MState S) :
    TrDistance ρ τ ≤ TrDistance ρ σ + TrDistance σ τ := by
  have h := Matrix.traceNorm_add_le (ρ.m - σ.m) (σ.m - τ.m)
  rw [sub_add_sub_cancel] at h
  unfold TrDistance
  linarith

private theorem process_traceDistance_pair_le (g₁ g₂ h₁ h₂ : MState S) :
    TrDistance g₁ h₁ ≤ TrDistance g₂ h₂ + (TrDistance g₁ g₂ + TrDistance h₁ h₂) := by
  have h := (process_traceDistance_triangle g₁ g₂ h₁).trans
    (add_le_add le_rfl (process_traceDistance_triangle g₂ h₂ h₁))
  calc
    _ ≤ TrDistance g₁ g₂ + (TrDistance g₂ h₂ + TrDistance h₂ h₁) := h
    _ = _ := by
      have hs : TrDistance h₂ h₁ = TrDistance h₁ h₂ := by
        unfold TrDistance
        congr 1
        calc
          _ = (-(h₂.m - h₁.m)).traceNorm := (Matrix.traceNorm_neg _).symm
          _ = _ := by rw [neg_sub]
      linarith only [hs]

set_option maxHeartbeats 800000 in
/-- Rounding both input states changes prediction loss by at most twice the input distance. -/
theorem processWordLoss_round_le (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G H : List (TwoQubitProcessGate Wire)) (ρ σ : MState S) :
    TrDistance (processWordOutput e zero G ρ) (processWordOutput e zero H ρ) ≤
      TrDistance (processWordOutput e zero G σ) (processWordOutput e zero H σ) + 2 * TrDistance ρ σ := by
  rw [two_mul]
  exact (process_traceDistance_pair_le _ _ _ _).trans
    (add_le_add le_rfl (add_le_add (processWordOutput_contract e zero G ρ σ)
      (processWordOutput_contract e zero H ρ σ)))

/-- The loss of a fixed candidate is continuous as a function of the mixed input. -/
theorem processWordLoss_continuous (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G H : List (TwoQubitProcessGate Wire)) :
    Continuous (fun ρ => TrDistance (processWordOutput e zero G ρ) (processWordOutput e zero H ρ)) := by
  let T := processWordChannel e zero G
  let U := processWordChannel e zero H
  have hT : Continuous (fun ρ : MState S => (T ρ).m) :=
    T.map.continuous_of_finiteDimensional.comp MState.Continuous_Matrix
  have hU : Continuous (fun ρ : MState S => (U ρ).m) :=
    U.map.continuous_of_finiteDimensional.comp MState.Continuous_Matrix
  simpa only [TrDistance, T, U, processWordChannel_apply, Function.comp_apply, Pi.sub_apply] using
    ((process_traceNorm_continuous.comp (hT.sub hU)).const_mul (1 / 2 : ℝ) :
      Continuous (fun ρ : MState S => (1 / 2 : ℝ) * ((T ρ).m - (U ρ).m).traceNorm))

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
