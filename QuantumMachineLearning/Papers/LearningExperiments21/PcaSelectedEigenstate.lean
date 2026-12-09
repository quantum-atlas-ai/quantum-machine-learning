module

public import Qatlib.Papers.QuantumPCA14.FeatureReadout.CopyQpca
import Mathlib.Tactic.Linarith

/-!
# Preparing the principal component from copies

The upper-bound argument of Appendix E in arXiv:2112.00778v1 invokes the
copy-based PCA algorithm of Lloyd, Mohseni, and Rebentrost. This specialization
uses a threshold lying in the top spectral gap. The copy count depends only
on the threshold margin and the error parameter.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Concepts.HspRecovery.SieveLaw (normalizedPositiveBranch)
open Qatlib.Concepts.FreshCopyExec.QpeConsumers (copyQPEProgramResources)
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram.SinEnvelopeHHLConsumers (sinEnvelopePhaseCircuit)
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-- Known-threshold specialization of the locked copy phase-estimation protocol.
The retained state is close to the top eigenvector's projector, and the
number of fresh copies is independent of the system dimension. -/
theorem pca_selected_top_eigenstate {D : ℕ} (ρ V : Operator D) (eig : Fin D → ℝ)
    (hρ : IsDensityOperator ρ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hs : ρ = spectralState V eig) (top : Fin D) (τ ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hmass : δ < eig top)
    (htop : τ + 2 * ε ≤ eig top) (hrest : ∀ i ≠ top, eig i ≤ τ - 2 * ε) :
    let M := (sineSchedule ε δ).1
    let n := (sineSchedule ε δ).2
    let hM := (sineSchedule_valid ε δ hε hδ).1
    let kept := sineSelected (n := n) hM ρ (principalLabels M τ)
    0 < kept.trace.re ∧
    IsDensityOperator (normalizedPositiveBranch kept) ∧
    (normalizedPositiveBranch kept - outerProduct (fun j => V j top)).traceNorm ≤
      2 * δ / eig top ∧
    copyQPEProgramResources n (sinEnvelopePhaseCircuit (I := Fin D) M hM) =
      ((M - 1) * n, (M - 1) * n, (M - 1) * n, 0) := by
  classical
  have hgap (i : Fin D) : eig i ≤ τ - 2 * ε ∨ τ + 2 * ε ≤ eig i := by
    by_cases hi : i = top
    · exact Or.inr (by simpa only [hi] using htop)
    · exact Or.inl (hrest i hi)
  have hind : principalIndices eig τ = {top} := by
    ext i
    simp only [principalIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hi
      linarith [hrest i hi]
    · rintro rfl
      linarith
  have hsum : (∑ i ∈ principalIndices eig τ, eig i) = eig top := by rw [hind, Finset.sum_singleton]
  have hretained : δ < ∑ i ∈ principalIndices eig τ, eig i := by rw [hsum]; exact hmass
  have h := threshold_principal_correctness ρ V eig hρ hV hs (spectrum_le_one ρ V eig hρ hV hs)
    τ ε δ hε hδ hgap hretained
  dsimp only at h ⊢
  obtain ⟨hpos, hn, herror, _, hbudget⟩ := h
  rw [hsum, hind, principal_singleton_normalized V eig hV top (hδ.trans hmass)] at herror
  exact ⟨hpos, hn, herror, hbudget⟩

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
