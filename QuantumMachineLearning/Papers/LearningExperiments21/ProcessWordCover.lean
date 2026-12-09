module

public import Qatlib.Papers.ShallowLind26.ShallowSim.ChannelTransfer
import Mathlib.Tactic.Ring

/-!
# A finite cover of fixed-length process words

Appendix F.3.a of arXiv:2112.00778v1 approximates each local operation by a
net point and uses a telescoping diamond-norm estimate. This module uses
the actual channel composition and the finite-reference diamond norm.
The per-gate cover can include the chosen wire pair in its label.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Foundations.PureStateMath (Operator)
open Qatlib.Concepts.AdaptiveCP.BranchTrace (QuantumChannel)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (g1)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (finiteDiamondNorm finiteDiamondNorm_algebra)
open scoped ENNReal

noncomputable section
@[expose] public section

/-- Apply a finite sequence of channels in increasing temporal order. -/
def processWord {D : ℕ} : (p : ℕ) → (Fin p → QuantumChannel D D) → QuantumChannel D D
  | 0, _ => QuantumChannel.id D
  | p + 1, G => (G (Fin.last p)).comp (processWord p (fun i => G i.castSucc))

private theorem diamond_channel_comp_sub_le {D : ℕ} (T S R U : QuantumChannel D D) :
    finiteDiamondNorm ((R.comp T).map - (U.comp S).map) ≤
      finiteDiamondNorm (R.map - U.map) + finiteDiamondNorm (T.map - S.map) := by
  have hsub : (R.comp T).map - (U.comp S).map =
      (R.map - U.map).comp T.map + U.map.comp (T.map - S.map) := by
    ext A i j
    simp [LinearMap.comp_apply, sub_eq_add_neg]
    abel
  rw [hsub]
  have h₁ := (finiteDiamondNorm_algebra D D D T.map 0 (R.map - U.map)).2.1
  have h₂ := (finiteDiamondNorm_algebra D D D (T.map - S.map) 0 U.map).2.1
  calc
    _ ≤ finiteDiamondNorm ((R.map - U.map).comp T.map) +
        finiteDiamondNorm (U.map.comp (T.map - S.map)) :=
      (finiteDiamondNorm_algebra D D D ((R.map - U.map).comp T.map)
        (U.map.comp (T.map - S.map)) U.map).1
    _ ≤ finiteDiamondNorm (R.map - U.map) * finiteDiamondNorm T.map +
        finiteDiamondNorm U.map * finiteDiamondNorm (T.map - S.map) := add_le_add h₁ h₂
    _ ≤ _ := by
      simpa only [mul_one, one_mul] using
        add_le_add (mul_le_mul_right (g1 D D T).2.1 (finiteDiamondNorm (R.map - U.map)))
          (mul_le_mul_left (g1 D D U).2.1 (finiteDiamondNorm (T.map - S.map)))

/-- Approximating every channel in a word to diamond error η gives total
diamond error at most p times η. -/
theorem processWord_diamond_error {D p : ℕ} (G H : Fin p → QuantumChannel D D)
    (η : ℝ≥0∞) (h : ∀ i, finiteDiamondNorm ((G i).map - (H i).map) ≤ η) :
    finiteDiamondNorm ((processWord p G).map - (processWord p H).map) ≤ (p : ℝ≥0∞) * η := by
  induction p with
  | zero => simp [processWord, Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm_zero]
  | succ p ih =>
    let G₀ := fun i : Fin p => G i.castSucc
    let H₀ := fun i : Fin p => H i.castSucc
    change finiteDiamondNorm (((G (Fin.last p)).comp (processWord p G₀)).map -
      ((H (Fin.last p)).comp (processWord p H₀)).map) ≤ _
    calc
      _ ≤ finiteDiamondNorm ((G (Fin.last p)).map - (H (Fin.last p)).map) +
          finiteDiamondNorm ((processWord p G₀).map - (processWord p H₀).map) :=
        diamond_channel_comp_sub_le (processWord p G₀) (processWord p H₀) _ _
      _ ≤ η + (p : ℝ≥0∞) * η := add_le_add (h _) (ih G₀ H₀ (fun i => h i.castSucc))
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Any one-gate cover induces the p-fold cover of full processes, with the
product candidate space and its exact cardinality. -/
theorem processWord_cover {D p : ℕ} {K : Type*} [Fintype K]
    (net : K → QuantumChannel D D) (G : Fin p → QuantumChannel D D) (η : ℝ≥0∞)
    (h : ∀ i, ∃ k, finiteDiamondNorm ((G i).map - (net k).map) ≤ η) :
    (∃ labels : Fin p → K, finiteDiamondNorm ((processWord p G).map -
      (processWord p (fun i => net (labels i))).map) ≤ (p : ℝ≥0∞) * η) ∧
    Fintype.card (Fin p → K) = Fintype.card K ^ p := by
  classical
  choose labels hlabels using h
  exact ⟨⟨labels, processWord_diamond_error G _ η hlabels⟩, by simp⟩

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
