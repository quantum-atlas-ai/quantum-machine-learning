module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchAccuracyAllocation
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedOutput

/-!

# Sample counts for nested state sketching at a prescribed accuracy
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.BooleanFourier.KwiseMoments (KWiseIndependent)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelState)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Inert" => (Bool × (Bool × (Bool × Bool)))

set_option maxHeartbeats 1500000 in
/-- Choose the phase tables and sample counts before reading the stream. For
any length containing the required windows, the same sampled preparation
approximates the normalized input data to the prescribed trace norm error. -/
theorem HierarchicalSamples.stateSketch_nested_output_accuracy
    {A S : Type} {n W : ℕ} [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Data(n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hn : 0 < n)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (inert : Inert ≃ Fin W)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (X : S → SignCube (Data(n)))
    (hX : KWiseIndependent X (2 * ⌊Real.logb 2 ((2 : ℝ) ^ n / (ε / 8))⌋₊)) :
    let ell := Real.logb 2 ((2 : ℝ) ^ n / (ε / 8))
    let g := stateSketchNestedOuterBudget ell (ε / 8)
    let a := H.repetitionNumber i₀ * (2 : ℝ) ^ n
    ∃ (φ ψ : List ℝ) (base M : ℕ),
      let Q := stateSketchNestedQueryCount φ ψ
      (φ.length : ℝ) ≤ (stateSketchConcreteInnerCountConstant + 2) *
        (1 + Real.log (g / (ε / 8))) ∧
      (ψ.length : ℝ) ≤ g ∧ Q = 2 * φ.length * ψ.length ∧ 0 < base ∧ 0 < M ∧
      ((base + Q * M : ℕ) : ℝ) ≤ 1 + (Q : ℝ) + 32 * a / ε + 24 * a * (Q : ℝ) ^ 2 / ε ∧
      ∀ (b : Data(n) → ℝ), 0 < (∑ j, b j ^ 2) →
        ∀ {cycles : ℕ} (hfit : base + Q * M ≤ cycles * scales.prod),
          let N := cycles * scales.prod
          let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
          let sampled (sw : S × (Fin N → Data(n))) :=
            stateSketchNestedChronologicalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
          let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
          let ρ := outerProduct (relabelState number (stateSketchNestedPreparationInput n))
          let τ := outerProduct (relabelState number (stateSketchNestedPreparationTarget n b))
          ((oracleChannelMean p sampled).map ρ - τ).traceNorm ≤ ε := by
  let δ := ε / 8
  have hδ : 0 < δ := by exact div_pos hε (by norm_num)
  have hδ₁ : δ ≤ 1 := by dsimp only [δ]; linarith
  obtain ⟨φ, ψ, hφlen, hψlen, hq, hφ, hψ, hprepare⟩ :=
    H.stateSketch_nested_output_traceNorm_le hH i₀ hn hmarginal δ hδ hδ₁
      X hX inert δ hδ hδ₁
  let Q := stateSketchNestedQueryCount φ ψ
  have hQ : 0 < Q := by
    have hφ' : 0 < φ.length := by omega
    have hψ' : 0 < ψ.length := by omega
    rw [show Q = 2 * φ.length * ψ.length from hq]
    positivity
  let a := H.repetitionNumber i₀ * (2 : ℝ) ^ n
  have ha : 0 ≤ a := mul_nonneg (H.repetition_number_nonneg i₀) (by positivity)
  let base := max 1 ⌈32 * a / ε⌉₊
  let M := max 1 ⌈24 * a * (Q : ℝ) / ε⌉₊
  let εwin := ε / (4 * (Q : ℝ))
  obtain ⟨hbase, hM, hεwin, hwindow, haccuracy, hcount⟩ :=
    stateSketchExplicitAccuracyAllocation (Q := Q) (a := a) hQ ha hε
  refine ⟨φ, ψ, base, M, hφlen, hψlen, hq, hbase, hM, hcount, ?_⟩
  intro b hb cycles hfit
  have hcountWin : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / εwin ≤ (M : ℝ) := by
    rw [mul_assoc]
    exact hwindow
  refine (hprepare b hb hbase hM hfit εwin hεwin hcountWin).trans ?_
  simpa only [a, δ, mul_assoc] using haccuracy

end
end
end QuantumMachineLearning.Papers.MassiveData26
