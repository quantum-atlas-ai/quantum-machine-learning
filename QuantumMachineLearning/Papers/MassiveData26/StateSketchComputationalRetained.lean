module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchComputationalFrames
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedRetainedPreparation

/-!

# Transfer of retained-record error across the fixed computational frames
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.BooleanFourier.KwiseMoments (KWiseIndependent)
open Qatlib.Foundations.PureStateMath (Ket ZeroStr)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelState)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private theorem oracleChannelMean_comp_fixed_map {D : ℕ} {Ω : Type}
    [Fintype Ω] (p : FinDist Ω) (post pre : QuantumChannel D D)
    (A : Ω → QuantumChannel D D) :
    (oracleChannelMean p (fun ω => post.comp ((A ω).comp pre))).map =
      post.map.comp ((oracleChannelMean p A).map.comp pre.map) := by
  apply LinearMap.ext
  intro ρ
  simp only [oracleChannelMean_map, QuantumChannel.comp, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]

/-- Fixed input and output channels do not increase the expected conditional
diamond distance of a sampled channel to its retained-record comparator. -/
theorem stateSketch_retained_sandwich_diamond_le {D : ℕ} {Ω G : Type}
    [Fintype Ω] [Fintype G] (p : FinDist Ω) (read : Ω → G)
    (A : Ω → QuantumChannel D D) (P : G → QuantumChannel D D)
    (pre post : QuantumChannel D D) :
    (∑ g, ENNReal.ofReal ((observe p read).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p read g)
          (fun ω => post.comp ((A ω).comp pre))).map -
          (post.comp ((P g).comp pre)).map)) ≤
    ∑ g, ENNReal.ofReal ((observe p read).prob g) * finiteDiamondNorm
      ((oracleChannelMean (observationFiberLaw p read g) A).map - (P g).map) := by
  apply Finset.sum_le_sum
  intro g _
  apply mul_le_mul (le_refl _) _ bot_le bot_le
  rw [oracleChannelMean_comp_fixed_map]
  let E := (oracleChannelMean (observationFiberLaw p read g) A).map - (P g).map
  have h : post.map.comp ((oracleChannelMean (observationFiberLaw p read g) A).map.comp pre.map) -
      (post.comp ((P g).comp pre)).map = post.map.comp (E.comp pre.map) := by
    apply LinearMap.ext
    intro ρ
    simp only [E, QuantumChannel.comp, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  rw [h]
  exact (finiteDiamondNorm_channel_comp_le _ post).trans (finiteDiamondNorm_comp_channel_le _ pre)

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Workspace(" n ")" => (Bool × (Bool × (Bool × (Bool × (Bool × Data(n))))))
local notation "Inert" => (Bool × (Bool × (Bool × Bool)))

/-- The adjoint of the fixed left frame is the unitary used at readout. -/
theorem stateSketchComputationalTargetGate_adjoint_unitary (n : ℕ) :
    (stateSketchComputationalTargetGate n)ᴴ ∈ Matrix.unitaryGroup (Workspace(n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp (stateSketchComputationalTargetGate_unitary n))

/-- Add the fixed computational-register entrance and exit to the sampled
nested preparation. -/
def stateSketchNestedComputationalPreparation {n W N base M : ℕ}
    (inert : Inert ≃ Fin W) (b : Data(n) → ℝ) (x : SignCube (Data(n)))
    (ell : ℝ) (φ ψ : List ℝ) (hfit : base + stateSketchNestedQueryCount φ ψ * M ≤ N)
    (record : Fin N → Data(n)) : QuantumChannel ((2 * 2 ^ n) * W) ((2 * 2 ^ n) * W) :=
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let pre := stateSketchNumberedUnitaryChannel number _ (stateSketchComputationalInputGate_unitary n)
  let post :=
    stateSketchNumberedUnitaryChannel number _ (stateSketchComputationalTargetGate_adjoint_unitary n)
  post.comp ((stateSketchNestedChronologicalPreparation inert b x ell φ ψ hfit record).comp pre)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
/-- A uniform choice of the phase tables and chronological window lengths
attains the requested expected conditional diamond error in the
computational registers. The exact comparator sends the zero input to the
normalized vector with clean ancillary registers for every estimate. -/
theorem HierarchicalSamples.stateSketch_nested_computational_retained_accuracy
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
        ∃ P : SignCube (Data(n)) → ℝ → Matrix.unitaryGroup (Workspace(n)) ℂ,
          (∀ x B, (P x B : Matrix (Workspace(n)) (Workspace(n)) ℂ) *ᵥ
            stateSketchComputationalWorkspaceState n
              (relabelState (forrelationAddressEquiv n).symm (Ket (ZeroStr n))) =
            stateSketchComputationalWorkspaceState n
              (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))) ∧
          ∀ {cycles : ℕ} (hfit : base + Q * M ≤ cycles * scales.prod),
            let N := cycles * scales.prod
            let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
            let read := stateSketchRetainedObservation (S := S) (Z := Data(n))
              (show base ≤ N by omega)
            let sampled (sw : S × (Fin N → Data(n))) :=
              stateSketchNestedComputationalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
            let number :=
              sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
            let exactPrep (g : S × (Fin base → Data(n))) :=
              let U := P (X g.1) (stateSketchSquaredNormEstimate b g.2)
              stateSketchNumberedUnitaryChannel number U.1 U.2
            ∑ g, ENNReal.ofReal ((observe p read).prob g) * finiteDiamondNorm
              ((oracleChannelMean (observationFiberLaw p read g) sampled).map -
                (exactPrep g).map) ≤ ENNReal.ofReal ε := by
  obtain ⟨φ, ψ, base, M, hφlen, hψlen, hQ, hbase, hM, hcount, hPrepare⟩ :=
    H.stateSketch_nested_exact_retained_accuracy hH i₀ hn hmarginal inert ε hε hε₁ X hX
  refine ⟨φ, ψ, base, M, hφlen, hψlen, hQ, hbase, hM, hcount, ?_⟩
  intro b hb
  obtain ⟨P, hTarget, hBound⟩ := hPrepare b hb
  let Tin := stateSketchComputationalInputGate n
  let Tout := stateSketchComputationalTargetGate n
  let G := Matrix.unitaryGroup (Workspace(n)) ℂ
  let V (x : SignCube (Data(n))) (B : ℝ) : G :=
    ⟨Toutᴴ * (P x B).1 * Tin, G.mul_mem
      (G.mul_mem (stateSketchComputationalTargetGate_adjoint_unitary n) (P x B).2)
      (stateSketchComputationalInputGate_unitary n)⟩
  refine ⟨V, ?_, ?_⟩
  · intro x B
    have hi : Tin *ᵥ stateSketchComputationalWorkspaceState n
        (relabelState (forrelationAddressEquiv n).symm (Ket (ZeroStr n))) =
          stateSketchNestedPreparationInput n := stateSketchComputationalInputGate_prepares n
    have ho : Tout *ᵥ stateSketchComputationalWorkspaceState n
        (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ)) =
          stateSketchNestedPreparationTarget n b := stateSketchComputationalTargetGate_prepares n b
    have ht : Toutᴴ * Tout = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp (stateSketchComputationalTargetGate_unitary n))
    dsimp only [V]
    rw [← Matrix.mulVec_mulVec, hi, ← Matrix.mulVec_mulVec, hTarget x B, ← ho,
      Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  · intro cycles hfit
    let N := cycles * scales.prod
    let ell := Real.logb 2 ((2 : ℝ) ^ n / (ε / 8))
    let law := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let read := stateSketchRetainedObservation (S := S) (Z := Data(n))
      (show base ≤ N by omega)
    let sampled (sw : S × (Fin N → Data(n))) :=
      stateSketchNestedChronologicalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
    let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
    let pre := stateSketchNumberedUnitaryChannel number Tin (stateSketchComputationalInputGate_unitary n)
    let post :=
      stateSketchNumberedUnitaryChannel number Toutᴴ (stateSketchComputationalTargetGate_adjoint_unitary n)
    let Pch (g : S × (Fin base → Data(n))) :=
      let U := P (X g.1) (stateSketchSquaredNormEstimate b g.2)
      stateSketchNumberedUnitaryChannel number U.1 U.2
    let Vch (g : S × (Fin base → Data(n))) :=
      let U := V (X g.1) (stateSketchSquaredNormEstimate b g.2)
      stateSketchNumberedUnitaryChannel number U.1 U.2
    have hMap (g : S × (Fin base → Data(n))) :
        (Vch g).map = (post.comp ((Pch g).comp pre)).map := by
      simp only [Vch, V, post, Pch, pre, stateSketchNumberedUnitaryChannel,
        QuantumChannel.comp, conjBranch_comp, Matrix.submatrix_mul_equiv, mul_assoc]
    change (∑ g, ENNReal.ofReal ((observe law read).prob g) * finiteDiamondNorm
      ((oracleChannelMean (observationFiberLaw law read g)
        (fun sw => post.comp ((sampled sw).comp pre))).map - (Vch g).map)) ≤ ENNReal.ofReal ε
    simp_rw [hMap]
    exact (stateSketch_retained_sandwich_diamond_le law read sampled Pch pre post).trans (hBound hfit)

end
end
end QuantumMachineLearning.Papers.MassiveData26
