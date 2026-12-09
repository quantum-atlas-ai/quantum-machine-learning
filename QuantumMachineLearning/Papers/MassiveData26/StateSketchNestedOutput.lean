module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedOutputAux
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPreprocessingBudget
public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.DiamondStabilization

/-!

# Output guarantee for the sampled nested state sketch

The sampled circuit computes its scale from the sample prefix and uses
the remaining windows in order. Relative norm accuracy and flattening
are tested only in the proof. The trace norm bound applies to the
output after discarding the seed and sample record.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open HierarchicalSamples (chronologicalPrefix)
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.EncodingCore (IsIsometry.mul)
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open Qatlib.Foundations.PureStateMath (Operator)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelState normalized_relabelState outerProduct_density)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open scoped BigOperators Classical ComplexOrder

noncomputable section
@[expose] public section

private theorem stateSketch_output_le_of_diamond {D E : ℕ} (T : Operator D →ₗ[ℂ] Operator E)
    (ρ : Operator D) {e : ℝ} (he : 0 ≤ e)
    (h : finiteDiamondNorm T ≤ ENNReal.ofReal e) :
    Matrix.traceNorm (T ρ) ≤ e * Matrix.traceNorm ρ := by
  let i := (Equiv.prodUnique (Fin D) (Fin 1)).symm
  let j := (Equiv.prodUnique (Fin E) (Fin 1)).symm
  have hTensor : tensorLeft T (Matrix.reindex i i ρ) = Matrix.reindex j j (T ρ) := rfl
  have hBound := (finiteDiamondNorm_le_iff_uniform D E T e he).1 h 1 (Matrix.reindex i i ρ)
  rwa [hTensor, diamond_traceNorm_reindex, diamond_traceNorm_reindex] at hBound

private theorem stateSketch_density_traceNorm_one {D : ℕ} {ρ : Operator D}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) : ρ.traceNorm = 1 := by
  have h := congrArg Complex.re (hρ.traceNorm_eq_trace.trans ht)
  exact h

private theorem stateSketch_average_reference_output_le {D : ℕ} {O : Type}
    [Fintype O] (p : FinDist O) (R : O → QuantumChannel D D)
    (ρ τ : Operator D) (hρ : ρ.PosSemidef) (hτρ : ρ.trace = 1)
    (hτ : τ.PosSemidef) (hτt : τ.trace = 1)
    (good : O → Prop) [DecidablePred (fun o => ¬good o)] {e δ : ℝ} (he : 0 ≤ e)
    (hgood : ∀ o, good o → ((R o).map ρ - τ).traceNorm ≤ e)
    (hbad : ∑ o ∈ Finset.univ.filter (fun o => ¬good o), p.prob o ≤ δ) :
    ((oracleChannelMean p R).map ρ - τ).traceNorm ≤ e + 2 * δ := by
  have hsum : (∑ o, (p.prob o : ℂ) • τ) = τ := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_one]
    simp
  have heval : (oracleChannelMean p R).map ρ - τ =
      ∑ o, (p.prob o : ℂ) • ((R o).map ρ - τ) := by
    simp only [oracleChannelMean_map, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_sub, Finset.sum_sub_distrib, hsum]
  let penalty (o : O) := if good o then (0 : ℝ) else 2 * p.prob o
  have hbadTerm (o : O) : ((R o).map ρ - τ).traceNorm ≤ 2 := by
    have hR : ((R o).map ρ).traceNorm = 1 :=
      stateSketch_density_traceNorm_one ((R o).completelyPositive.positive hρ)
        (((R o).tracePreserving ρ).trans hτρ)
    rw [sub_eq_add_neg]
    refine (Matrix.traceNorm_add_le _ _).trans_eq ?_
    rw [Matrix.traceNorm_neg, hR, stateSketch_density_traceNorm_one hτ hτt]
    norm_num
  have hterm (o : O) :
      (((p.prob o : ℂ) • ((R o).map ρ - τ)) : Operator D).traceNorm ≤
        e * p.prob o + penalty o := by
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg o)]
    by_cases hg : good o
    · simpa only [penalty, ite_eq_left hg, add_zero, mul_comm (p.prob o) e] using
        mul_le_mul_of_nonneg_left (hgood o hg) (p.nonneg o)
    · refine (mul_le_mul_of_nonneg_left (hbadTerm o) (p.nonneg o)).trans ?_
      dsimp only [penalty]
      rw [ite_eq_right hg, mul_comm (p.prob o) 2]
      exact le_add_of_nonneg_left (mul_nonneg he (p.nonneg o))
  rw [heval]
  refine (diamond_traceNorm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun o _ => hterm o).trans ?_)
  have hp : (∑ o, penalty o) =
      ∑ o ∈ Finset.univ.filter (fun o => ¬good o), 2 * p.prob o := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro o _
    by_cases hg : good o <;> simp [penalty, hg]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, mul_one, hp, ← Finset.mul_sum]
  exact add_le_add (le_refl e) (mul_le_mul_of_nonneg_left hbad (by norm_num : (0 : ℝ) ≤ 2))

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Inert" => (Bool × (Bool × (Bool × Bool)))
local notation "Dimension(" n "," W ")" => ((2 * 2 ^ n) * W)

/-- The number of source phase calls in the two compiled words. -/
def stateSketchNestedQueryCount (φ ψ : List ℝ) : ℕ :=
  sampledSineNestedRecordWidth (cppCompile (sourceRealFamily φ)) *
    (cppCounts (cppCompile (sourceRealFamily ψ))).1

/-- Each outer call uses the entire inner word, with two phase calls for
each inner query. -/
theorem stateSketchNestedQueryCount_eq {φ ψ : List ℝ}
    (hφ : (cppCounts (cppCompile (sourceRealFamily φ))).1 = φ.length)
    (hψ : (cppCounts (cppCompile (sourceRealFamily ψ))).1 = ψ.length) :
    stateSketchNestedQueryCount φ ψ = 2 * φ.length * ψ.length := by
  simp only [stateSketchNestedQueryCount, sampledSineNestedRecordWidth, hφ, hψ]

/-- The actual sampled CPP circuit followed by the same decoder as the
ideal reference preparation. -/
def stateSketchNestedSampledPreparation {n W M : ℕ} (inert : Inert ≃ Fin W)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (B ell : ℝ)
    (window : ℕ → Fin M → Data(n)) (φ ψ : List ℝ) :
    QuantumChannel (Dimension(n,W)) (Dimension(n,W)) :=
  let h := stateSketchSine_projectedUnitaryEncoding (fun _ : Data(n) => (0 : ℝ))
  let hL := sourceAverageClean_isometry h.left_isometry
  let hR := IsIsometry.mul (sourceAverageClean_isometry h.right_isometry)
    (stateSketchUniformColumn_isometry n)
  (stateSketchNestedDecoderChannel inert x).comp
    (sampledSineNestedSampledCircuit inert
      (rangeProjector_isOrthogonalProjector h.right_isometry)
      (rangeProjector_isOrthogonalProjector h.left_isometry)
      (rangeProjector_isOrthogonalProjector hR)
      (rangeProjector_isOrthogonalProjector hL)
      b x (stateSketchInteractionTime n B ell) window
      (cppCompile (sourceRealFamily φ)) (cppCompile (sourceRealFamily ψ)))

/-- The sampled preparation with the observed norm estimate. If the
estimate is zero we use the identity channel. -/
def stateSketchNestedChronologicalPreparation {n W N base M : ℕ}
    (inert : Inert ≃ Fin W) (b : Data(n) → ℝ) (x : SignCube (Data(n)))
    (ell : ℝ) (φ ψ : List ℝ) (hfit : base + stateSketchNestedQueryCount φ ψ * M ≤ N)
    (record : Fin N → Data(n)) : QuantumChannel (Dimension(n,W)) (Dimension(n,W)) :=
  let hbase : base ≤ N := by omega
  let B := stateSketchSquaredNormEstimate b (chronologicalPrefix hbase record)
  if 0 < B then
    stateSketchNestedSampledPreparation inert b x B ell
      (sampledSineNestedStreamWindows hfit record) φ ψ
  else QuantumChannel.id (Dimension(n,W))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
/-- Prepare the normalized real data on the actual output frame, using
chronological sample windows and one input-independent pair of phase tables.
The errors consist of sampling, deterministic compilation, and the two
preprocessing failure probabilities. -/
theorem HierarchicalSamples.stateSketch_nested_output_traceNorm_le
    {A S : Type} {n W : ℕ} [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Data(n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hn : 0 < n)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (X : S → SignCube (Data(n)))
    (hX : KWiseIndependent X (2 * ⌊Real.logb 2 ((2 : ℝ) ^ n / δ)⌋₊))
    (inert : Inert ≃ Fin W)
    (εdet : ℝ) (hdetPos : 0 < εdet) (hdetOne : εdet ≤ 1) :
    let ell := Real.logb 2 ((2 : ℝ) ^ n / δ)
    let g := stateSketchNestedOuterBudget ell εdet
    ∃ φ ψ : List ℝ,
      (φ.length : ℝ) ≤ (stateSketchConcreteInnerCountConstant + 2) *
        (1 + Real.log (g / εdet)) ∧
      (ψ.length : ℝ) ≤ g ∧
      stateSketchNestedQueryCount φ ψ = 2 * φ.length * ψ.length ∧
      φ.length % 2 = 1 ∧ ψ.length % 2 = 1 ∧
      ∀ (b : Data(n) → ℝ), 0 < (∑ j, b j ^ 2) →
        ∀ {base M cycles : ℕ}, 0 < base → 0 < M →
          ∀ (hfit : base + stateSketchNestedQueryCount φ ψ * M ≤ cycles * scales.prod)
            (εwin : ℝ), 0 < εwin →
            6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / εwin ≤ (M : ℝ) →
            let N := cycles * scales.prod
            let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
            let sampled (sw : S × (Fin N → Data(n))) :=
              stateSketchNestedChronologicalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
            let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
            let ρ := outerProduct (relabelState number (stateSketchNestedPreparationInput n))
            let τ := outerProduct (relabelState number (stateSketchNestedPreparationTarget n b))
            ((oracleChannelMean p sampled).map ρ - τ).traceNorm ≤
              (stateSketchNestedQueryCount φ ψ : ℝ) * εwin + 2 * εdet + 2 * δ +
                8 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base := by
  let ell := Real.logb 2 ((2 : ℝ) ^ n / δ)
  let k := ⌊ell⌋₊
  have hnL : (n : ℝ) ≤ ell := by
    dsimp only [ell]
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_natCast, le_div_iff₀ hδ]
    exact mul_le_of_le_one_right (by positivity) hδ₁
  have hell : 1 ≤ ell := (by exact_mod_cast Nat.succ_le_of_lt hn : (1 : ℝ) ≤ n).trans hnL
  have hnk : n ≤ k := Nat.le_floor hnL
  have hk : 0 < k := hn.trans_le hnk
  have hkell : (k : ℝ) ≤ ell := Nat.floor_le (by linarith)
  obtain ⟨φ, ψ, hφlen, hψlen, hφcount, hψcount, hφ, hψ, href⟩ :=
    stateSketch_nested_reference_preparation_uniform hell hdetPos hdetOne
  refine ⟨φ, ψ, hφlen, hψlen, stateSketchNestedQueryCount_eq hφcount hψcount, hφ, hψ, ?_⟩
  intro b hb base M cycles hbasePos hM hfit εwin hwin hcount
  let N := cycles * scales.prod
  let O := S × (Fin N → Data(n))
  let hbase : base ≤ N := by omega
  let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
  let B (sw : O) := stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
  let s : ℝ := ∑ j, b j ^ 2
  let normOK (sw : O) := s / 2 ≤ B sw ∧ B sw ≤ 3 * s / 2
  let flattened (sw : O) := ∀ i, |stateSketchSignedHadamard n b (X sw.1) i| ≤
    Real.sqrt (2 * ell * (s / (2 : ℝ) ^ n))
  let good (sw : O) := flattened sw ∧ normOK sw
  let A (sw : O) := stateSketchNestedChronologicalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
  let A' (sw : O) := if normOK sw then
    stateSketchNestedSampledPreparation inert b (X sw.1) (B sw) ell
      (sampledSineNestedStreamWindows hfit sw.2) φ ψ else A sw
  let R (sw : O) := if normOK sw then
    stateSketchNestedReferencePreparation inert b (X sw.1) (B sw) ell φ ψ else A sw
  have hA : A' = A := by
    funext sw
    by_cases h : normOK sw
    · have hB : 0 < B sw := (show 0 < s / 2 by exact div_pos hb (by norm_num)).trans_le h.1
      simp only [A', ite_eq_left h, A, stateSketchNestedChronologicalPreparation, B, ite_eq_left hB]
    · simp only [A', ite_eq_right h]
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let input := stateSketchNestedPreparationInput n
  let target := stateSketchNestedPreparationTarget n b
  let ρ := outerProduct (relabelState number input)
  let τ := outerProduct (relabelState number target)
  have hρ := outerProduct_density (normalized_relabelState number
    (stateSketchNestedPreparationInput_normalized n))
  have hτ := outerProduct_density (normalized_relabelState number
    (stateSketchNestedPreparationTarget_normalized n b hb))
  have hρnorm : ρ.traceNorm = 1 := stateSketch_density_traceNorm_one hρ.1 hρ.2
  let iso := stateSketchSine_projectedUnitaryEncoding (fun _ : Data(n) => (0 : ℝ))
  let hL := sourceAverageClean_isometry iso.left_isometry
  let hR := IsIsometry.mul (sourceAverageClean_isometry iso.right_isometry)
    (stateSketchUniformColumn_isometry n)
  have hPhase := H.stateSketch_nested_stream_diamond_le hH i₀ hM inert
    (rangeProjector_isOrthogonalProjector iso.right_isometry)
    (rangeProjector_isOrthogonalProjector iso.left_isometry)
    (rangeProjector_isOrthogonalProjector hR) (rangeProjector_isOrthogonalProjector hL)
    (cppCompile (sourceRealFamily φ)) (cppCompile (sourceRealFamily ψ)) hfit
    b hb X hk hnk hX hmarginal ell εwin (by linarith) hkell hwin hcount
    (fun seed => stateSketchNestedDecoderChannel inert (X seed)) A
  let d := (stateSketchNestedQueryCount φ ψ : ℝ) * εwin
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have dPhase :
      finiteDiamondNorm ((oracleChannelMean p A).map - (oracleChannelMean p R).map) ≤
        ENNReal.ofReal d := by
    rw [← hA]
    exact hPhase
  have hsample := stateSketch_output_le_of_diamond
    ((oracleChannelMean p A).map - (oracleChannelMean p R).map) ρ hd dPhase
  rw [hρnorm, mul_one] at hsample
  change ((oracleChannelMean p A).map ρ - (oracleChannelMean p R).map ρ).traceNorm ≤ d at hsample
  have hbad :
      ∑ sw ∈ Finset.univ.filter (fun sw => ¬good sw), p.prob sw ≤
        δ + 4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base :=
    H.stateSketch_joint_preprocessing_failure_mass i₀ hbase hbasePos hmarginal b hb hn δ hδ hδ₁ X hX
  have hpoint (sw : O) (hsw : good sw) : ((R sw).map ρ - τ).traceNorm ≤ 2 * εdet := by
    obtain ⟨P, hP, himage, hdiam⟩ := href n W inert b (X sw.1) hb hsw.2.1 hsw.2.2 hsw.1
    have himage' := stateSketchNumberedUnitaryChannel_pure_image number P hP input target himage
    have hEval := stateSketch_output_le_of_diamond
      ((stateSketchNestedReferencePreparation inert b (X sw.1) (B sw) ell φ ψ).map -
        (stateSketchNumberedUnitaryChannel number P hP).map) ρ (by positivity) hdiam
    change ((stateSketchNestedReferencePreparation inert b (X sw.1) (B sw) ell φ ψ).map ρ -
      (stateSketchNumberedUnitaryChannel number P hP).map ρ).traceNorm ≤ _ at hEval
    rw [himage', hρnorm, mul_one] at hEval
    simpa only [R, ite_eq_left hsw.2] using hEval
  have hRef := stateSketch_average_reference_output_le p R ρ τ
    hρ.1 hρ.2 hτ.1 hτ.2 good (δ := δ + 4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base)
    (by positivity) hpoint hbad
  change ((oracleChannelMean p A).map ρ - τ).traceNorm ≤ _
  calc
    _ = (((oracleChannelMean p A).map ρ - (oracleChannelMean p R).map ρ) +
      ((oracleChannelMean p R).map ρ - τ)).traceNorm := by rw [sub_add_sub_cancel]
    _ ≤ _ := (Matrix.traceNorm_add_le _ _).trans ((add_le_add hsample hRef).trans_eq (by ring))

end
end
end QuantumMachineLearning.Papers.MassiveData26
