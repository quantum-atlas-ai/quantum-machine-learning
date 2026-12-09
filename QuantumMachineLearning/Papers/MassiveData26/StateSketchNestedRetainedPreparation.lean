module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchAccuracyAllocation
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedOutput
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchRetainedFailureBridge

/-!

# Retained-record diamond bound for the sampled nested preparation

The comparator is an exact state preparation on the same frame for every
seed and norm estimate. The expected diamond error conditions on the draw
of the seed and the chronological prefix used to estimate the norm.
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
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open scoped BigOperators Classical

noncomputable section
@[expose] public section

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Workspace(" n ")" => (Bool × (Bool × (Bool × (Bool × (Bool × Data(n))))))
local notation "Inert" => (Bool × (Bool × (Bool × Bool)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
/-- Forward expected conditional diamond guarantee for the sampled nested
preparation. One pair of phase tables works for all nonzero vectors, and the
exact comparator depends only on the sign function and the norm estimate.
The two failure events contribute at most twice their total mass. -/
theorem HierarchicalSamples.stateSketch_nested_exact_retained_diamond_le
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
        ∃ P : SignCube (Data(n)) → ℝ → Matrix.unitaryGroup (Workspace(n)) ℂ,
          (∀ x B, (P x B : Matrix (Workspace(n)) (Workspace(n)) ℂ) *ᵥ
            stateSketchNestedPreparationInput n = stateSketchNestedPreparationTarget n b) ∧
          ∀ {base M cycles : ℕ}, 0 < base → 0 < M →
            ∀ (hfit : base + stateSketchNestedQueryCount φ ψ * M ≤ cycles * scales.prod)
              (εwin : ℝ), 0 < εwin →
              6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / εwin ≤ (M : ℝ) →
              let N := cycles * scales.prod
              let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
              let read := stateSketchRetainedObservation (S := S) (Z := Data(n))
                (show base ≤ N by omega)
              let sampled (sw : S × (Fin N → Data(n))) :=
                stateSketchNestedChronologicalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
              let number :=
                sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
              let exactPrep (g : S × (Fin base → Data(n))) :=
                let U := P (X g.1) (stateSketchSquaredNormEstimate b g.2)
                stateSketchNumberedUnitaryChannel number U.1 U.2
              ∑ g, ENNReal.ofReal ((observe p read).prob g) * finiteDiamondNorm
                ((oracleChannelMean (observationFiberLaw p read g) sampled).map -
                  (exactPrep g).map) ≤
                ENNReal.ofReal ((stateSketchNestedQueryCount φ ψ : ℝ) * εwin + 2 * εdet +
                  2 * (δ + 4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base)) := by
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
  intro b hb
  let s : ℝ := ∑ j, b j ^ 2
  let normOK (B : ℝ) := s / 2 ≤ B ∧ B ≤ 3 * s / 2
  let flattened (x : SignCube (Data(n))) := ∀ i, |stateSketchSignedHadamard n b x i| ≤
    Real.sqrt (2 * ell * (s / (2 : ℝ) ^ n))
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let input := stateSketchNestedPreparationInput n
  let target := stateSketchNestedPreparationTarget n b
  obtain ⟨P₀, hP₀, htarget₀, _⟩ := stateSketch_exact_target_unitary
    (1 : Matrix (Workspace(n)) (Workspace(n)) ℂ) (unitaryGroup _ _).one_mem
    (stateSketchNestedPreparationInput_normalized n)
    (stateSketchNestedPreparationTarget_normalized n b hb) (le_refl _)
  have hPrep (x : SignCube (Data(n))) (B : ℝ) :
      ∃ U : Matrix.unitaryGroup (Workspace(n)) ℂ, U.1 *ᵥ input = target ∧
        (flattened x ∧ normOK B → finiteDiamondNorm
          ((stateSketchNestedReferencePreparation inert b x B ell φ ψ).map -
            (stateSketchNumberedUnitaryChannel number U.1 U.2).map) ≤ ENNReal.ofReal (2 * εdet)) := by
    by_cases hgood : flattened x ∧ normOK B
    · obtain ⟨P, hP, himage, hdiam⟩ := href n W inert b x hb hgood.2.1 hgood.2.2 hgood.1
      exact ⟨⟨P, hP⟩, himage, fun _ => hdiam⟩
    · exact ⟨⟨P₀, hP₀⟩, htarget₀, fun h => (hgood h).elim⟩
  let P (x : SignCube (Data(n))) (B : ℝ) := (hPrep x B).choose
  refine ⟨P, fun x B => (hPrep x B).choose_spec.1, ?_⟩
  intro base M cycles hbasePos hM hfit εwin hwin hcount
  let N := cycles * scales.prod
  let O := S × (Fin N → Data(n))
  let G := S × (Fin base → Data(n))
  let hbase : base ≤ N := by omega
  let read : O → G := stateSketchRetainedObservation hbase
  let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
  let B (g : G) := stateSketchSquaredNormEstimate b g.2
  let good (g : G) := flattened (X g.1) ∧ normOK (B g)
  let sampled (sw : O) := stateSketchNestedChronologicalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
  let actual (sw : O) := if normOK (B (read sw)) then
    stateSketchNestedSampledPreparation inert b (X sw.1) (B (read sw)) ell
      (sampledSineNestedStreamWindows hfit sw.2) φ ψ else sampled sw
  let ref (sw : O) := if normOK (B (read sw)) then
    stateSketchNestedReferencePreparation inert b (X sw.1) (B (read sw)) ell φ ψ else sampled sw
  have hActual : actual = sampled := by
    funext sw
    by_cases h : normOK (B (read sw))
    · have hB : 0 < B (read sw) := (show 0 < s / 2 by exact div_pos hb (by norm_num)).trans_le h.1
      simp only [actual, ite_eq_left h, sampled, stateSketchNestedChronologicalPreparation,
        show stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2) =
          B (read sw) from rfl, ite_eq_left hB]
    · simp only [actual, ite_eq_right h]
  let iso := stateSketchSine_projectedUnitaryEncoding (fun _ : Data(n) => (0 : ℝ))
  let hL := sourceAverageClean_isometry iso.left_isometry
  let hR := IsIsometry.mul (sourceAverageClean_isometry iso.right_isometry)
    (stateSketchUniformColumn_isometry n)
  have hPhase := H.stateSketch_nested_stream_retained_diamond_le hH i₀ hM inert
    (rangeProjector_isOrthogonalProjector iso.right_isometry)
    (rangeProjector_isOrthogonalProjector iso.left_isometry)
    (rangeProjector_isOrthogonalProjector hR) (rangeProjector_isOrthogonalProjector hL)
    (cppCompile (sourceRealFamily φ)) (cppCompile (sourceRealFamily ψ)) hfit
    b hb X hk hnk hX hmarginal ell εwin (by linarith) hkell hwin hcount
    (fun seed => stateSketchNestedDecoderChannel inert (X seed)) sampled
  let pG := observe p read
  let Amean (g : G) := oracleChannelMean (observationFiberLaw p read g) sampled
  let Rmean (g : G) := oracleChannelMean (observationFiberLaw p read g) ref
  let exactPrep (g : G) :=
    let U := P (X g.1) (B g)
    stateSketchNumberedUnitaryChannel number U.1 U.2
  let d := (stateSketchNestedQueryCount φ ψ : ℝ) * εwin
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hSample : ∑ g, ENNReal.ofReal (pG.prob g) *
      finiteDiamondNorm ((Amean g).map - (Rmean g).map) ≤ ENNReal.ofReal d := by
    dsimp only [Amean, Rmean]
    rw [← hActual]
    exact hPhase
  have hDet (g : G) (hg : good g) (hp : 0 < pG.prob g) :
      finiteDiamondNorm ((Rmean g).map - (exactPrep g).map) ≤ ENNReal.ofReal (2 * εdet) := by
    let C := stateSketchNestedReferencePreparation inert b (X g.1) (B g) ell φ ψ
    have hMean : (Rmean g).map = C.map := by
      have hEq := stateSketch_observation_fiber_mean_congr p read g hp ref (fun _ => C) (by
        intro sw he
        have hs : sw.1 = g.1 := congrArg Prod.fst he
        simp only [ref, he, ite_eq_left hg.2, hs, C])
      rw [hEq, oracleChannelMean_map, ← Finset.sum_smul, ← Complex.ofReal_sum,
        (observationFiberLaw p read g).sum_one]
      simp
    rw [hMean]
    exact (hPrep (X g.1) (B g)).choose_spec.2 hg
  let failure := δ + 4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base
  have hFail : eventMass pG (fun g => ¬ good g) ≤ failure := by
    have hFull := H.stateSketch_joint_preprocessing_failure_mass i₀ hbase hbasePos hmarginal
      b hb hn δ hδ hδ₁ X hX
    refine (le_of_eq ?_).trans hFull
    exact stateSketch_observation_failure_mass p read (fun g : G => ¬ good g)
  have hBad : ∑ g ∈ Finset.univ.filter (fun g => ¬ good g), ENNReal.ofReal (pG.prob g) ≤
      ENNReal.ofReal failure := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => pG.nonneg g)]
    exact ENNReal.ofReal_le_ofReal hFail
  change ∑ g, ENNReal.ofReal (pG.prob g) *
    finiteDiamondNorm ((Amean g).map - (exactPrep g).map) ≤ ENNReal.ofReal (d + 2 * εdet + 2 * failure)
  apply stateSketch_retained_exact_channel_budget pG Amean Rmean exactPrep good hd (by positivity) _ _ hDet hBad
  · have := H.repetition_number_nonneg i₀
    dsimp only [failure]
    positivity
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)).trans hSample

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
/-- A uniform choice of the phase tables and chronological window lengths
attains the requested expected conditional diamond error. The exact
comparator prepares the normalized data for every retained estimate. -/
theorem HierarchicalSamples.stateSketch_nested_exact_retained_accuracy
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
            stateSketchNestedPreparationInput n = stateSketchNestedPreparationTarget n b) ∧
          ∀ {cycles : ℕ} (hfit : base + Q * M ≤ cycles * scales.prod),
            let N := cycles * scales.prod
            let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
            let read := stateSketchRetainedObservation (S := S) (Z := Data(n))
              (show base ≤ N by omega)
            let sampled (sw : S × (Fin N → Data(n))) :=
              stateSketchNestedChronologicalPreparation inert b (X sw.1) ell φ ψ hfit sw.2
            let number :=
              sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
            let exactPrep (g : S × (Fin base → Data(n))) :=
              let U := P (X g.1) (stateSketchSquaredNormEstimate b g.2)
              stateSketchNumberedUnitaryChannel number U.1 U.2
            ∑ g, ENNReal.ofReal ((observe p read).prob g) * finiteDiamondNorm
              ((oracleChannelMean (observationFiberLaw p read g) sampled).map -
                (exactPrep g).map) ≤ ENNReal.ofReal ε := by
  let δ := ε / 8
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hδ₁ : δ ≤ 1 := by dsimp only [δ]; linarith
  obtain ⟨φ, ψ, hφlen, hψlen, hq, hφ, hψ, hprepare⟩ :=
    H.stateSketch_nested_exact_retained_diamond_le hH i₀ hn hmarginal δ hδ hδ₁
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
  intro b hb
  obtain ⟨P, hExact, hBound⟩ := hprepare b hb
  refine ⟨P, hExact, ?_⟩
  intro cycles hfit
  have hcountWin : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / εwin ≤ (M : ℝ) := by
    rw [mul_assoc]
    exact hwindow
  refine (hBound hbase hM hfit εwin hεwin hcountWin).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    (Q : ℝ) * εwin + 2 * δ + 2 * (δ + 4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / base) =
        (Q : ℝ) * εwin + 2 * δ + 2 * δ + 8 * a / base := by dsimp only [a]; ring
    _ ≤ ε := haccuracy

end
end
end QuantumMachineLearning.Papers.MassiveData26
