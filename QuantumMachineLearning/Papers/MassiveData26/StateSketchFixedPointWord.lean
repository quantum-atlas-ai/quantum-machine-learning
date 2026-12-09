module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchRankOneAmplification
public import Qatlib.Concepts.QsvtCore.ApproxToolkit.NearoptimalSignWindow
public import Qatlib.Concepts.QsvtCore.QsVtMain.LengthQSVT
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

/-!
# Phase-sensitive fixed-point word for a one-column success block

Theorem 27 of Gilyén–Su–Low–Wiebe, arXiv:1806.01838, uses a real odd
sign response on the sole positive singular value. Its real overlap gives
a Euclidean error for the full ambient output, including the unsuccessful
sector and the relative phase.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability (HasRealParity)
open Qatlib.Concepts.QsvtCore.ApproxToolkit
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped BigOperators

noncomputable section
@[expose] public section

private theorem normalized_rectangular_mulVec {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {F : Matrix H I ℂ} (hF : IsIsometry F) {v : QState I} (hv : Normalized v) :
    Normalized (F *ᵥ v) := by
  have hF' : Fᴴ * F = 1 := hF
  apply (normalized_iff_inner_self _).2
  rw [inner_mulVec_left_rect, Matrix.mulVec_mulVec, hF', Matrix.one_mulVec]
  exact (normalized_iff_inner_self _).1 hv

/-- The exact real amplitude in a one-column success block controls phase-sensitive
Euclidean distance on the full output space. -/
theorem rankOne_compiled_euclidean_sq {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {W : Matrix H H ℂ} {L : Matrix H I ℂ} {R : Matrix H Unit ℂ}
    {v : QState I} {y : ℝ} (hv : Normalized v)
    (h : ProjectedUnitaryEncoding ((y : ℂ) • Matrix.of (fun i (_ : Unit) => v i)) W L R) :
    ‖toEuclidean_fromVec (L *ᵥ v) -
      toEuclidean_fromVec (W *ᵥ (R *ᵥ Ket ()))‖ ^ 2 = 2 * (1 - y) := by
  let ψ := W *ᵥ (R *ᵥ Ket ())
  let χ := L *ᵥ v
  have hψ : Normalized ψ :=
    normalized_applyGate h.unitary (normalized_rectangular_mulVec h.right_isometry (normalized_ket ()))
  have hχ : Normalized χ := normalized_rectangular_mulVec h.left_isometry hv
  have hslot : Lᴴ *ᵥ ψ = (y : ℂ) • v := by
    calc
      Lᴴ *ᵥ ψ = (compress L W R) *ᵥ Ket () := by
        simp only [ψ, Matrix.mulVec_mulVec, compress, Matrix.mul_assoc]
      _ = (y : ℂ) • v := by
        rw [h.encoded]
        funext i
        simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  have hphase : Inner χ ψ = (y : ℂ) := by
    change Inner (L *ᵥ v) ψ = _
    rw [inner_mulVec_left_rect, hslot]
    calc
      Inner v ((y : ℂ) • v) = (y : ℂ) * Inner v v := by
        rw [inner_apply, inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [(normalized_iff_inner_self _).1 hv, mul_one]
  change ‖toEuclidean_fromVec χ - toEuclidean_fromVec ψ‖ ^ 2 = _
  rw [norm_sub_sq (𝕜 := ℂ), inner_euclidean_fromVec, hphase,
    (normalized_iff_norm_toEuclidean_fromVec _).1 hχ,
    (normalized_iff_norm_toEuclidean_fromVec _).1 hψ]
  change (1 : ℝ) ^ 2 - 2 * y + 1 ^ 2 = _
  ring

/-- Choose a single counted fixed-point phase table for all one-column
success blocks and all amplitudes above the same positive threshold. -/
theorem rankOne_phaseSensitive_fixedPoint_uniform {δ ε : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ Φ : List ℝ,
      Φ.length % 2 = 1 ∧
      (Φ.length : ℝ) ≤ 12000 * (1 + (1 / δ) * Real.log (1 / ε)) + 1 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      ∀ {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        {U : Matrix H H ℂ} {L : Matrix H I ℂ} {R : Matrix H Unit ℂ}
        {A : Matrix I Unit ℂ} {r : ℝ} (v : QState I),
        Normalized v → (∀ i, A i () = (r : ℂ) * v i) →
        ProjectedUnitaryEncoding A U L R → δ ≤ r → r ≤ 1 →
        let W := sourceRealWord U (rangeProjector R) (rangeProjector L) Φ
        W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
        ‖toEuclidean_fromVec (sourceAverageClean L *ᵥ v) -
          toEuclidean_fromVec (W *ᵥ (sourceAverageClean R *ᵥ Ket ()))‖ ^ 2 ≤ 2 * ε := by
  let p := nearOptimalPolynomial δ ε
  let d := 2 * (p.natDegree / 2) + 1
  have hspec : NearOptimalSignApproximation 12000 δ ε p :=
    nearOptimalPolynomial_spec hδ hδ2 hε hεhalf
  have hbounded := hspec.2.2.2.1
  have hodd := hspec.2.2.2.2.2.1
  have hpdeg := hspec.2.2.2.2.2.2
  have pd : p.natDegree ≤ d := by dsimp [d]; omega
  have hddeg : d ≤ p.natDegree + 1 := by dsimp [d]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hdodd : d % 2 = 1 := by dsimp [d]; omega
  have hparity : HasRealParity d p := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, hodd]
    have ho : Odd d := Nat.odd_iff.mpr hdodd
    rw [ho.neg_one_pow]
    ring
  obtain ⟨Φ, hlen, hre⟩ := source_length_real_phase_existence p d hd
    (Polynomial.degree_le_of_natDegree_le pd) hparity (fun x hx =>
      hbounded x ((abs_le.mpr hx).trans (by norm_num)))
  have hdreal : (d : ℝ) ≤ (p.natDegree : ℝ) + 1 := by exact_mod_cast hddeg
  refine ⟨Φ, by rwa [hlen], by rw [hlen]; linarith, ?_, ?_⟩
  · simpa [sourceRealFamily] using
      congrArg Prod.fst (cppCompile_counts (sourceRealFamily Φ))
  intro H I _ _ _ _ U L R A r v hv hA h hδr hr1
  have hr : 0 < r := hδ.trans_le hδr
  have hpos := nearOptimalSign_pos hspec (y := r) (by rw [abs_of_pos hr]; linarith)
    (by simpa only [abs_of_pos hr] using hδr) hr
  have hword := (source_cpp_real_singular_transform_of_response H Unit I
    A U L R p Φ h hre).1 (by rwa [hlen])
  rw [rankOne_oddSingularTransform_eq A v (fun x => ((p.eval x : ℝ) : ℂ)) hA hv hr] at hword
  refine ⟨hword.unitary, ?_⟩
  rw [rankOne_compiled_euclidean_sq hv hword]
  linarith [hpos.1]

/-- A real bounded sign polynomial yields a counted fixed-point word for a
one-column success block. A lower singular-value bound is the only spectral
input. -/
theorem rankOne_phaseSensitive_fixedPoint {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {U : Matrix H H ℂ} {L : Matrix H I ℂ} {R : Matrix H Unit ℂ}
    {A : Matrix I Unit ℂ} {r δ ε : ℝ} (v : QState I)
    (hv : Normalized v) (hA : ∀ i, A i () = (r : ℂ) * v i)
    (h : ProjectedUnitaryEncoding A U L R) (hδ : 0 < δ) (hδr : δ ≤ r) (hr1 : r ≤ 1)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ Φ : List ℝ,
      Φ.length % 2 = 1 ∧
      (Φ.length : ℝ) ≤ 12000 * (1 + (1 / δ) * Real.log (1 / ε)) + 1 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      let W := sourceRealWord U (rangeProjector R) (rangeProjector L) Φ
      W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
      ‖toEuclidean_fromVec (sourceAverageClean L *ᵥ v) -
        toEuclidean_fromVec (W *ᵥ (sourceAverageClean R *ᵥ Ket ()))‖ ^ 2 ≤ 2 * ε := by
  obtain ⟨Φ, hodd, hlen, hcount, hword⟩ :=
    rankOne_phaseSensitive_fixedPoint_uniform hδ (by linarith) hε hεhalf
  exact ⟨Φ, hodd, hlen, hcount, hword v hv hA h hδr hr1⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
