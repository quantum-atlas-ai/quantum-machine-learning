module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationRandomRecord
import Mathlib.Tactic.FieldSimp

/-!

# Source parameter choices for the NOPE simulator

The choices in (471), (472), and (481) supply the density conditions,
the local comparison tolerance, and the per-query deficiency coefficient
used by the actual simulator. The parity exponent is obtained from
the encoding, and the width assumptions express the source's large-width regime.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open scoped Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b}

/-- The value of the width factor c in the source simulation. -/
def sourceSimulationScale (η : ℝ) : ℝ :=
  (865 / η ^ 2) * Real.logb 2 (865 / η ^ 2)

/-- The source choice of γ gives the local probability budget (472). -/
theorem sourceGamma_cutoff_le (η c : ℝ) (hc : 2 ≤ c)
    (hN : 2 ≤ N) (hb₀ : 0 < b)
    (hwidth : c * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : c * Real.logb 2 (b : ℝ) ≤ 2 * b) :
    (2 : ℝ) ^ (-(η / 8 + 3 * Real.logb 2 c / c + 4 / (b : ℝ)) * b) ≤
      simulationSuffixCutoff N b η := by
  let L := Real.logb 2 c
  let Ln := Real.logb 2 (N : ℝ)
  let Lb := Real.logb 2 (b : ℝ)
  have hc₀ : 0 < c := by linarith
  have hb : (0 : ℝ) < b := by exact_mod_cast hb₀
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ L := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hc
    simpa only [L, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hLn : Ln ≤ (b : ℝ) / c := (le_div_iff₀ hc₀).mpr (by simpa only [Ln, mul_comm] using hwidth)
  have hLb : Lb ≤ 2 * (b : ℝ) / c := (le_div_iff₀ hc₀).mpr (by simpa only [Lb, mul_comm] using hlogWidth)
  have hL' := mul_le_mul_of_nonneg_right hL (show 0 ≤ (b : ℝ) / c by positivity)
  have hlogs : Ln + Lb ≤ (3 * L / c) * b := by
    rw [show 3 * L / c * (b : ℝ) = 3 * (L * ((b : ℝ) / c)) by ring,
      show 2 * (b : ℝ) / c = 2 * ((b : ℝ) / c) by ring] at *
    linarith only [hLn, hLb, hL']
  calc
    _ ≤ (2 : ℝ) ^ (-η * b / 8 - 4 - Ln - Lb) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      change -(η / 8 + 3 * L / c + 4 / (b : ℝ)) * b ≤ _
      rw [neg_mul, add_mul, div_mul_cancel₀ _ hb.ne']
      linarith only [hlogs]
    _ = _ := by
      have hn : (2 : ℝ) ^ Ln = N :=
        Real.rpow_logb (by norm_num) (by norm_num) hN₀
      have hw : (2 : ℝ) ^ Lb = b :=
        Real.rpow_logb (by norm_num) (by norm_num) hb
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), hw, hn]
      norm_num [simulationSuffixCutoff]
      field_simp [hN₀.ne', hb.ne']
      all_goals ring

/-- The parameter choices of the paper yield an admissible
simulator and both numerical hypotheses of the source correctness
bound, with a parity exponent supplied by the encoding. -/
theorem exists_sourceSimulationParameters_of_parityBound (η : ℝ) (hη : 0 < η)
    (hη₂ : η ≤ 2) (hN : 2 ≤ N) {κ : ℝ} (henc : HasEncodingParityBound task.encoding κ)
    (hκ : κ ≤ 2 - η + 6 / (b : ℝ))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b) :
    ∃ params : task.FixedSimulationParameters,
      η * b / 6920 ≤ (1 - params.δ) * b - 1 ∧
      (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η := by
  let a := (865 : ℝ) / η ^ 2
  let c := sourceSimulationScale η
  let L := Real.logb 2 c
  let ε := (96 * L) / (c * η)
  let δ := 1 - η / 4 + ε / 2
  let γ := η / 8 + 3 * L / c + 4 / (b : ℝ)
  have ha : 4 ≤ a := by
    change 4 ≤ (865 : ℝ) / η ^ 2
    apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
    have hsq : η ^ 2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hη₂) (show 0 ≤ η + 2 by positivity)]
    linarith
  have ha₀ : 0 < a := by linarith
  have halog : 1 ≤ Real.logb 2 a := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hac : a ≤ c := by
    change a ≤ a * Real.logb 2 a
    simpa only [mul_one] using mul_le_mul_of_nonneg_left halog ha₀.le
  have hc : 4 ≤ c := ha.trans hac
  have hc₀ : 0 < c := by linarith
  have hL : 1 ≤ L := halog.trans (Real.logb_le_logb_of_le (by norm_num) ha₀ hac)
  have hL₀ : 0 < L := by linarith
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 1 ≤ Real.logb 2 (N : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hN'
  have hcb : c ≤ (b : ℝ) := by
    apply le_trans _ hwidth
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogN hc₀.le
  have hb₀ : (0 : ℝ) < b := hc₀.trans_le hcb
  have hε₀ : 0 < ε := by dsimp only [ε]; positivity
  have hcoeff : η / 6920 ≤ 1 - δ - 1 / (b : ℝ) :=
    source_deficiency_query_coefficient η hη (by linarith) b hcb
  have hδ : δ ≤ 1 := by linarith [show 0 ≤ (1 : ℝ) / b by positivity]
  have hε : ε ≤ 1 := by dsimp only [δ] at hδ; linarith
  have hεb : 4 < ε * b := by
    have he : ε * c = 96 * L / η := by dsimp only [ε]; field_simp [hc₀.ne', hη.ne']
    have hh : 4 < 96 * L / η := (lt_div_iff₀ hη).mpr (by linarith [hL, hη₂])
    exact (hh.trans_eq he.symm).trans_le (mul_le_mul_of_nonneg_left hcb hε₀.le)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hγb : 1 ≤ γ * b := by
    change 1 ≤ (η / 8 + 3 * L / c + 4 / (b : ℝ)) * b
    rw [add_mul, div_mul_cancel₀ _ hb₀.ne']
    have hn : 0 ≤ (η / 8 + 3 * L / c) * b := by positivity
    linarith
  have hce : 0 < c * ε := mul_pos hc₀ hε₀
  have hce_le : c * ε ≤ c := mul_le_of_le_one_right hc₀.le hε
  have hsum : 17 / (c * ε) + 3 * L / c + 4 / (b : ℝ) ≤ η / 4 := by
    have h17 : 17 / (c * ε) ≤ 17 * L / (c * ε) :=
      div_le_div_of_nonneg_right (by linarith) hce.le
    have h3 : 3 * L / c ≤ 3 * L / (c * ε) :=
      div_le_div_of_nonneg_left (by positivity) hce hce_le
    have h4 : 4 / (b : ℝ) ≤ 4 * L / (c * ε) :=
      (div_le_div_of_nonneg_left (by norm_num) hce (hce_le.trans hcb)).trans
        (div_le_div_of_nonneg_right (by linarith) hce.le)
    have hr : (17 * L + 3 * L + 4 * L) / (c * ε) = η / 4 := by
      dsimp only [ε]
      field_simp [hc₀.ne', hη.ne', hL₀.ne']
      ring
    rw [add_div, add_div] at hr
    linarith only [h17, h3, h4, hr]
  have hηa : 48 ≤ η * a := by
    rw [show η * a = 865 / η by dsimp only [a]; field_simp [hη.ne']]
    exact (le_div_iff₀ hη).mpr (by linarith only [hη₂])
  have hηb : 48 ≤ η * (b : ℝ) :=
    hηa.trans (mul_le_mul_of_nonneg_left (hac.trans hcb) hη.le)
  have h6 : 6 / (b : ℝ) ≤ η / 8 := by
    apply (div_le_iff₀ hb₀).mpr
    linarith only [hηb]
  have hτ : κ + 17 / (c * ε) + γ ≤ (δ - ε) + δ := by
    dsimp only [γ, δ]
    linarith only [hsum, hκ, h6]
  let params : task.FixedSimulationParameters :=
    ⟨c, ε, δ, γ, κ, henc, hN, hc, hε₀, hε, hγ, hγb, hεb, hwidth, hδ, hτ⟩
  refine ⟨params, ?_, sourceGamma_cutoff_le η c (by linarith) hN (by exact_mod_cast hb₀) hwidth hlogWidth⟩
  calc
    η * b / 6920 = (η / 6920) * b := by ring
    _ ≤ (1 - δ - 1 / (b : ℝ)) * b := mul_le_mul_of_nonneg_right hcoeff hb₀.le
    _ = (1 - params.δ) * b - 1 := by rw [sub_mul, div_mul_cancel₀ _ hb₀.ne']

/-- Source parameter choices for the inner-product encoding. -/
theorem exists_sourceInnerProductSimulationParameters (η : ℝ) (hη : 0 < η)
    (hη₁ : η ≤ 1 / 2) (hN : 2 ≤ N) (henc : task.encoding = innerProductNoise)
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b) :
    ∃ params : task.FixedSimulationParameters,
      η * b / 6920 ≤ (1 - params.δ) * b - 1 ∧
      (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η :=
  exists_sourceSimulationParameters_of_parityBound η hη (by linarith) hN
    (henc.symm ▸ innerProduct_encodingParityBound b)
    (by linarith only [hη₁, show 0 ≤ 6 / (b : ℝ) by positivity]) hwidth hlogWidth

/-- Source parameter choices for any encoding of discrepancy at most
`2 ^ (-η * b)`. -/
theorem exists_sourceLowDiscrepancySimulationParameters (η : ℝ) (hη : 0 < η)
    (hη₂ : η ≤ 2) (hN : 2 ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b) :
    ∃ params : task.FixedSimulationParameters,
      η * b / 6920 ≤ (1 - params.δ) * b - 1 ∧
      (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η :=
  exists_sourceSimulationParameters_of_parityBound η hη hη₂ hN
    (RectangleDiscrepancyAtMost.encodingParityBound task.bpos hg) le_rfl hwidth hlogWidth

/-- The averaged Algorithm 3 comparison for the source inner-product
parameters and the original data law. -/
theorem sourceCappedOutputLaw_average_tv_le (machine : task.Machine M S) (o : task.Oracle)
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hN : 2 ≤ N)
    (henc : task.encoding = innerProductNoise) (hM : M ≤ (2 * N * b) * T)
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b) :
    ∃ params : task.FixedSimulationParameters,
      tvDist (finiteMixtureLaw (uniformLaw (task.SimulationRecord M))
        (recordCappedOutputLaw params machine o.val η))
        (observe (task.dataLaw o M) (fun draw =>
          some (Machine.predict task machine (task.transcript draw)))) ≤ (2 : ℝ) ^ (-η * b / 8) := by
  obtain ⟨params, hκ, hlocal⟩ := exists_sourceInnerProductSimulationParameters
    η hη hη₁ hN henc hwidth hlogWidth
  exact ⟨params, cappedOutputLaw_average_tv_le machine o η hη (by linarith) hκ hM hlocal⟩

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
