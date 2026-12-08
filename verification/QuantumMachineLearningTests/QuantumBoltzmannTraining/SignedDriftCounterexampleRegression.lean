import QuantumMachineLearning.QuantumBoltzmannTraining.SignedDriftCounterexample

/-! Strict consumer for the round-109 module `SignedDriftCounterexample`
(the research draft): Theorem 104.1, the `2 x 2` signed-drift counterexample.

It restates, literally and independently of the source:

* the round-88 constants `sdEps`, `sdBand`, `sdBeta`, `sdTau`, `sdBg` by their defining equations and
  their arithmetic (`sdEps_pos`, `sdBand_eq`, `sdBeta_eq`, `sdTau_eq`, `sdBg_eq`, `sdBand_pos`,
  `sdBeta_pos`, `sdTau_pos`, `sdBg_pos`, `sdBg_lt_sdEps`, `sdEps_eq_sixteen_bg_div_eleven`,
  `sdBg_eq_eleven_tau_div_eight`);
* the family `A_c(2,kappa)`: `sdGamma`, `sdRate`, `sdC`, `sdF0` by their defining equations, the
  potential identity `sdC_sq`, and `sdGamma_pos`, `sdGamma_lt_one`, `sdRate_eq`, `sdRate_pos`,
  `sdRate_lt_one`, `sdC_pos`, `sdC_gt_sdBg`, `sdC_sub_sdBg_pos`, `sdEntry_bad`;
* the learner rule `sdXi` and the two permutation maps `sdUpdate12`, `sdUpdate21`, `sdStep12`,
  `sdStep21`, their realized step vectors `sdSteps12`, `sdSteps21`, the mid-sweep identity
  `sd_head_g2`, the two step vectors at the entry (`sdSteps12_head`, `sdSteps21_head`) and the two
  heads after one sweep (`sdStep12_head`, `sdStep21_head`);
* the one-sweep hit `sdShape`, `sdShape_lt`, `sdDeltaMax_div_kappa_eq`, `sdDeltaMax_div_kappa_lt`,
  `sdStep12_hit`, `sdStep21_hit` and `sd_hits_in_one_sweep`;
* the signed drift: `sdDeltaMax`, `sdDelta12`, `sdDelta21` by their defining equations,
  `sdDelta12_eq`, `sdDelta21_eq`, `sdDelta12_max`, `sdDelta21_max`, the ratio (4.1)
  `sdDeltaMax_ratio` and its lower bound `sdDeltaMax_ratio_lower`;
* the consequence `sd_no_absolute_horizon_constant`.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.SignedDriftCounterexampleRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

/-! ### The round-88 constants, by their defining equations -/

example : sdEps = 1 / 10 := rfl

example : sdBand = sdEps / 2 := rfl

example : sdBeta = 3 * sdEps / 16 := rfl

example : sdTau = max (2 * sdBeta) sdBand := rfl

example : sdBg = sdBand + sdBeta := rfl

example : 0 < sdEps := sdEps_pos

example : sdBand = 1 / 20 := sdBand_eq

example : sdBeta = 3 / 160 := sdBeta_eq

example : sdTau = 1 / 20 := sdTau_eq

example : sdBg = 11 / 160 := sdBg_eq

example : 0 < sdBand := sdBand_pos

example : 0 < sdBeta := sdBeta_pos

example : 0 < sdTau := sdTau_pos

example : 0 < sdBg := sdBg_pos

example : sdBg < sdEps := sdBg_lt_sdEps

example : sdEps = 16 * sdBg / 11 := sdEps_eq_sixteen_bg_div_eleven

example : sdBg = 11 * sdTau / 8 := sdBg_eq_eleven_tau_div_eight

/-! ### The `2 x 2` family `A_c(2, kappa)` and the entry -/

example (κ : ℝ) : sdGamma κ = (κ - 1) / κ := rfl

example (κ : ℝ) : sdRate κ = 1 - 1 / κ := rfl

example (κ : ℝ) : sdC κ = sdBg * Real.sqrt (8 * (2 * κ - 1)) := rfl

example (κ : ℝ) : sdF0 κ = (sdC κ, sdC κ) := rfl

example {κ : ℝ} (hκ : 1 < κ) : sdC κ ^ 2 / (2 * κ - 1) = 8 * sdBg ^ 2 := sdC_sq hκ

example {κ : ℝ} (hκ : 1 < κ) : 0 < sdGamma κ := sdGamma_pos hκ

example {κ : ℝ} (hκ : 1 < κ) : sdGamma κ < 1 := sdGamma_lt_one hκ

example {κ : ℝ} (hκ : 1 < κ) : sdRate κ = (κ - 1) / κ := sdRate_eq hκ

example {κ : ℝ} (hκ : 1 < κ) : 0 < sdRate κ := sdRate_pos hκ

example {κ : ℝ} (hκ : 1 < κ) : sdRate κ < 1 := sdRate_lt_one hκ

example {κ : ℝ} (hκ : 1 < κ) : 0 < sdC κ := sdC_pos hκ

example {κ : ℝ} (hκ : 1 < κ) : sdBg < sdC κ := sdC_gt_sdBg hκ

example {κ : ℝ} (hκ : 1 < κ) : 0 < sdC κ - sdBg := sdC_sub_sdBg_pos hκ

example {κ : ℝ} (hκ : 1 < κ) : sdEps < sdC κ := sdEntry_bad hκ

/-! ### The learner rule and the two permutation maps -/

example (f : ℝ) : sdXi f = max (f - sdBeta - sdBand) 0 - max (-f - sdBeta - sdBand) 0 := rfl

example {f : ℝ} (h : sdBg < f) : sdXi f = f - sdBg := sdXi_eq_of_bg_lt h

example (κ ξ1 ξ2 f1 f2 : ℝ) :
    sdUpdate12 κ ξ1 ξ2 f1 f2 = (f1 - ξ1 - sdGamma κ * ξ2, f2 - sdGamma κ * ξ1 - ξ2) := rfl

example (κ ξ1 ξ2 f1 f2 : ℝ) :
    sdUpdate21 κ ξ1 ξ2 f1 f2 = (f1 - sdGamma κ * ξ2 - ξ1, f2 - ξ2 - sdGamma κ * ξ1) := rfl

example (κ f1 f2 : ℝ) :
    sdStep12 κ f1 f2 = sdUpdate12 κ (sdXi f1) (sdXi (f2 - sdGamma κ * sdXi f1)) f1 f2 := rfl

example (κ f1 f2 : ℝ) :
    sdStep21 κ f1 f2 = sdUpdate21 κ (sdXi (f1 - sdGamma κ * sdXi f2)) (sdXi f2) f1 f2 := rfl

example (κ f1 f2 : ℝ) :
    sdSteps12 κ f1 f2 = (sdXi f1, sdXi (f2 - sdGamma κ * sdXi f1)) := rfl

example (κ f1 f2 : ℝ) :
    sdSteps21 κ f1 f2 = (sdXi (f1 - sdGamma κ * sdXi f2), sdXi f2) := rfl

example {κ : ℝ} (hκ : 1 < κ) :
    sdC κ - sdGamma κ * (sdC κ - sdBg) = sdBg + (sdC κ - sdBg) / κ := sd_head_g2 hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdSteps12 κ (sdC κ) (sdC κ) = (sdC κ - sdBg, (sdC κ - sdBg) / κ) := sdSteps12_head hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdSteps21 κ (sdC κ) (sdC κ) = ((sdC κ - sdBg) / κ, sdC κ - sdBg) := sdSteps21_head hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdStep12 κ (sdC κ) (sdC κ) = (sdBg - sdGamma κ * ((sdC κ - sdBg) / κ), sdBg) :=
  sdStep12_head hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdStep21 κ (sdC κ) (sdC κ) = (sdBg, sdBg - sdGamma κ * ((sdC κ - sdBg) / κ)) :=
  sdStep21_head hκ

/-! ### The one-sweep hit -/

example (κ : ℝ) : sdShape κ = (κ - 1) / κ ^ 2 * (Real.sqrt (8 * (2 * κ - 1)) - 1) := rfl

example {κ : ℝ} (hκ : 1 < κ) : sdShape κ < 27 / 11 := sdShape_lt hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdGamma κ * ((sdC κ - sdBg) / κ) = sdBg * sdShape κ := sdDeltaMax_div_kappa_eq hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdGamma κ * ((sdC κ - sdBg) / κ) < 27 * sdBg / 11 := sdDeltaMax_div_kappa_lt hκ

example {κ : ℝ} (hκ : 1 < κ) :
    max |(sdStep12 κ (sdC κ) (sdC κ)).1| |(sdStep12 κ (sdC κ) (sdC κ)).2| ≤ sdEps :=
  sdStep12_hit hκ

example {κ : ℝ} (hκ : 1 < κ) :
    max |(sdStep21 κ (sdC κ) (sdC κ)).1| |(sdStep21 κ (sdC κ) (sdC κ)).2| ≤ sdEps :=
  sdStep21_hit hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdEps < sdC κ ∧
      max |(sdStep12 κ (sdC κ) (sdC κ)).1| |(sdStep12 κ (sdC κ) (sdC κ)).2| ≤ sdEps ∧
      max |(sdStep21 κ (sdC κ) (sdC κ)).1| |(sdStep21 κ (sdC κ) (sdC κ)).2| ≤ sdEps :=
  sd_hits_in_one_sweep hκ

/-! ### The signed drift of the sweep and the identity (4.1) -/

example (κ : ℝ) : sdDeltaMax κ = sdGamma κ * (sdC κ - sdBg) := rfl

example (κ : ℝ) :
    sdDelta12 κ =
      (sdGamma κ * (sdSteps12 κ (sdC κ) (sdC κ)).2,
        sdGamma κ * (sdSteps12 κ (sdC κ) (sdC κ)).1) := rfl

example (κ : ℝ) :
    sdDelta21 κ =
      (sdGamma κ * (sdSteps21 κ (sdC κ) (sdC κ)).2,
        sdGamma κ * (sdSteps21 κ (sdC κ) (sdC κ)).1) := rfl

example {κ : ℝ} (hκ : 1 < κ) :
    sdDelta12 κ = (sdGamma κ * ((sdC κ - sdBg) / κ), sdDeltaMax κ) := sdDelta12_eq hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdDelta21 κ = (sdDeltaMax κ, sdGamma κ * ((sdC κ - sdBg) / κ)) := sdDelta21_eq hκ

example {κ : ℝ} (hκ : 1 < κ) :
    max |(sdDelta12 κ).1| |(sdDelta12 κ).2| = sdDeltaMax κ := sdDelta12_max hκ

example {κ : ℝ} (hκ : 1 < κ) :
    max |(sdDelta21 κ).1| |(sdDelta21 κ).2| = sdDeltaMax κ := sdDelta21_max hκ

example {κ : ℝ} (hκ : 1 < κ) :
    sdDeltaMax κ / (sdTau / 4) =
      (11 / 2) * ((κ - 1) / κ) * (Real.sqrt (8 * (2 * κ - 1)) - 1) := sdDeltaMax_ratio hκ

example {κ : ℝ} (hκ : 2 ≤ κ) :
    (11 / 4) * Real.sqrt (2 * κ) ≤ sdDeltaMax κ / (sdTau / 4) := sdDeltaMax_ratio_lower hκ

/-! ### The consequence: no absolute horizon constant -/

example (C : ℝ) (hC : 0 < C) :
    ∃ κ : ℝ, 1 < κ ∧
      sdTau / 4 <
        sdRate κ ^ (Nat.ceil (C * κ * Real.log (2 * sdBg / sdTau)) - 1) * sdDeltaMax κ :=
  sd_no_absolute_horizon_constant C hC

end QuantumMachineLearningTests.QuantumBoltzmannTraining.SignedDriftCounterexampleRegression
