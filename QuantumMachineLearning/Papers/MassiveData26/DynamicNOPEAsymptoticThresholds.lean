module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEOneBlockLower
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Field

/-!

# Eventual numerical thresholds for dynamic NOPE

The original little-o space condition with the logarithmic-square copy count
implies the explicit E.28 product inequality eventually. A growing query
lower bound and encoding width also eventually meet the fixed thresholds.
The discrepancy and query-hardness assumptions remain hypotheses of the
finite statements.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Filter
open scoped Asymptotics Topology

noncomputable section
@[expose] public section

/-- A width of at least (24/\eta) makes the E.24 simulation error small
enough for the single-block learning XOR reduction. -/
theorem sourceSimulationError_le_one_sixth {η b : ℝ} (h : 24 ≤ η * b) :
    (2 : ℝ) ^ (-η * b / 8) ≤ 1 / 6 := by
  have hexp : -η * b / 8 ≤ -3 := by linarith only [h]
  calc
    _ ≤ (2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 1 / 8 := by
      have hpow : (2 : ℝ) ^ (3 : ℝ) = 8 :=
        (Real.rpow_natCast 2 3).trans (by norm_num)
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), hpow]
      norm_num
    _ ≤ _ := by norm_num

/-- With the source copy count (L=\lceil(\log_2 N)^2\rceil), the little-o
space bound eventually implies the finite numerical gates for E.26 and E.27.
The query budget and width only have to tend to infinity for these gates. -/
theorem eventually_sourceDynamicNOPE_thresholds
    {A Q b S : ℕ → ℕ} {η : ℝ} (hη : 0 < η)
    (hA : ∀ᶠ N in atTop, 0 < A N)
    (hQ : Tendsto Q atTop atTop) (hb : Tendsto b atTop atTop)
    (hspace : (fun N => (S N : ℝ)) =o[atTop]
      (fun N => (Q N : ℝ) / ((A N : ℝ) ^ 2 * Real.logb 2 (N : ℝ) ^ 2))) :
    ∀ᶠ N in atTop,
      2 ^ (⌈4 * NOPE.sourceSimulationScale η⌉₊ + 1) ≤ N ∧
      2 * (34600 / η + 1) ≤ (Q N : ℝ) ∧
      (2 : ℝ) ^ (-η * b N / 8) ≤ 1 / 6 ∧
      (↑(A N * N) : ℝ) * ((A N * ⌈Real.logb 2 (N : ℝ) ^ 2⌉₊) * S N : ℕ) <
        min 2 (1 / (2 * (34600 / η + 1))) * Q N * N * b N := by
  let c : ℝ := min 2 (1 / (2 * (34600 / η + 1)))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hNbig := eventually_ge_atTop (2 ^ (⌈4 * NOPE.sourceSimulationScale η⌉₊ + 1) : ℕ)
  have hNtwo := eventually_ge_atTop (2 : ℕ)
  have hQgate := (tendsto_atTop.1 hQ) (⌈2 * (34600 / η + 1)⌉₊ : ℕ)
  have hQpos := (tendsto_atTop.1 hQ) (1 : ℕ)
  have hbgate := (tendsto_atTop.1 hb) (⌈24 / η⌉₊ : ℕ)
  have hbpos := (tendsto_atTop.1 hb) (1 : ℕ)
  filter_upwards [hNbig, hNtwo, hA, hQgate, hQpos, hbgate, hbpos, hspace.def (by positivity : 0 < c / 4)]
    with N hNbig hNtwo hAp hQg hQp hbg hbp hS
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hNtwo
  have hAr : 0 < (A N : ℝ) := by exact_mod_cast hAp
  have hQr : 0 < (Q N : ℝ) := by exact_mod_cast (show 0 < Q N by omega)
  have hbr : 1 ≤ (b N : ℝ) := by exact_mod_cast hbp
  have hwidth : 24 / η ≤ (b N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbg)
  have hηb : 24 ≤ η * (b N : ℝ) := by
    have := (div_le_iff₀ hη).mp hwidth
    rwa [mul_comm] at this
  have hqg : 2 * (34600 / η + 1) ≤ (Q N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hQg)
  refine ⟨hNbig, hqg, sourceSimulationError_le_one_sixth hηb, ?_⟩
  let logN : ℝ := Real.logb 2 (N : ℝ)
  have hlog : 1 ≤ logN := by
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hNr
  have hlogsq : 1 ≤ logN ^ 2 := by nlinarith only [hlog, sq_nonneg (logN - 1)]
  have hL : (↑⌈logN ^ 2⌉₊ : ℝ) ≤ 2 * logN ^ 2 := by
    have hh := Nat.ceil_lt_add_one_of_gt_neg_one (show -1 < logN ^ 2 by linarith only [hlogsq])
    linarith only [hh, hlogsq]
  let den : ℝ := (A N : ℝ) ^ 2 * logN ^ 2
  have hden : 0 < den := mul_pos (by positivity) (by linarith only [hlogsq])
  change ‖(S N : ℝ)‖ ≤ (c / 4) * ‖(Q N : ℝ) / den‖ at hS
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S N : ℝ)),
    Real.norm_of_nonneg (div_nonneg hQr.le hden.le), ← mul_div_assoc] at hS
  have hscaled := (le_div_iff₀ hden).mp hS
  have hcount : (↑⌈logN ^ 2⌉₊ : ℝ) * (A N : ℝ) ^ 2 * S N ≤ 2 * (c / 4 * Q N) := by
    calc
      _ ≤ (2 * logN ^ 2) * (A N : ℝ) ^ 2 * S N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (sq_nonneg _)) (by positivity)
      _ = 2 * ((S N : ℝ) * den) := by unfold den; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by norm_num)
  have hstrict : 2 * (c / 4 * Q N) < c * Q N := by
    nlinarith only [mul_pos hc hQr]
  have htotal : (↑⌈logN ^ 2⌉₊ : ℝ) * (A N : ℝ) ^ 2 * S N < c * Q N * b N :=
    (hcount.trans_lt hstrict).trans_le (le_mul_of_one_le_right (by positivity) hbr)
  have hNpos : 0 < (N : ℝ) := by linarith only [hNr]
  calc
    _ = ((↑⌈logN ^ 2⌉₊ : ℝ) * (A N : ℝ) ^ 2 * S N) * N := by
      push_cast
      ring
    _ < (c * Q N * b N) * N := mul_lt_mul_of_pos_right htotal hNpos
    _ = _ := by unfold c; ring

private theorem log2_nat_tendsto : Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

/-- The source width `ceil(c log₂ N)` tends to infinity for positive `c`. -/
theorem sourceNOPE_width_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => ⌈c * Real.logb 2 (N : ℝ)⌉₊) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [(log2_nat_tendsto.const_mul_atTop hc).eventually_ge_atTop (B : ℝ)] with N hN
  exact_mod_cast hN.trans (Nat.le_ceil _)

/-- The source's lower growth premise on the query budget implies that the
budget tends to infinity, with no extra assumption on the growth of time scales. -/
theorem sourceNOPE_query_tendsto {A Q : ℕ → ℕ} (hA : ∀ᶠ N in atTop, 0 < A N)
    (c : ℝ) (hc : 0 < c)
    (hQ : ∀ᶠ N in atTop, c * (A N : ℝ) ^ 2 * (↑⌈Real.logb 2 (N : ℝ) ^ 2⌉₊ : ℝ) *
      Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ Q N) :
    Tendsto Q atTop atTop := by
  have hloglog : Tendsto (fun N : ℕ => Real.logb 2 (Real.logb 2 (N : ℝ))) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp log2_nat_tendsto
  apply tendsto_atTop.2
  intro B
  filter_upwards [hA, hQ, log2_nat_tendsto.eventually_ge_atTop 1, hloglog.eventually_ge_atTop 0,
    (hloglog.const_mul_atTop hc).eventually_ge_atTop (B : ℝ)] with N hA hQN hlog hloglog hB
  let logN := Real.logb 2 (N : ℝ)
  have hA' : 1 ≤ (A N : ℝ) := by exact_mod_cast (show 1 ≤ A N by omega)
  have hA2 : 1 ≤ (A N : ℝ) ^ 2 := by nlinarith only [hA', sq_nonneg ((A N : ℝ) - 1)]
  have hL : 1 ≤ (↑⌈logN ^ 2⌉₊ : ℝ) :=
    (show (1 : ℝ) ≤ logN ^ 2 by nlinarith only [hlog, sq_nonneg (logN - 1)]).trans (Nat.le_ceil _)
  have hdom : c * Real.logb 2 logN ≤
      c * (A N : ℝ) ^ 2 * (↑⌈logN ^ 2⌉₊ : ℝ) * Real.logb 2 logN := by
    have hAl : 1 ≤ (A N : ℝ) ^ 2 * (↑⌈logN ^ 2⌉₊ : ℝ) := by
      simpa only [one_mul] using mul_le_mul hA2 hL (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg _)
    calc
      _ = c * 1 * Real.logb 2 logN := by rw [mul_one]
      _ ≤ (c * ((A N : ℝ) ^ 2 * (↑⌈logN ^ 2⌉₊ : ℝ))) * Real.logb 2 logN :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAl hc.le) hloglog
      _ = _ := by ring
  exact_mod_cast hB.trans (hdom.trans hQN)

/-- The asymptotic numerical assumptions of E.26 and E.27 imply all their
finite size, query, error, width and product thresholds for the source
choices of `L` and `b`. -/
theorem eventually_sourceDynamicNOPE_thresholds_from_growth
    {A Q S : ℕ → ℕ} {η : ℝ} (hη : 0 < η) (hη₂ : η ≤ 2)
    (hA : ∀ᶠ N in atTop, 0 < A N) (cQ : ℝ) (hcQ : 0 < cQ)
    (hQ : ∀ᶠ N in atTop, cQ * (A N : ℝ) ^ 2 * (↑⌈Real.logb 2 (N : ℝ) ^ 2⌉₊ : ℝ) *
      Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ Q N)
    (hspace : (fun N => (S N : ℝ)) =o[atTop]
      (fun N => (Q N : ℝ) / ((A N : ℝ) ^ 2 * Real.logb 2 (N : ℝ) ^ 2))) :
    let b (N : ℕ) : ℕ := ⌈NOPE.sourceSimulationScale η * Real.logb 2 (N : ℝ)⌉₊
    ∀ᶠ N in atTop,
      2 ^ (⌈4 * NOPE.sourceSimulationScale η⌉₊ + 1) ≤ N ∧
      2 * (34600 / η + 1) ≤ (Q N : ℝ) ∧
      (2 : ℝ) ^ (-η * b N / 8) ≤ 1 / 6 ∧
      (↑(A N * N) : ℝ) * ((A N * ⌈Real.logb 2 (N : ℝ) ^ 2⌉₊) * S N : ℕ) <
        min 2 (1 / (2 * (34600 / η + 1))) * Q N * N * b N ∧
      NOPE.sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b N := by
  have hfinite := eventually_sourceDynamicNOPE_thresholds hη hA (sourceNOPE_query_tendsto hA cQ hcQ hQ)
    (sourceNOPE_width_tendsto _ (NOPE.sourceSimulationScale_pos η hη hη₂)) hspace
  exact hfinite.mono (fun N hN => ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2,
    Nat.le_ceil _⟩)

end
end
end QuantumMachineLearning.Papers.MassiveData26
