module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.GlobalCritical
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.GlobalAccess

/-!
# The critical shot order at every sufficiently small precision

The address count is chosen from the requested precision before specifying the
audit. A quantitative inequality gives the critical epsilon inverse, log and
iterated log. The cutoff is deliberately conservative. All constants are fixed
as epsilon decreases.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

@[expose] public noncomputable def hiddenDepth (ε : ℝ) : ℕ := Nat.log 4 ⌊1/(131072*ε)⌋₊
@[expose] public def addressCount (d : ℕ) : ℕ := 1024*4^d

private theorem hidden_depth_bounds (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/131072) :
    (4:ℝ)^hiddenDepth ε ≤ 1/(131072*ε) ∧ 1/(131072*ε) < 4*(4:ℝ)^hiddenDepth ε := by
  let x := 1/(131072*ε)
  have hx : 1 ≤ x := (one_le_div (by positivity)).mpr (by linarith)
  have hn : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have lo := Nat.pow_log_le_self 4 hn.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<4) ⌊x⌋₊
  constructor
  · exact (by exact_mod_cast lo : (4:ℝ)^hiddenDepth ε ≤ (⌊x⌋₊:ℝ)).trans (Nat.floor_le (by linarith))
  · have hm : (⌊x⌋₊:ℝ)+1 ≤ (4:ℝ)^(hiddenDepth ε+1) := by exact_mod_cast hi
    rw [pow_succ] at hm
    exact (Nat.lt_floor_add_one x).trans_le (by linarith)

private theorem deep_mass (d : ℕ) : (addressCount d:ℝ)*marginThreshold d^2 = 64 := by
  have h : (4:ℝ)^d=(2^d:ℝ)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp only [addressCount,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,marginThreshold,pow_add,h]
  field_simp
  ring

/-- Every positive precision below a fixed cutoff has a public-address family on which an
arbitrary bounded auditor's hard horizon is Ω(ε⁻¹ log(1/ε) log log(1/ε)). -/
public theorem critical_budget_order (ε δ : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/131072)
    (hasym : 320 ≤ Real.log (Real.log (1/ε))) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/16) (Q : ℕ)
    (π : FinDist (QueryPlan (Fin (addressCount (hiddenDepth ε))) Q)) (hacc : CriticalAccurate π ε δ) :
    (1/ε)*Real.log (1/ε)*Real.log (Real.log (1/ε)) ≤ 4325376*(Q:ℝ) := by
  let d := hiddenDepth ε
  let L := addressCount d
  let J : ℝ := d+1
  let t := Real.log (1/ε)
  have hL : 0 < (L:ℝ) := by dsimp [L,addressCount]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have ht : 0 < t := Real.log_pos ((one_lt_div hε).mpr (by linarith))
  have hlog : 320 ≤ Real.log t := hasym
  have hvals := hidden_depth_bounds ε hε hsmall
  have heL : (L:ℝ)=1024*(4:ℝ)^d := by simp [L,addressCount]
  have hlo : 1/ε < 512*(L:ℝ) := by
    have h := (div_lt_iff₀ (by positivity : 0 < 131072*ε)).mp hvals.2
    apply (div_lt_iff₀ hε).mpr
    rw [heL]; dsimp only [d]; linarith
  have hsep : 32*ε < 1/(2*(L:ℝ)) := by
    have h := (le_div_iff₀ (by positivity : 0 < 131072*ε)).mp hvals.1
    apply (lt_div_iff₀ (by positivity)).mpr
    rw [heL]; dsimp only [d]; nlinarith
  have had := global_critical_lower d L Q π ε δ hδ hδmax hsep (deep_mass d).ge hacc
  have hjt : t ≤ 32*J := by
    have he : 1/ε ≤ (2:ℝ)^19*4^d := by
      calc
        _ ≤ 512*(L:ℝ) := hlo.le
        _ = _ := by rw [heL]; norm_num; ring
    have h := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
    dsimp [t,J]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg d)]
  have htl := Real.log_le_log ht hjt
  rw [Real.log_mul (by norm_num) hJ.ne'] at htl
  have h32 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (32:ℝ))
  have hhalf : Real.log t ≤ 2*(Real.log J-128) := by linarith
  have hn : 0 ≤ Real.log t := by linarith
  have hB : 0 ≤ Real.log J-128 := by linarith
  have had' : (L:ℝ)*J*(Real.log J-128) ≤ 132*(Q:ℝ) := by simpa [J] using had
  change (1/ε)*t*Real.log t ≤ _
  calc
    _ ≤ (512*(L:ℝ))*(32*J)*(2*(Real.log J-128)) :=
      mul_le_mul (mul_le_mul hlo.le hjt ht.le (by positivity)) hhalf hn (by positivity)
    _ ≤ _ := by nlinarith

/-- A guarantee stated directly for a globally randomized history-dependent source program.
The source may also query the public anchor, and its terminal small-report condition
may depend on all earlier addresses and bits. Its accuracy premises are integrals over
its original arbitrary seed law. -/
public theorem critical_history_lower {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε δ : ℝ)
    (hε : 0 < ε) (hsmall : ε ≤ 1/131072) (hasym : 320 ≤ Real.log (Real.log (1/ε)))
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/16) (Q : ℕ) :
    let I := Fin (addressCount (hiddenDepth ε))
    ∀ (next : Ω → List (Option I × Bool) → Bool ⊕ Option I)
      (last : Ω → List (Option I × Bool) → Bool),
    let orig := fun ω => QueryPlan.ofHistory next last ω Q []
    let make := fun ω => QueryPlan.stripAnchor Q (orig ω)
    (∀ z, MeasurableSet (make ⁻¹' {z})) →
    let accept := fun p : I → ℝ => ∫ ω, AuditTree.value (fun j : Option I => j.elim 0 p) (fun _ => 0)
      (fun b => if b then 1 else 0) (QueryPlan.tree Q (orig ω)) ∂μ
    (∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) → CriticalClass p →
      (negativeRisk p=0 → 1-δ ≤ accept p) ∧ (32*ε < negativeRisk p → accept p ≤ δ)) →
    (1/ε)*Real.log (1/ε)*Real.log (Real.log (1/ε)) ≤ 4325376*(Q:ℝ) := by
  intro I next last orig make hm accept hacc
  let π := planLaw μ Q make hm
  have hactual (p : I → ℝ) : auditSmall π p = accept p := by
    rw [auditSmall,plan_expect_integral]
    apply integral_congr_ae
    filter_upwards with ω
    have h := QueryPlan.anchor_replay p (fun _ => 0) (fun b => if b then 1 else 0) Q (orig ω)
    have h0 : (fun j : Option I => j.elim (0:ℝ) (fun _ => 0)) = (fun _ => 0) := by funext j; cases j <;> rfl
    simpa only [h0] using h
  apply critical_budget_order ε δ hε hsmall hasym hδ hδmax Q π
  intro p hp hclass
  simpa only [hactual p] using hacc p hp hclass

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
