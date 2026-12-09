module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationQueriedAgreement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Uniform output and posterior marginals under a parity rectangle bound

Dense uniform table supports give near-uniform free outputs in E.19
by the block-parity estimate
and Fourier inversion. The same estimate after restricting one side
is scaled by the reciprocal probability of the restriction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_expect observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b : ℕ} {task : NOPE N T b}

/-- The output word on the selected coordinates of independent full-table draws. -/
def independentQueryLaw (task : NOPE N T b) (situation : Bool) (I : Finset (Fin N))
    (p q : FinDist task.SideTable) : FinDist (BitString I.card) :=
  observe (conditionalPairLaw p (fun _ => q)) (fun z => task.queryRecord situation I z.1 z.2)

/-- Equation (429) from a parity rectangle bound, allowing an explicit
loss factor for conditioning the active side. -/
theorem independentQueryLaw_mask_bias_le_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ)
    (situation : Bool) (I : Finset (Fin N)) {A U B : Finset task.SideTable}
    (hA : A.Nonempty) (hU : U.Nonempty) (hB : B.Nonempty) (hsub : U ⊆ A)
    {c δ₀ δ₁ γ : ℝ} (hc : 0 < c) (hb : c * Real.logb 2 N ≤ b) (hγ : 0 ≤ γ)
    (hdA : denseOnTables δ₀ I A) (hdB : denseOnTables δ₁ I B)
    (hτ : κ + γ + 1 / c + 4 / (b : ℝ) ≤ δ₀ + δ₁)
    (mask : BitString I.card) (hmask : mask ≠ fun _ => false) :
    bitBias (task.independentQueryLaw situation I (uniformOnSupport U hU) (uniformOnSupport B hB))
      (fun out => innerProductNoise out mask) ≤
      (((A.card : ℝ) / U.card) * ((2 : ℝ) ^ (-γ * b) / 8)) *
        (((2 : ℝ) * I.card)⁻¹ ^ paritySupportSize mask) := by
  let J := queryMaskSupport I mask
  let s := J.card
  let L := Real.logb 2 (N : ℝ)
  let scale := (A.card : ℝ) / U.card
  let p := tableBlocksLaw J U hU
  let q := tableBlocksLaw J B hB
  let P := (2 : ℝ) ^ (-δ₀ * b * s)
  let Q := (2 : ℝ) ^ (-δ₁ * b * s)
  have hJ : J ⊆ I := queryMaskSupport_subset I mask
  have hs : 0 < s := (queryMaskSupport_nonempty I mask hmask).card_pos
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0 : ℝ) ≤ s := by positivity
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast task.bpos
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast task.Npos
  have hscale₀ : 0 ≤ scale := by dsimp [scale]; positivity
  have hp (u : BlockBits J.card b) : p.prob u ≤ scale * P :=
    tableBlocksLaw_restrict_prob_le hA hU hsub hdA hJ u
  have hq (v : BlockBits J.card b) : q.prob v ≤ Q :=
    tableBlocksLaw_prob_le hB hdB hJ v
  have hbias := (task.orientedEncoding_parityBound henc situation).bias_le p q (scale * P) Q
    (by dsimp [P]; positivity) (by dsimp [Q]; positivity) hp hq
  have hread : bitBias
      (task.independentQueryLaw situation I (uniformOnSupport U hU) (uniformOnSupport B hB))
      (fun out => innerProductNoise out mask) =
      |p.expect (fun u => q.expect (fun v => xorBitSign (blockGadgetParity (task.orientedEncoding situation) u v)))| := by
    unfold bitBias independentQueryLaw
    rw [observe_expect, conditionalPairLaw_expect]
    simp only [task.query_mask_sign_eq situation I mask,
      task.queryRecord_blockGadgetParity situation (queryMaskSupport I mask)]
    simp only [p, q, J, tableBlocksLaw, observe_expect]
  have hbase : (2 : ℝ) * N = (2 : ℝ) ^ (1 + L) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hN₀]
  have hNpow : (((2 : ℝ) * N)⁻¹) ^ s = (2 : ℝ) ^ (-(1 + L) * s) := by
    rw [hbase, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hscale : (2 : ℝ) ^ (-γ * b) / 8 = (2 : ℝ) ^ (-γ * b - 3) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hL : L ≤ (b : ℝ) / c := (le_div_iff₀ hc).mpr (by simpa only [L, mul_comm] using hb)
  have hγs : γ * b ≤ γ * b * s := by nlinarith only [hs₁, mul_nonneg hγ hb₀.le]
  have hLs := mul_le_mul_of_nonneg_right hL hs₀
  have hτs := mul_le_mul_of_nonneg_right hτ (mul_nonneg hb₀.le hs₀)
  rw [show (κ + γ + 1 / c + 4 / (b : ℝ)) * ((b : ℝ) * s) =
    κ * b * s + γ * b * s + ((b : ℝ) / c) * s + 4 * s by field_simp [hc.ne', hb₀.ne']] at hτs
  have hpow : P * Q * (2 : ℝ) ^ (κ * b * s) ≤
      ((2 : ℝ) ^ (-γ * b) / 8) * (((2 : ℝ) * N)⁻¹ ^ s) := by
    dsimp only [P, Q]
    rw [hscale, hNpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [hγs, hLs, hs₁, hτs]
  have hcard : (I.card : ℝ) ≤ N := by
    have h : I.card ≤ N := by simpa only [Fintype.card_fin] using I.card_le_univ
    exact_mod_cast h
  have hI₀ : (0 : ℝ) < I.card := by
    exact_mod_cast ((queryMaskSupport_nonempty I mask hmask).mono hJ).card_pos
  have hinv : (((2 : ℝ) * N)⁻¹) ≤ (((2 : ℝ) * I.card)⁻¹) := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * I.card)
        (mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2))
  rw [hread]
  calc
    _ ≤ (scale * P) * Q * (2 : ℝ) ^ (κ * b * s) := hbias
    _ = scale * (P * Q * (2 : ℝ) ^ (κ * b * s)) := by ring
    _ ≤ scale * (((2 : ℝ) ^ (-γ * b) / 8) * (((2 : ℝ) * N)⁻¹ ^ s)) :=
      mul_le_mul_of_nonneg_left hpow hscale₀
    _ ≤ _ := by
      rw [← queryMaskSupport_card I mask]
      change _ ≤ (scale * ((2 : ℝ) ^ (-γ * b) / 8)) * (((2 : ℝ) * I.card)⁻¹ ^ s)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv s) (by positivity)

/-- Equations (430) and (431) on the actual output word. The support
ratio is one in (430) and at most two in (431). -/
theorem independentQueryLaw_relative_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ)
    (situation : Bool) (I : Finset (Fin N)) {A U B : Finset task.SideTable}
    (hA : A.Nonempty) (hU : U.Nonempty) (hB : B.Nonempty) (hsub : U ⊆ A)
    {c δ₀ δ₁ γ : ℝ} (hc : 0 < c) (hb : c * Real.logb 2 N ≤ b) (hγ : 0 ≤ γ)
    (hdA : denseOnTables δ₀ I A) (hdB : denseOnTables δ₁ I B)
    (hτ : κ + γ + 1 / c + 4 / (b : ℝ) ≤ δ₀ + δ₁)
    (out : BitString I.card) :
    let μ := task.independentQueryLaw situation I (uniformOnSupport U hU) (uniformOnSupport B hB)
    let ε := ((A.card : ℝ) / U.card) * ((2 : ℝ) ^ (-γ * b) / 8)
    (1 - ε) / (2 : ℝ) ^ I.card ≤ μ.prob out ∧ μ.prob out ≤ (1 + ε) / (2 : ℝ) ^ I.card := by
  intro μ ε
  apply pointwise_uniform_of_geometric_parity_bias μ out (by dsimp [ε]; positivity)
  exact task.independentQueryLaw_mask_bias_le_of_parityBound henc situation I hA hU hB hsub hc hb hγ hdA hdB hτ

/-- The inner-product case of the selected-output parity estimate. -/
theorem independentQueryLaw_mask_bias_le (henc : task.encoding = innerProductNoise)
    (situation : Bool) (I : Finset (Fin N)) {A U B : Finset task.SideTable}
    (hA : A.Nonempty) (hU : U.Nonempty) (hB : B.Nonempty) (hsub : U ⊆ A)
    {c δ₀ δ₁ γ : ℝ} (hc : 0 < c) (hb : c * Real.logb 2 N ≤ b) (hγ : 0 ≤ γ)
    (hdA : denseOnTables δ₀ I A) (hdB : denseOnTables δ₁ I B)
    (hτ : 3 / 2 + γ + 1 / c + 4 / (b : ℝ) ≤ δ₀ + δ₁)
    (mask : BitString I.card) (hmask : mask ≠ fun _ => false) :
    bitBias (task.independentQueryLaw situation I (uniformOnSupport U hU) (uniformOnSupport B hB))
      (fun out => innerProductNoise out mask) ≤
      (((A.card : ℝ) / U.card) * ((2 : ℝ) ^ (-γ * b) / 8)) *
        (((2 : ℝ) * I.card)⁻¹ ^ paritySupportSize mask) :=
  task.independentQueryLaw_mask_bias_le_of_parityBound (henc.symm ▸ innerProduct_encodingParityBound b)
    situation I hA hU hB hsub hc hb hγ hdA hdB hτ mask hmask

/-- The inner-product case of the pointwise relative output estimate. -/
theorem independentQueryLaw_relative (henc : task.encoding = innerProductNoise)
    (situation : Bool) (I : Finset (Fin N)) {A U B : Finset task.SideTable}
    (hA : A.Nonempty) (hU : U.Nonempty) (hB : B.Nonempty) (hsub : U ⊆ A)
    {c δ₀ δ₁ γ : ℝ} (hc : 0 < c) (hb : c * Real.logb 2 N ≤ b) (hγ : 0 ≤ γ)
    (hdA : denseOnTables δ₀ I A) (hdB : denseOnTables δ₁ I B)
    (hτ : 3 / 2 + γ + 1 / c + 4 / (b : ℝ) ≤ δ₀ + δ₁)
    (out : BitString I.card) :
    let μ := task.independentQueryLaw situation I (uniformOnSupport U hU) (uniformOnSupport B hB)
    let ε := ((A.card : ℝ) / U.card) * ((2 : ℝ) ^ (-γ * b) / 8)
    (1 - ε) / (2 : ℝ) ^ I.card ≤ μ.prob out ∧ μ.prob out ≤ (1 + ε) / (2 : ℝ) ^ I.card :=
  task.independentQueryLaw_relative_of_parityBound (henc.symm ▸ innerProduct_encodingParityBound b)
    situation I hA hU hB hsub hc hb hγ hdA hdB hτ out

section LiveRectangle

variable {M S : ℕ} {params : task.FixedSimulationParameters}

/-- Outside the already-enforced coordinates, the independent query word
has the validity probability of the full pair. It also holds after any
restriction of the active support. -/
theorem FixedSimulationState.independentQueryLaw_free_prob (state : task.FixedSimulationState params S)
    (oracle : Fin N → Bool) (h : state.agreesOffFree oracle)
    {U : Finset task.SideTable} (hU : U.Nonempty) (hUA : U ⊆ state.active) :
    (task.independentQueryLaw state.situation state.free (uniformOnSupport U hU)
      (uniformOnSupport state.inactive state.inactive_nonempty)).prob
      (fun j => oracle (queryEnumeration state.free j).val) =
      (uniformOnSupport U hU).expect (rowLikelihood
        (uniformOnSupport state.inactive state.inactive_nonempty) (task.matchesOracle state.situation oracle)) := by
  let p := uniformOnSupport U hU
  let q := uniformOnSupport state.inactive state.inactive_nonempty
  let out := fun j : Fin state.free.card => oracle (queryEnumeration state.free j).val
  rw [independentQueryLaw, observe_mass, Fintype.sum_prod_type, FinDist.expect]
  apply Finset.sum_congr rfl
  intro x _
  rw [rowLikelihood, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change (if task.queryRecord state.situation state.free x y = out then
    p.prob x * q.prob y else 0) = p.prob x *
      (if task.matchesOracle state.situation oracle x y then q.prob y else 0)
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ state.inactive
    · have he : task.matchesOracle state.situation oracle x y ↔
          task.queryRecord state.situation state.free x y = out :=
        state.matchesOracle_iff_freeRecord oracle h (hUA hx) hy
      by_cases ho : task.matchesOracle state.situation oracle x y
      · simp only [ho, he.mp ho, ite_true]
      · have hr : task.queryRecord state.situation state.free x y ≠ out := fun hr => ho (he.mpr hr)
        rw [ite_eq_right ho, ite_eq_right hr, mul_zero]
    · have hq : q.prob y = 0 := ite_eq_right hy
      simp only [hq, ite_self, mul_zero]
  · have hp : p.prob x = 0 := ite_eq_right hx
    simp only [hp, zero_mul, ite_self]

/-- Filtering the active support gives the conditional law on an event
of positive mass, with an exact joint probability identity. -/
private theorem jointSideEventMass_filter {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (A : Finset X) (hA : A.Nonempty) (q : FinDist Y) (E : X → Prop) (V : X → Y → Prop)
    (hU : (A.filter E).Nonempty) :
    jointSideEventMass (uniformOnSupport A hA) q V E =
      (uniformOnSupport (A.filter E) hU).expect (rowLikelihood q V) *
        sideEventMass (uniformOnSupport A hA) E := by
  let U := A.filter E
  let p := uniformOnSupport A hA
  let p' := uniformOnSupport U hU
  have hUpos : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  have hm : sideEventMass p E = (U.card : ℝ) / A.card := by
    calc
      _ = eventMass p E := by rw [sideEventMass, eventMass, Finset.sum_filter]
      _ = _ := uniformOnSupport_event A hA E
  rw [jointSideEventMass, hm, FinDist.expect, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  change (if E x then p.prob x * rowLikelihood q V x else 0) =
    p'.prob x * rowLikelihood q V x * ((U.card : ℝ) / A.card)
  by_cases hx : x ∈ A <;> by_cases hE : E x
  · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, hE⟩
    have hp : p.prob x = (A.card : ℝ)⁻¹ := ite_eq_left hx
    have hp' : p'.prob x = (U.card : ℝ)⁻¹ := ite_eq_left hxU
    rw [ite_eq_left hE, hp, hp']
    calc
      _ = rowLikelihood q V x * (A.card : ℝ)⁻¹ := mul_comm _ _
      _ = ((U.card : ℝ)⁻¹ * U.card) * (rowLikelihood q V x * (A.card : ℝ)⁻¹) := by
        rw [inv_mul_cancel₀ hUpos, one_mul]
      _ = _ := by rw [div_eq_mul_inv]; ring
  · have hxU : x ∉ U := fun hxU => hE (Finset.mem_filter.mp hxU).2
    have hp' : p'.prob x = 0 := ite_eq_right hxU
    simp only [hp', hE, ite_false, zero_mul]
  · have hxU : x ∉ U := fun hxU => hx (Finset.mem_filter.mp hxU).1
    have hp : p.prob x = 0 := ite_eq_right hx
    have hp' : p'.prob x = 0 := ite_eq_right hxU
    simp only [hp, hp', zero_mul, ite_self]
  · have hxU : x ∉ U := fun hxU => hx (Finset.mem_filter.mp hxU).1
    have hp' : p'.prob x = 0 := ite_eq_right hxU
    simp only [hp', hE, ite_false, zero_mul]

/-- Lemma E.19 for the fixed-record simulator. On a rectangle
agreeing at all previously queried coordinates, the density condition gives
a nonempty validity fiber and the claimed bound on its active marginal. -/
theorem FixedSimulationState.idealActiveLaw_tv_le (state : task.FixedSimulationState params S)
    (oracle : Fin N → Bool) (h : state.agreesOffFree oracle) (γ : ℝ) (hγ : 0 ≤ γ)
    (hτ : params.parityExponent + γ + 1 / params.c + 4 / (b : ℝ) ≤ (params.δ - params.ε) + params.δ) :
    ∃ hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty,
      tvDist (uniformOnSupport state.active state.active_nonempty)
        (state.idealActiveLaw oracle hv) ≤ (2 : ℝ) ^ (-γ * b) := by
  let A := state.active
  let B := state.inactive
  let I := state.free
  let p := uniformOnSupport A state.active_nonempty
  let q := uniformOnSupport B state.inactive_nonempty
  let V := task.matchesOracle state.situation oracle
  let out := fun j : Fin I.card => oracle (queryEnumeration I j).val
  let θ := (2 : ℝ) ^ (-γ * b)
  let reference := ((2 : ℝ) ^ I.card)⁻¹
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 := by
    dsimp only [θ]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (Nat.cast_nonneg b))
  have href : 0 < reference := by dsimp [reference]; positivity
  have hglobal : (1 - θ / 8) * reference ≤ p.expect (rowLikelihood q V) ∧
      p.expect (rowLikelihood q V) ≤ (1 + θ / 8) * reference := by
    have hUpos : (A.card : ℝ) ≠ 0 := by exact_mod_cast state.active_nonempty.card_pos.ne'
    have hb := task.independentQueryLaw_relative_of_parityBound params.parity_bound state.situation I
      state.active_nonempty state.active_nonempty state.inactive_nonempty (Finset.Subset.rfl)
      (by linarith [params.c_ge_four]) params.width_bound hγ state.active_dense state.inactive_dense hτ out
    dsimp only at hb
    rw [div_self hUpos, one_mul, state.independentQueryLaw_free_prob oracle h
      state.active_nonempty Finset.Subset.rfl] at hb
    simpa only [div_eq_mul_inv, θ, reference] using hb
  have hcond (E : task.SideTable → Prop) (he : 1 / 2 ≤ sideEventMass p E) :
      (1 - θ / 4) * reference * sideEventMass p E ≤ jointSideEventMass p q V E ∧
      jointSideEventMass p q V E ≤ (1 + θ / 4) * reference * sideEventMass p E := by
    let U := A.filter E
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast state.active_nonempty.card_pos
    have hmass : sideEventMass p E = (U.card : ℝ) / A.card := by
      calc
        _ = eventMass p E := by rw [sideEventMass, eventMass, Finset.sum_filter]
        _ = _ := uniformOnSupport_event A state.active_nonempty E
    have hhalf : (1 / 2 : ℝ) * A.card ≤ U.card := (le_div_iff₀ hApos).mp (hmass ▸ he)
    have hUpos : (0 : ℝ) < U.card := (mul_pos (by norm_num) hApos).trans_le hhalf
    have hU : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUpos)
    have hsub : U ⊆ A := Finset.filter_subset E A
    have hratio : (A.card : ℝ) / U.card ≤ 2 := (div_le_iff₀ hUpos).mpr (by linarith)
    have hb := task.independentQueryLaw_relative_of_parityBound params.parity_bound state.situation I
      state.active_nonempty hU state.inactive_nonempty hsub (by linarith [params.c_ge_four])
      params.width_bound hγ state.active_dense state.inactive_dense hτ out
    dsimp only at hb
    rw [state.independentQueryLaw_free_prob oracle h hU hsub] at hb
    have hε : ((A.card : ℝ) / U.card) * (θ / 8) ≤ θ / 4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hratio (show 0 ≤ θ / 8 by positivity)]
    have hp : 0 ≤ sideEventMass p E := he.trans' (by norm_num)
    have hlow : (1 - θ / 4) * reference ≤
        (uniformOnSupport U hU).expect (rowLikelihood q V) :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hε 1) href.le).trans
        (by simpa only [reference, div_eq_mul_inv, θ] using hb.1)
    have hhigh : (uniformOnSupport U hU).expect (rowLikelihood q V) ≤
        (1 + θ / 4) * reference :=
      (by simpa only [reference, div_eq_mul_inv, θ] using hb.2 :
        _ ≤ (1 + ((A.card : ℝ) / U.card) * (θ / 8)) * reference).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hε]) href.le)
    have hjoint : jointSideEventMass p q V E = (uniformOnSupport U hU).expect (rowLikelihood q V) *
        sideEventMass p E := jointSideEventMass_filter A state.active_nonempty q E V hU
    rw [hjoint]
    exact ⟨mul_le_mul_of_nonneg_right hlow hp, mul_le_mul_of_nonneg_right hhigh hp⟩
  have hpos : 0 < p.expect (rowLikelihood q V) :=
    (mul_pos (by linarith) href).trans_le hglobal.1
  have hrect := task.orientedRectangle_validity_mass state.situation oracle A B
    state.active_nonempty state.inactive_nonempty
  have hv : (task.orientedRectangle state.situation oracle A B).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hcard
    have hz : (task.orientedRectangle state.situation oracle A B).card = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hrect
    exact hpos.ne' hrect
  refine ⟨hv, ?_⟩
  rw [state.idealActiveLaw_eq_posterior oracle hv hpos]
  exact posterior_tv_of_balanced_events p q V href hθ hθ₁ hglobal hcond

/-- The density budget already carried by the simulator
implies the margin needed to compare its live active law to the ideal law. -/
theorem FixedSimulationParameters.marginal_density_budget (params : task.FixedSimulationParameters) :
    params.parityExponent + params.γ + 1 / params.c + 4 / (b : ℝ) ≤ (params.δ - params.ε) + params.δ := by
  have hc : 0 < params.c := by linarith [params.c_ge_four]
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast params.size_ge_two
  have hlog : 1 ≤ Real.logb 2 (N : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hN
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hcb : params.c ≤ (b : ℝ) := by
    calc
      _ = params.c * 1 := by rw [mul_one]
      _ ≤ params.c * Real.logb 2 (N : ℝ) := mul_le_mul_of_nonneg_left hlog hc.le
      _ ≤ _ := params.width_bound
  have hec : params.c * params.ε ≤ params.c := mul_le_of_le_one_right hc.le params.eps_le_one
  have hb : 4 / (b : ℝ) ≤ 4 / params.c := div_le_div_of_nonneg_left (by norm_num) hc hcb
  have he : 17 / params.c ≤ 17 / (params.c * params.ε) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hc params.eps_pos) hec
  have hsmall : 1 / params.c + 4 / params.c ≤ 17 / params.c := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hc.le
  exact (by linarith only [hb, he, hsmall] :
    params.parityExponent + params.γ + 1 / params.c + 4 / (b : ℝ) ≤
      params.parityExponent + 17 / (params.c * params.ε) + params.γ).trans params.density_sum

/-- The actual E.24 comparison in a live rectangle has an input-specific
single-round failure bound using only the simulator's parameters. -/
theorem FixedSimulationState.segmentCoupling_bad_le_of_agreesOffFree
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (h : state.agreesOffFree oracle) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1) :
    ∃ hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty,
      eventMass (state.segmentCoupling machine layers address oracle hv) (fun z =>
        z.1 ≠ state.segmentReadout machine layers address z.2.1 ∨
          match z.1 with
          | none => False
          | some (x, j) => state.paddedSuffix machine layers address x j < cutoff) ≤
        2 * (2 : ℝ) ^ (-params.γ * b) + cutoff := by
  obtain ⟨hv, hTV⟩ := state.idealActiveLaw_tv_le oracle h params.γ params.gamma_pos.le
    params.marginal_density_budget
  refine ⟨hv, ?_⟩
  rw [two_mul]
  have hg := state.segmentCoupling_bad_le machine layers address oracle hv _ cutoff hTV hcutoff hunit
  dsimp only at hg
  refine le_trans ?_ hg
  unfold eventMass
  apply le_of_eq
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro z _
    obtain ⟨a, pair⟩ := z
    cases a <;> rfl
  · intro z _
    rfl

end LiveRectangle

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
