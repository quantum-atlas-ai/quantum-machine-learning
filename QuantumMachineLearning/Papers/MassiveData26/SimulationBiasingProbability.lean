module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationBiasingRows
public import QuantumMachineLearning.Papers.MassiveData26.SimulationProjection
public import QuantumMachineLearning.Papers.MassiveData26.LowDiscrepancyBlockLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# The probability of a fixed biasing witness in E.22

Full-table laws project to the selected blocks with their true fiber
weights. Conditioning on a second set of coordinates costs at most
the inverse mass of that fiber. E.13 then bounds the mass of active
tables detected by this choice of witness from the parity rectangle bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_event observe_expect observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {N b : ℕ}

/-- Project the table to the chosen coordinates in the same order as the query record. -/
def tableBlocks (S : Finset (Fin N)) (x : Fin N → BitString b) : BlockBits S.card b :=
  fun j => x (queryEnumeration S j).val

/-- The pushforward of the uniform full-table law to the selected blocks. -/
def tableBlocksLaw (S : Finset (Fin N)) (A : Finset (Fin N → BitString b))
    (hA : A.Nonempty) : FinDist (BlockBits S.card b) :=
  observe (uniformOnSupport A hA) (tableBlocks S)

private theorem projected_eq_iff (S : Finset (Fin N)) (x y : Fin N → BitString b) :
    tableBlocks S x = tableBlocks S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi
    simpa only [tableBlocks, Equiv.apply_symm_apply] using
      congrFun h ((queryEnumeration S).symm ⟨i, hi⟩)
  · intro h
    funext j
    exact h (queryEnumeration S j).val (queryEnumeration S j).property

private theorem projected_surjective (S : Finset (Fin N)) :
    Function.Surjective (tableBlocks S : (Fin N → BitString b) → BlockBits S.card b) := by
  intro u
  refine ⟨fillFreeTable S (u ∘ (queryEnumeration S).symm) (fun _ _ => false), ?_⟩
  funext j
  simp [tableBlocks, fillFreeTable, (queryEnumeration S j).property]

/-- A projected atom has exactly the mass of its full-table fiber. -/
theorem tableBlocksLaw_prob (S : Finset (Fin N)) (A : Finset (Fin N → BitString b))
    (hA : A.Nonempty) (x : Fin N → BitString b) :
    (tableBlocksLaw S A hA).prob (tableBlocks S x) = ((densityFiber A S x).card : ℝ) / A.card := by
  let E : (Fin N → BitString b) → Prop := fun y => tableBlocks S y = tableBlocks S x
  have hmass : (tableBlocksLaw S A hA).prob (tableBlocks S x) =
      eventMass (uniformOnSupport A hA) E := by
    rw [tableBlocksLaw, observe_mass, eventMass, Finset.sum_filter]
  have hf : A.filter E = densityFiber A S x := by
    ext y
    simp only [Finset.mem_filter, mem_densityFiber, E, projected_eq_iff]
  rw [hmass, uniformOnSupport_event, hf]

/-- Density bounds every atom of the active block marginal. -/
theorem tableBlocksLaw_prob_le {δ : ℝ} {F S : Finset (Fin N)}
    {A : Finset (Fin N → BitString b)} (hA : A.Nonempty) (hdense : denseOnTables δ F A)
    (hSF : S ⊆ F) (u : BlockBits S.card b) :
    (tableBlocksLaw S A hA).prob u ≤ (2 : ℝ) ^ (-δ * b * S.card) := by
  obtain ⟨x, rfl⟩ := projected_surjective S u
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [tableBlocksLaw_prob, div_le_iff₀ hApos]
  exact hdense S hSF x

/-- Restricting a uniform support increases each projected atom by
at most the ratio of the original support size to the retained size. -/
theorem tableBlocksLaw_restrict_prob_le {δ : ℝ} {F S : Finset (Fin N)}
    {A U : Finset (Fin N → BitString b)} (hA : A.Nonempty) (hU : U.Nonempty)
    (hsub : U ⊆ A) (hdense : denseOnTables δ F A)
    (hSF : S ⊆ F) (u : BlockBits S.card b) :
    (tableBlocksLaw S U hU).prob u ≤
      ((A.card : ℝ) / U.card) * (2 : ℝ) ^ (-δ * b * S.card) := by
  obtain ⟨x, rfl⟩ := projected_surjective S u
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hf : densityFiber U S x ⊆ densityFiber A S x := by
    intro y hy
    obtain ⟨hmem, he⟩ := mem_densityFiber.mp hy
    exact mem_densityFiber.mpr ⟨hsub hmem, he⟩
  rw [tableBlocksLaw_prob, div_le_iff₀ hUpos]
  calc
    _ ≤ ((densityFiber A S x).card : ℝ) := by exact_mod_cast Finset.card_le_card hf
    _ ≤ (2 : ℝ) ^ (-δ * b * S.card) * A.card := hdense S hSF x
    _ = _ := by field_simp [hUpos.ne']

/-- Conditioning costs at most the exact negative log mass of the
conditioning fiber, in the point-probability form of (445). -/
theorem conditioned_tableBlocksLaw_prob_le {δ : ℝ} {F S J : Finset (Fin N)}
    {R : Finset (Fin N → BitString b)} (hR : R.Nonempty) (hdense : denseOnTables δ F R)
    (hSF : S ⊆ F) (values : Fin N → BitString b)
    (hJ : (densityFiber R J values).Nonempty) (u : BlockBits S.card b) :
    (tableBlocksLaw S (densityFiber R J values) hJ).prob u ≤
      (2 : ℝ) ^ (-δ * b * S.card + (δ * b * J.card + tableFiberExcess δ R J values)) := by
  obtain ⟨x, rfl⟩ := projected_surjective S u
  let B := densityFiber R J values
  let a := δ * (b : ℝ) * (J.card : ℝ)
  let e := tableFiberExcess δ R J values
  let d := -δ * (b : ℝ) * (S.card : ℝ)
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hJ.card_pos
  have hsub : densityFiber B S x ⊆ densityFiber R S x := by
    intro y hy
    obtain ⟨hyB, hxy⟩ := mem_densityFiber.mp hy
    exact mem_densityFiber.mpr ⟨(mem_densityFiber.mp hyB).1, hxy⟩
  have hcard : ((densityFiber B S x).card : ℝ) ≤ (densityFiber R S x).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hmass : (2 : ℝ) ^ e * (B.card : ℝ) = (2 : ℝ) ^ (-a) * R.card := by
    simpa only [a, e, B, neg_mul] using tableFiberExcess_mass δ R J values hR hJ
  have hsize : (R.card : ℝ) = (2 : ℝ) ^ (a + e) * B.card := by
    calc
      _ = (2 : ℝ) ^ a * ((2 : ℝ) ^ (-a) * R.card) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero,
          one_mul]
      _ = _ := by rw [← hmass, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [tableBlocksLaw_prob, div_le_iff₀ hBpos]
  change ((densityFiber B S x).card : ℝ) ≤ (2 : ℝ) ^ (d + (a + e)) * B.card
  calc
    _ ≤ ((densityFiber R S x).card : ℝ) := hcard
    _ ≤ (2 : ℝ) ^ d * R.card := hdense S hSF x
    _ = _ := by conv_lhs => rw [hsize, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

/-- The degree constraint in (437) bounds both the conditioning loss
and the number of conditioned coordinates. Empty conditioning has zero loss. -/
theorem biasingWitness_conditioning_bounds {c δ ε : ℝ} (hN : 2 ≤ N)
    (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hεb : 4 < ε * b)
    (hb : c * Real.logb 2 N ≤ b) (hδ : δ ≤ 1)
    {F S J : Finset (Fin N)} (hJF : J ⊆ F) {R : Finset (Fin N → BitString b)}
    (hdense : denseOnTables δ F R) (values : Fin N → BitString b)
    (hJ : (densityFiber R J values).Nonempty)
    (hdeg : (ε * b * J.card + tableFiberExcess δ R J values - 2) / Real.logb 2 N ≤
      (S.card : ℝ)) :
    δ * b * J.card + tableFiberExcess δ R J values ≤ 2 * b * S.card / (c * ε) ∧
      (J.card : ℝ) ≤ 2 * S.card / (c * ε) := by
  let L := Real.logb 2 (N : ℝ)
  let e := tableFiberExcess δ R J values
  have hL : 0 < L := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  have hce : 0 < c * ε := mul_pos hc hε
  have hbpos : 0 < (b : ℝ) := (mul_pos hc hL).trans_le hb
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · have hf : densityFiber R ∅ values = R := by
      ext x
      simp [mem_densityFiber]
    have hR0 : (R.card : ℝ) ≠ 0 := by
      have hR : R.Nonempty := hf ▸ hJ
      exact_mod_cast hR.card_pos.ne'
    simp only [tableFiberExcess, hf, Finset.card_empty, Nat.cast_zero, mul_zero, Real.rpow_zero,
      one_mul, div_self hR0, Real.logb_one, zero_add]
    constructor <;> positivity
  have hj : (1 : ℝ) ≤ J.card := by exact_mod_cast hJne.card_pos
  have he : 0 ≤ e := tableFiberExcess_nonneg hdense hJF values hJ
  have hhalf : 2 ≤ ε * b * (J.card : ℝ) / 2 := by nlinarith [mul_le_mul_of_nonneg_left hj (mul_pos hε hbpos).le]
  have hd := (div_le_iff₀ hL).mp hdeg
  have hjoint : ε * b * (J.card : ℝ) / 2 + e ≤ (S.card : ℝ) * L := by linarith
  have hbound : ((S.card : ℝ) * L) * c ≤ (S.card : ℝ) * b := by
    simpa only [mul_assoc, mul_comm L c] using mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg S.card)
  have hcost : (δ * b * (J.card : ℝ) + e) * ε ≤
      2 * (ε * b * (J.card : ℝ) / 2 + e) := by
    have hδJ := mul_le_mul_of_nonneg_right hδ (show 0 ≤ (b : ℝ) * J.card by positivity)
    have hεe := mul_le_mul_of_nonneg_right hε₁ he
    nlinarith [mul_le_mul_of_nonneg_right hδJ hε.le]
  constructor
  · apply (le_div_iff₀ hce).mpr
    calc
      _ = ((δ * b * (J.card : ℝ) + e) * ε) * c := by ring
      _ ≤ (2 * ((S.card : ℝ) * L)) * c :=
        mul_le_mul_of_nonneg_right (hcost.trans (mul_le_mul_of_nonneg_left hjoint (by norm_num))) hc.le
      _ ≤ _ := by nlinarith
  · apply (le_div_iff₀ hce).mpr
    apply (mul_le_mul_iff_right₀ hbpos).mp
    calc
      _ = 2 * ((ε * b * (J.card : ℝ) / 2) * c) := by ring
      _ ≤ 2 * (((S.card : ℝ) * L) * c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hc.le) (by norm_num)
      _ ≤ _ := by nlinarith

/-- The threshold in (447) is no greater than the exact threshold in (437). -/
private theorem biasing_threshold_le (hN : 2 ≤ N) (s : ℕ) (hs : 0 < s) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : c * Real.logb 2 N ≤ b) :
    (2 : ℝ) ^ (-(3 / (c * ε)) * b * s) ≤ (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ s := by
  let L := Real.logb 2 (N : ℝ)
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ L := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hN₂
    simpa [L, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hce : 0 < c * ε := mul_pos hc hε
  have hL' : L ≤ (b : ℝ) / (c * ε) := (le_div_iff₀ hce).mpr (by
    have hεL := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hc.le (show 0 ≤ L by linarith))
    calc
      _ = ε * (c * L) := by ring
      _ ≤ c * L := by simpa only [one_mul] using hεL
      _ ≤ _ := hb)
  have hNpow : (2 : ℝ) ^ L = N := Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le (by norm_num) hN₂)
  have hprod : (2 : ℝ) * N = (2 : ℝ) ^ (1 + L) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, hNpow]
  rw [hprod, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    one_div, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hLmul := mul_le_mul_of_nonneg_right hL' (show (0 : ℝ) ≤ s by positivity)
  have hSL := mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ s by positivity)
  rw [show -(3 / (c * ε)) * (b : ℝ) * (s : ℝ) = -3 * ((b : ℝ) / (c * ε) * s) by ring]
  nlinarith

namespace NOPE

variable {T : ℕ} (task : NOPE N T b)

/-- For the inner-product gadget, the parity of the enumerated query
answers is the parity computed on the corresponding pair of block inputs. -/
theorem queryRecord_innerProductParity (henc : task.encoding = innerProductNoise)
    (situation : Bool) (S : Finset (Fin N)) (x y : task.SideTable) :
    xorRecord (task.queryRecord situation S x y) =
      innerProductBlockParity (tableBlocks S x) (tableBlocks S y) := by
  unfold innerProductBlockParity
  congr 1
  funext j
  cases situation
  · simp only [queryRecord, tableBlocks, henc, Bool.false_eq_true, ↓reduceIte]
  · simp only [queryRecord, tableBlocks, henc, ↓reduceIte]
    exact congrArg (fun bits : BitString b => decide (Odd (Finset.univ.filter fun i => bits i).card))
      (funext fun i => Bool.and_comm _ _)

/-- The encoding with its inputs ordered as the current active and
inactive supports. -/
def orientedEncoding (situation : Bool) (x y : BitString b) : Bool :=
  if situation then task.encoding y x else task.encoding x y

/-- A parity bound continues to hold after a change of situation. -/
theorem orientedEncoding_parityBound {κ : ℝ} (h : HasEncodingParityBound task.encoding κ)
    (situation : Bool) : HasEncodingParityBound (task.orientedEncoding situation) κ := by
  cases situation
  · exact h
  · exact h.transpose

/-- The actual query record uses the block gadget in its current orientation. -/
theorem queryRecord_blockGadgetParity (situation : Bool) (S : Finset (Fin N)) (x y : task.SideTable) :
    xorRecord (task.queryRecord situation S x y) =
      blockGadgetParity (task.orientedEncoding situation) (tableBlocks S x) (tableBlocks S y) := rfl

private theorem projected_bias (situation : Bool) (S : Finset (Fin N)) (x : task.SideTable)
    (B : Finset task.SideTable) (hB : B.Nonempty) :
    bitBias (tableBlocksLaw S B hB) (blockGadgetParity (task.orientedEncoding situation) (tableBlocks S x)) =
      bitBias (uniformOnSupport B hB) (fun y => xorRecord (task.queryRecord situation S x y)) := by
  unfold bitBias tableBlocksLaw
  rw [observe_expect]
  simp only [task.queryRecord_blockGadgetParity situation S x]

/-- Equations (445)–(448) for a fixed choice of the original coordinate
sets and conditioning assignment, using the parity rectangle exponent. -/
theorem fixed_biasingWitness_mass_le_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : κ + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F S J : Finset (Fin N)} (hSF : S ⊆ F) (hS : S.Nonempty) (hJF : J ⊆ F)
    {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R)
    (values : task.SideTable) (hJ : (densityFiber R J values).Nonempty)
    (hdeg : (ε * b * J.card + tableFiberExcess δ₁ R J values - 2) / Real.logb 2 N ≤
      (S.card : ℝ)) :
    eventMass (uniformOnSupport A hA)
      (fun x => (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card <
        bitBias (uniformOnSupport (densityFiber R J values) hJ)
          (fun y => xorRecord (task.queryRecord situation S x y))) ≤
      (2 : ℝ) ^ (-(γ + 5 / (c * ε)) * b * S.card) := by
  let z : ℝ := b * S.card
  let d := c * ε
  let p := tableBlocksLaw S A hA
  let q := tableBlocksLaw S (densityFiber R J values) hJ
  let P := (2 : ℝ) ^ (-δ₀ * z)
  let Q := (2 : ℝ) ^ ((-δ₁ + 2 / d) * z)
  let t := (2 : ℝ) ^ (-(3 / d) * z)
  have hd : 0 < d := mul_pos hc hε
  have hz : 0 ≤ z := by positivity
  have hlog : 1 ≤ Real.logb 2 (N : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast hN)
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hdz : d ≤ z := by
    have hbc : c ≤ (b : ℝ) := by nlinarith
    have hS₁ : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    calc
      _ ≤ c := by nlinarith
      _ ≤ b := hbc
      _ ≤ _ := by dsimp [z]; nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have hzd : 1 ≤ z / d := (le_div_iff₀ hd).mpr (by simpa using hdz)
  have hp (u : BlockBits S.card b) : p.prob u ≤ P := by
    simpa only [p, P, z, mul_assoc] using tableBlocksLaw_prob_le hA hdA hSF u
  have hq (v : BlockBits S.card b) : q.prob v ≤ Q := by
    have hcond := (biasingWitness_conditioning_bounds hN hc hε hε₁ hεb hb hδ₁ hJF
      hdR values hJ hdeg).1
    refine (conditioned_tableBlocksLaw_prob_le hR hdR hSF values hJ v).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [Q, d, z]
    rw [show (-δ₁ + 2 / (c * ε)) * ((b : ℝ) * S.card) =
      -δ₁ * b * S.card + 2 * b * S.card / (c * ε) by ring]
    linarith only [hcond]
  have hth : t ≤ (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card := by
    simpa only [t, z, d, mul_assoc] using biasing_threshold_le hN S.card hS.card_pos hc hε hε₁ hb
  let E (u : BlockBits S.card b) := t < bitBias q (blockGadgetParity (task.orientedEncoding situation) u)
  have hE : eventMass p E ≤ 2 * (P * Q * (2 : ℝ) ^ (κ * z)) / t := by
    simpa only [E, z, mul_assoc] using
      (task.orientedEncoding_parityBound henc situation).bad_rows_le p q P Q
        (by dsimp [P]; positivity) (by dsimp [Q]; positivity) hp hq t (by dsimp [t]; positivity)
  have hprob : eventMass (uniformOnSupport A hA)
      (fun x => (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card <
        bitBias (uniformOnSupport (densityFiber R J values) hJ)
          (fun y => xorRecord (task.queryRecord situation S x y))) ≤ eventMass p E := by
    change _ ≤ eventMass (tableBlocksLaw S A hA) E
    rw [tableBlocksLaw, observe_event]
    apply eventMass_mono
    intro x hx
    change t < bitBias (tableBlocksLaw S (densityFiber R J values) hJ)
      (blockGadgetParity (task.orientedEncoding situation) (tableBlocks S x))
    rw [task.projected_bias situation S x _ hJ]
    exact hth.trans_lt hx
  refine hprob.trans (hE.trans ?_)
  have hpow : 2 * (P * Q * (2 : ℝ) ^ (κ * z)) / t =
      (2 : ℝ) ^ ((1 + ((-δ₀ * z + (-δ₁ + 2 / d) * z) + κ * z)) - (-(3 / d) * z)) := by
    simp only [P, Q, t, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hτ hz
  change (κ + 17 / d + γ) * z ≤ (δ₀ + δ₁) * z at hmul
  calc
    _ ≤ -(γ + 5 / d) * z := by
      nlinarith only [hmul, hzd, show (2 / d) * z = 2 * (z / d) by ring,
        show (3 / d) * z = 3 * (z / d) by ring, show (5 / d) * z = 5 * (z / d) by ring,
        show (17 / d) * z = 17 * (z / d) by ring]
    _ = _ := by simp only [z, d, mul_assoc]

/-- Equations (445)–(448) for the source inner-product gadget. -/
theorem fixed_biasingWitness_mass_le (henc : task.encoding = innerProductNoise) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : 3 / 2 + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F S J : Finset (Fin N)} (hSF : S ⊆ F) (hS : S.Nonempty) (hJF : J ⊆ F)
    {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R)
    (values : task.SideTable) (hJ : (densityFiber R J values).Nonempty)
    (hdeg : (ε * b * J.card + tableFiberExcess δ₁ R J values - 2) / Real.logb 2 N ≤
      (S.card : ℝ)) :
    eventMass (uniformOnSupport A hA)
      (fun x => (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card <
        bitBias (uniformOnSupport (densityFiber R J values) hJ)
          (fun y => xorRecord (task.queryRecord situation S x y))) ≤
      (2 : ℝ) ^ (-(γ + 5 / (c * ε)) * b * S.card) :=
  task.fixed_biasingWitness_mass_le_of_parityBound
    (henc.symm ▸ innerProduct_encodingParityBound b) hN situation hc hε hε₁ hεb hb hδ₁
    hτ hSF hS hJF hA hR hdA hdR values hJ hdeg

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
