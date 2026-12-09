module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationPosterior
public import QuantumMachineLearning.Papers.MassiveData26.ParityFourier
public import Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# Answer probabilities and dangerous rows

The probabilities in (438)–(443) of arXiv:2604.07639v2 refer to the
actual oracle-answer vector on a set of queries. Its law is the image
of the uniform full-table support. Restricting the inactive table to
one answer is exactly the filter used by the simulator.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- Enumerate the chosen addresses in the finite bitstring convention
used by the Fourier bounds. -/
def queryEnumeration {I : Type*} (S : Finset I) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

namespace NOPE

variable {N T b : ℕ} (task : NOPE N T b)

/-- The simulator's encoded answers on the chosen set of addresses. -/
def queryRecord (situation : Bool) (I : Finset (Fin N))
    (active inactive : task.SideTable) : BitString I.card :=
  fun j =>
    let i := (queryEnumeration I j).val
    if situation then task.encoding (inactive i) (active i) else task.encoding (active i) (inactive i)

/-- Read just the queried coordinates of a supplied oracle. -/
def targetQueryRecord (_task : NOPE N T b) (I : Finset (Fin N))
    (answers : Fin N → Bool) : BitString I.card :=
  fun j => answers (queryEnumeration I j).val

/-- The actual answer law for a uniform draw of the inactive full table. -/
def queryAnswerLaw (situation : Bool) (I : Finset (Fin N))
    (active : task.SideTable) (R : Finset task.SideTable) (hR : R.Nonempty) :
    FinDist (BitString I.card) :=
  observe (uniformOnSupport R hR) (task.queryRecord situation I active)

/-- Equality with the requested answer vector is the coordinatewise
test used in the inactive-side restriction. -/
private theorem queryRecord_eq_iff (situation : Bool) (I : Finset (Fin N))
    (active inactive : task.SideTable) (answers : Fin N → Bool) :
    task.queryRecord situation I active inactive = targetQueryRecord task I answers ↔
      ∀ i ∈ I, (if situation then task.encoding (inactive i) (active i)
        else task.encoding (active i) (inactive i)) = answers i := by
  constructor
  · intro h i hi
    have hh := congrFun h ((queryEnumeration I).symm ⟨i, hi⟩)
    simpa only [queryRecord, targetQueryRecord, Equiv.apply_symm_apply] using hh
  · intro h
    funext j
    exact h (queryEnumeration I j).val (queryEnumeration I j).property

/-- The answer-law atom is the exact cardinality fraction retained
by the simulator. -/
theorem queryAnswerLaw_prob (situation : Bool) (I : Finset (Fin N))
    (active : task.SideTable) (R : Finset task.SideTable) (hR : R.Nonempty)
    (answers : Fin N → Bool) :
    (task.queryAnswerLaw situation I active R hR).prob (targetQueryRecord task I answers) =
      ((task.restrictQueriedValues situation I active answers R).card : ℝ) / R.card := by
  let E : task.SideTable → Prop := fun x =>
    task.queryRecord situation I active x = targetQueryRecord task I answers
  have hmass : (task.queryAnswerLaw situation I active R hR).prob (targetQueryRecord task I answers) =
      eventMass (uniformOnSupport R hR) E := by
    rw [queryAnswerLaw, observe_mass, eventMass, Finset.sum_filter]
  have hf : R.filter E = task.restrictQueriedValues situation I active answers R := by
    ext x
    simp only [Finset.mem_filter, restrictQueriedValues, E, queryRecord_eq_iff]
  rw [hmass, uniformOnSupport_event, hf]

end NOPE

/-- The degree weights for a wider register bound the corresponding
weights on a nonempty subregister. -/
private theorem parity_weight_mono {m n k : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (((2 : ℝ) * n)⁻¹) ^ k ≤ (((2 : ℝ) * m)⁻¹) ^ k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hp : 0 < (2 : ℝ) * m := by positivity
  have hq : (2 : ℝ) * m ≤ (2 : ℝ) * n := mul_le_mul_of_nonneg_left hn' (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  exact inv_anti₀ hp hq

/-- The dyadic mass threshold for a query of length m. -/
private theorem query_half_uniform (m : ℕ) :
    (2 : ℝ) ^ (-(m : ℝ) - 1) = (1 / 2) / (2 : ℝ) ^ m := by
  rw [show -(m : ℝ) - 1 = -((m : ℝ) + 1) by ring,
    Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
    Real.rpow_natCast, mul_inv_rev, ← div_eq_mul_inv, one_div]

/-- Equation (438) for the inactive side of the actual simulator.
Uniformly small unconditioned parity biases give the lower retained
fraction needed by the deficiency proof. -/
theorem NOPE.queried_retention_of_parities {N T b : ℕ} (task : NOPE N T b)
    (situation : Bool) (I : Finset (Fin N)) (active : task.SideTable)
    (R : Finset task.SideTable) (hR : R.Nonempty) (answers : Fin N → Bool)
    (h : ∀ mask : BitString I.card, mask ≠ (fun _ => false) →
      bitBias (task.queryAnswerLaw situation I active R hR) (fun y => innerProductNoise y mask) ≤
        (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ paritySupportSize mask) :
    (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ≤
      (task.restrictQueriedValues situation I active answers R).card := by
  have hsmall (mask : BitString I.card) (hn : mask ≠ (fun _ => false)) :
      bitBias (task.queryAnswerLaw situation I active R hR) (fun y => innerProductNoise y mask) ≤
        (1 / 2 : ℝ) * (((2 : ℝ) * I.card)⁻¹) ^ paritySupportSize mask := by
    have hi : 0 < I.card := by
      by_contra! hz
      apply hn
      funext i
      exfalso
      have := i.isLt
      omega
    have hIN : I.card ≤ N := by simpa using (Finset.card_le_univ (s := I))
    exact (h mask hn).trans (mul_le_mul_of_nonneg_left (parity_weight_mono hi hIN) (by norm_num))
  have hl := (pointwise_uniform_of_geometric_parity_bias
    (task.queryAnswerLaw situation I active R hR) (targetQueryRecord task I answers)
    (ε := 1 / 2) (by norm_num) hsmall).1
  rw [task.queryAnswerLaw_prob situation I active R hR answers] at hl
  apply (le_div_iff₀ (by exact_mod_cast hR.card_pos : (0 : ℝ) < R.card)).1
  simpa only [query_half_uniform, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hl


/-- The conditional Fourier upper bound of (443), including the cases
of zero or one queried coordinates. The register size is at most the
ambient number of coordinates. -/
private theorem query_atom_le_of_tail {m n : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n)
    {a : ℝ} (ha : 2 < a) (μ : FinDist (BitString m)) (x : BitString m)
    (h : ∀ mask, (a - 2) / Real.logb 2 n ≤ (paritySupportSize mask : ℝ) →
      bitBias μ (fun y => innerProductNoise y mask) ≤
        (1 / 2 : ℝ) * (((2 : ℝ) * n)⁻¹) ^ paritySupportSize mask) :
    μ.prob x ≤ (2 : ℝ) ^ (a - (m : ℝ) - 1) := by
  by_cases hm : 2 ≤ m
  · let L := Real.logb 2 n
    let t := (a - 2) / L
    have hL : 0 < L :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    have ht : 0 < t := div_pos (sub_pos.mpr ha) hL
    have hpar (mask : BitString m) (hm' : t ≤ (paritySupportSize mask : ℝ)) :
        bitBias μ (fun y => innerProductNoise y mask) ≤ (((2 : ℝ) * m)⁻¹) ^ paritySupportSize mask := by
      refine (h mask hm').trans ?_
      calc
        _ ≤ (((2 : ℝ) * n)⁻¹) ^ paritySupportSize mask := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)
        _ ≤ _ := parity_weight_mono (by omega) hmn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hpow : (n : ℝ) ^ t = (2 : ℝ) ^ (a - 2) := by
      have he : L * t = a - 2 := by dsimp [t]; field_simp [hL.ne']
      calc
        _ = ((2 : ℝ) ^ L) ^ t := by rw [show (2 : ℝ) ^ L = n from
          Real.rpow_logb (by norm_num) (by norm_num) hn0]
        _ = _ := by rw [← Real.rpow_mul (by norm_num), he]
    calc
      _ ≤ 2 * (m : ℝ) ^ t / (2 : ℝ) ^ m :=
        pointwise_upper_of_real_tail_parity_bias hm ht μ x hpar
      _ ≤ 2 * (n : ℝ) ^ t / (2 : ℝ) ^ m := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hm0.le (by exact_mod_cast hmn) ht.le) (by norm_num)) (by positivity)
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (a - 2) / (2 : ℝ) ^ (m : ℝ) := by
        rw [hpow, Real.rpow_one, Real.rpow_natCast]
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  · have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    have hx : μ.prob x ≤ 1 := by
      rw [← μ.sum_one]
      exact Finset.single_le_sum (fun y _ => μ.nonneg y) (Finset.mem_univ x)
    refine hx.trans ?_
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The projected table is δ-dense on the free coordinates, expressed
without replacing the true projection weights by a uniform law. -/
def denseOnTables {I : Type*} {b : ℕ} (δ : ℝ) (F : Finset I)
    (R : Finset (I → BitString b)) : Prop :=
  ∀ J ⊆ F, ∀ values : I → BitString b, ((densityFiber R J values).card : ℝ) ≤
    (2 : ℝ) ^ (-δ * (b : ℝ) * (J.card : ℝ)) * R.card

/-- The excess entropy of the specified fiber, relative to the
density lower bound at its set of coordinates. -/
def tableFiberExcess {I : Type*} {b : ℕ} (δ : ℝ) (R : Finset (I → BitString b))
    (J : Finset I) (values : I → BitString b) : ℝ :=
  Real.logb 2 (((2 : ℝ) ^ (-δ * (b : ℝ) * (J.card : ℝ)) * R.card) /
    (densityFiber R J values).card)

/-- For a nonempty fiber, the excess entropy exactly recovers its mass
relative to the density bound. -/
theorem tableFiberExcess_mass {I : Type*} {b : ℕ} (δ : ℝ)
    (R : Finset (I → BitString b)) (J : Finset I) (values : I → BitString b)
    (hR : R.Nonempty) (hJ : (densityFiber R J values).Nonempty) :
    (2 : ℝ) ^ tableFiberExcess δ R J values * ((densityFiber R J values).card : ℝ) =
      (2 : ℝ) ^ (-δ * (b : ℝ) * (J.card : ℝ)) * R.card := by
  have hR' : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have hJ' : (0 : ℝ) < (densityFiber R J values).card := by exact_mod_cast hJ.card_pos
  unfold tableFiberExcess
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  exact div_mul_cancel₀ _ hJ'.ne'

/-- Density makes every positive fiber's excess entropy nonnegative. -/
theorem tableFiberExcess_nonneg {I : Type*} {b : ℕ} {δ : ℝ} {F J : Finset I}
    {R : Finset (I → BitString b)} (hR : denseOnTables δ F R) (hJF : J ⊆ F)
    (values : I → BitString b) (hJ : (densityFiber R J values).Nonempty) :
    0 ≤ tableFiberExcess δ R J values := by
  have hJ' : (0 : ℝ) < (densityFiber R J values).card := by exact_mod_cast hJ.card_pos
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  exact (le_div_iff₀ hJ').2 (by simpa using hR J hJF values)

/-- Restricting the oracle answers and the disjoint marginal-value
fiber in either order keeps exactly the same tables. -/
private theorem NOPE.query_restriction_densityFiber_comm {N T b : ℕ} (task : NOPE N T b)
    (situation : Bool) (I J : Finset (Fin N)) (active values : task.SideTable)
    (R : Finset task.SideTable) (answers : Fin N → Bool) :
    densityFiber (task.restrictQueriedValues situation I active answers R) J values =
      task.restrictQueriedValues situation I active answers (densityFiber R J values) := by
  ext y
  simp only [restrictQueriedValues, Finset.mem_filter, mem_densityFiber]
  constructor <;> rintro ⟨⟨hy, hp⟩, hq⟩ <;> exact ⟨⟨hy, hq⟩, hp⟩

/-- The non-biasing tests of E.22 in the query-register convention.
The unconditioned test covers the empty conditioning set. The other
tests use the precise excess entropy of the inactive table fiber. -/
structure NOPE.HasSmallQueryParities {N T b : ℕ} (task : NOPE N T b)
    (situation : Bool) (F : Finset (Fin N)) (active : task.SideTable)
    (R : Finset task.SideTable) (hR : R.Nonempty) (δ ε : ℝ) : Prop where
  unconditioned : ∀ I ⊆ F, ∀ mask : BitString I.card, mask ≠ (fun _ => false) →
    bitBias (task.queryAnswerLaw situation I active R hR) (fun y => innerProductNoise y mask) ≤
      (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ paritySupportSize mask
  conditioned : ∀ I ⊆ F, ∀ J ⊆ F \ I, J.Nonempty → ∀ values : task.SideTable,
    ∀ hJ : (densityFiber R J values).Nonempty, ∀ mask : BitString I.card, mask ≠ (fun _ => false) →
      (ε * b * J.card + tableFiberExcess δ R J values - 2) / Real.logb 2 N ≤
        (paritySupportSize mask : ℝ) →
      bitBias (task.queryAnswerLaw situation I active (densityFiber R J values) hJ)
        (fun y => innerProductNoise y mask) ≤
          (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ paritySupportSize mask

/-- The retained inactive support of a non-biasing active table has
the lower answer mass and the residual density in E.21–E.22. The
same supports and answers are used by the simulator's query filter. -/
theorem NOPE.queried_density_of_small_parities {N T b : ℕ} (task : NOPE N T b)
    (situation : Bool) (F I : Finset (Fin N)) (hIF : I ⊆ F)
    (active : task.SideTable) (R : Finset task.SideTable) (hR : R.Nonempty)
    (answers : Fin N → Bool) {δ ε : ℝ} (hN : 2 ≤ N) (hε : 4 < ε * b)
    (hdense : denseOnTables δ F R) (hsmall : task.HasSmallQueryParities situation F active R hR δ ε) :
    let out := task.restrictQueriedValues situation I active answers R
    (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ≤ out.card ∧
      out.Nonempty ∧ denseOnTables (δ - ε) (F \ I) out := by
  let out := task.restrictQueriedValues situation I active answers R
  have hret : (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ≤ out.card :=
    task.queried_retention_of_parities situation I active R hR answers (hsmall.unconditioned I hIF)
  have hRpos : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have hout : (0 : ℝ) < out.card := (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hRpos).trans_le hret
  refine ⟨hret, Finset.card_pos.mp (by exact_mod_cast hout), ?_⟩
  intro J hJ values
  by_cases hJne : J.Nonempty
  · let fiber := densityFiber R J values
    have hc : densityFiber out J values = task.restrictQueriedValues situation I active answers fiber :=
      task.query_restriction_densityFiber_comm situation I J active values R answers
    by_cases hf : fiber.Nonempty
    · let e := tableFiberExcess δ R J values
      let a := ε * (b : ℝ) * (J.card : ℝ) + e
      have hJF : J ⊆ F := fun j hj => (Finset.mem_sdiff.mp (hJ hj)).1
      have he0 : 0 ≤ e := tableFiberExcess_nonneg hdense hJF values hf
      have hJ₁ : (1 : ℝ) ≤ J.card := by exact_mod_cast hJne.card_pos
      have ha : 2 < a := by
        dsimp only [a]
        have h := mul_le_mul_of_nonneg_left hJ₁ (show 0 ≤ ε * (b : ℝ) by linarith)
        nlinarith only [he0, hε, h]
      have hIN : I.card ≤ N := by simpa using (Finset.card_le_univ (s := I))
      have hcut : 0 < (a - 2) / Real.logb 2 N :=
        div_pos (sub_pos.mpr ha) (Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega)))
      have hpar (mask : BitString I.card) (hdeg : (a - 2) / Real.logb 2 N ≤ (paritySupportSize mask : ℝ)) :
          bitBias (task.queryAnswerLaw situation I active fiber hf) (fun y => innerProductNoise y mask) ≤
            (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ paritySupportSize mask := by
        have hnonzero : mask ≠ (fun _ => false) := by
          intro hz
          subst mask
          simp [paritySupportSize] at hdeg
          exact (not_lt_of_ge hdeg) hcut
        exact hsmall.conditioned I hIF J hJ hJne values hf mask hnonzero hdeg
      have hbound := query_atom_le_of_tail hN hIN ha (task.queryAnswerLaw situation I active fiber hf)
        (targetQueryRecord task I answers) hpar
      rw [task.queryAnswerLaw_prob situation I active fiber hf answers] at hbound
      have hfpos : (0 : ℝ) < fiber.card := by exact_mod_cast hf.card_pos
      have hs := (div_le_iff₀ hfpos).1 hbound
      have he : (2 : ℝ) ^ e * (fiber.card : ℝ) =
          (2 : ℝ) ^ (-δ * (b : ℝ) * (J.card : ℝ)) * R.card :=
        tableFiberExcess_mass δ R J values hR hf
      have hpow :
          (2 : ℝ) ^ (a - (I.card : ℝ) - 1) * fiber.card =
            (2 : ℝ) ^ (-(δ - ε) * (b : ℝ) * (J.card : ℝ)) *
            ((2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card) := by
        have hexp : a - (I.card : ℝ) - 1 =
            (ε * (b : ℝ) * J.card + (-(I.card : ℝ) - 1)) + e := by dsimp only [a]; ring
        rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_assoc, he,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [show -(δ - ε) * (b : ℝ) * J.card =
          ε * (b : ℝ) * J.card + -δ * (b : ℝ) * J.card by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [hc]
      exact (hs.trans_eq hpow).trans (mul_le_mul_of_nonneg_left hret (by positivity))
    · rw [hc, Finset.not_nonempty_iff_eq_empty.mp hf]
      simp only [restrictQueriedValues, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      positivity
  · have hJ0 := Finset.not_nonempty_iff_eq_empty.mp hJne
    simp [hJ0, densityFiber]

end
end
end QuantumMachineLearning.Papers.MassiveData26
