module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationDangerousRows
import Mathlib.Tactic.Linarith

/-!

# Biasing rows in the native coordinate form of E.22

The paper ranges over the set of selected coordinates, so each parity
has only one support to count in the union bound. This module connects
that form of (437) to the Fourier masks on actual query-answer laws.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe_expect)
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The original table coordinates selected by a Fourier mask on an
enumerated query register. -/
def queryMaskSupport {I : Type*} (Q : Finset I) (mask : BitString Q.card) : Finset I :=
  (Finset.univ.filter fun i => mask i).map
    ((queryEnumeration Q).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)

/-- Every selected coordinate belongs to the original query set. -/
theorem queryMaskSupport_subset {I : Type*} (Q : Finset I) (mask : BitString Q.card) :
    queryMaskSupport Q mask ⊆ Q := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact (queryEnumeration Q j).property

/-- Enumeration preserves the number of selected coordinates. -/
theorem queryMaskSupport_card {I : Type*} (Q : Finset I) (mask : BitString Q.card) :
    (queryMaskSupport Q mask).card = paritySupportSize mask := by
  unfold queryMaskSupport paritySupportSize
  exact Finset.card_map _

/-- A nonzero Fourier mask selects a nonempty coordinate set. -/
theorem queryMaskSupport_nonempty {I : Type*} (Q : Finset I) (mask : BitString Q.card)
    (hmask : mask ≠ (fun _ => false)) : (queryMaskSupport Q mask).Nonempty := by
  by_contra h
  have hz : queryMaskSupport Q mask = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  apply hmask
  funext i
  cases hi : mask i with
  | false => rfl
  | true =>
    have hmem : (queryEnumeration Q i).val ∈ queryMaskSupport Q mask :=
      Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    simp only [hz, Finset.notMem_empty] at hmem

namespace NOPE

variable {N T b : ℕ} (task : NOPE N T b)

/-- The Fourier sign of a masked answer is the sign of the parity
over its selected original coordinates. -/
theorem query_mask_sign_eq (situation : Bool) (I : Finset (Fin N))
    (mask : BitString I.card) (active inactive : task.SideTable) :
    xorBitSign (innerProductNoise (task.queryRecord situation I active inactive) mask) =
      xorBitSign (xorRecord (task.queryRecord situation (queryMaskSupport I mask) active inactive)) := by
  let g (i : Fin N) := if situation then task.encoding (inactive i) (active i)
    else task.encoding (active i) (inactive i)
  let S := queryMaskSupport I mask
  have he : (∏ i : Fin S.card, xorBitSign (task.queryRecord situation S active inactive i)) =
      ∏ j ∈ S, xorBitSign (g j) := by
    calc
      _ = ∏ j : S, xorBitSign (g j.val) :=
        Fintype.prod_equiv (queryEnumeration S) _ _ (fun _ => rfl)
      _ = _ := Finset.prod_coe_sort S (fun j => xorBitSign (g j))
  rw [xorBitSign_record, he]
  change xorBitSign (innerProductNoise (task.queryRecord situation I active inactive) mask) =
    ∏ j ∈ queryMaskSupport I mask, xorBitSign (g j)
  unfold queryMaskSupport
  rw [Finset.prod_map, Finset.prod_filter]
  simp only [xorBitSign, sign_innerProductNoise, walshKernel]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change (if task.queryRecord situation I active inactive i && mask i then (-1 : ℝ) else 1) =
    (if mask i then xorBitSign (g (queryEnumeration I i).val) else 1)
  cases mask i <;> simp [queryRecord, g, xorBitSign]

/-- The output-law parity bias is the bias of the native parity
on the sampled inactive full table. -/
theorem query_mask_bias_eq (situation : Bool) (I : Finset (Fin N))
    (mask : BitString I.card) (active : task.SideTable) (R : Finset task.SideTable) (hR : R.Nonempty) :
    bitBias (task.queryAnswerLaw situation I active R hR) (fun y => innerProductNoise y mask) =
      bitBias (uniformOnSupport R hR)
        (fun y => xorRecord (task.queryRecord situation (queryMaskSupport I mask) active y)) := by
  unfold bitBias queryAnswerLaw
  rw [observe_expect]
  simp only [task.query_mask_sign_eq situation I mask active]

/-- The negation of (437) in terms of the original coordinate
sets, including an empty conditioning set. The conditional laws
use the full-table support of the inactive side. -/
def NonbiasingTable (situation : Bool) (F : Finset (Fin N))
    (active : task.SideTable) (R : Finset task.SideTable) (δ ε : ℝ) : Prop :=
  ∀ S ⊆ F, S.Nonempty → ∀ J ⊆ F \ S, ∀ values : task.SideTable,
    ∀ hJ : (densityFiber R J values).Nonempty,
      (ε * b * J.card + tableFiberExcess δ R J values - 2) / Real.logb 2 N ≤ (S.card : ℝ) →
      bitBias (uniformOnSupport (densityFiber R J values) hJ)
        (fun y => xorRecord (task.queryRecord situation S active y)) ≤
          (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card

/-- The empty restriction does not change a table support. -/
private theorem empty_fiber (R : Finset task.SideTable) (values : task.SideTable) :
    densityFiber R ∅ values = R := by
  ext x
  simp [mem_densityFiber]

/-- The empty restriction has zero excess entropy for any nonempty
inactive support. -/
private theorem empty_excess (R : Finset task.SideTable) (hR : R.Nonempty)
    (values : task.SideTable) (δ : ℝ) : tableFiberExcess δ R ∅ values = 0 := by
  have hR0 : (R.card : ℝ) ≠ 0 := by exact_mod_cast hR.card_pos.ne'
  rw [tableFiberExcess, task.empty_fiber R values]
  simp [hR0, Real.logb_one]

/-- The source non-biasing property implies the Fourier hypotheses
for every query-answer law. The Fourier degree is exactly the number
of native selected addresses. -/
theorem small_query_parities_of_nonbiasing (hN : 2 ≤ N) (situation : Bool) (F : Finset (Fin N))
    (active : task.SideTable) (R : Finset task.SideTable) (hR : R.Nonempty) (δ ε : ℝ)
    (hn : task.NonbiasingTable situation F active R δ ε) :
    task.HasSmallQueryParities situation F active R hR δ ε := by
  have hl : 0 < Real.logb 2 N :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  constructor
  · intro I hIF mask hmask
    let S := queryMaskSupport I mask
    have hS : S ⊆ F := (queryMaskSupport_subset I mask).trans hIF
    have hSne := queryMaskSupport_nonempty I mask hmask
    have hcard : S.card = paritySupportSize mask := queryMaskSupport_card I mask
    have hzero : (densityFiber R ∅ active).Nonempty := by rwa [task.empty_fiber R active]
    have hdeg : (ε * b * (∅ : Finset (Fin N)).card +
        tableFiberExcess δ R ∅ active - 2) / Real.logb 2 N ≤ (S.card : ℝ) := by
      rw [task.empty_excess R hR active δ, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add,
        zero_sub]
      exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hl.le).trans (Nat.cast_nonneg _)
    have hsource := hn S hS hSne ∅ (Finset.empty_subset _) active hzero hdeg
    rw [task.query_mask_bias_eq situation I mask active R hR, ← hcard]
    simpa only [task.empty_fiber R active] using hsource
  · intro I hIF J hJI hJne values hJ mask hmask hdegree
    let S := queryMaskSupport I mask
    have hSI : S ⊆ I := queryMaskSupport_subset I mask
    have hcard : S.card = paritySupportSize mask := queryMaskSupport_card I mask
    have hSne := queryMaskSupport_nonempty I mask hmask
    have hJS : J ⊆ F \ S := by
      intro j hj
      obtain ⟨hF, hI⟩ := Finset.mem_sdiff.mp (hJI hj)
      exact Finset.mem_sdiff.mpr ⟨hF, fun hS => hI (hSI hS)⟩
    rw [task.query_mask_bias_eq situation I mask active _ hJ, ← hcard]
    exact hn S (hSI.trans hIF) hSne J hJS values hJ (by rwa [hcard])

/-- A non-biasing original table satisfies both non-danger conditions
of E.21 for every query subset of the current free coordinates. -/
theorem queried_density_of_nonbiasing (hN : 2 ≤ N) (situation : Bool)
    (F I : Finset (Fin N)) (hIF : I ⊆ F) (active : task.SideTable)
    (R : Finset task.SideTable) (hR : R.Nonempty) (answers : Fin N → Bool)
    {δ ε : ℝ} (hε : 4 < ε * b) (hdense : denseOnTables δ F R)
    (hn : task.NonbiasingTable situation F active R δ ε) :
    let out := task.restrictQueriedValues situation I active answers R
    (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ≤ out.card ∧
      out.Nonempty ∧ denseOnTables (δ - ε) (F \ I) out :=
  task.queried_density_of_small_parities situation F I hIF active R hR answers hN hε hdense
    (task.small_query_parities_of_nonbiasing hN situation F active R hR δ ε hn)

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
