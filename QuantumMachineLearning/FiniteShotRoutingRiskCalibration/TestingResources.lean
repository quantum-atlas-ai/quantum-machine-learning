module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AddressedRecord
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct requirements on calibration inputs and total measurements

A hidden address costs information even when every address is available, while
complete omission costs examples even with unlimited repeat preparations.
The sum below is evaluated on one common null calibration tree.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- When no calibration feature is in the exceptional set, both coupled worlds have
the same report. Every such realization contributes at least one binary testing failure.
The identical input law and any common randomness are kept, with no shot limit assumed. -/
public theorem missing_address_inputs {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (features : FinDist I) (seeds : FinDist S) (n : ℕ) (E : I → Prop)
    (nullLow altLow : (Fin n → I) → S → Bool)
    (hsame : ∀ z, (∀ i, ¬ E (z i)) → ∀ s, nullLow z s = altLow z s) :
    (1-(∑ x ∈ Finset.univ.filter E, features.prob x))^n ≤
      ∑ z : Fin n → I, features.probOf z *
        seeds.expect (fun s => (if nullLow z s then 0 else 1) + (if altLow z s then 1 else 0)) := by
  have hmass : (∑ i ∈ Finset.univ.filter (fun x => ¬ E x), features.prob i) =
      1 - ∑ i ∈ Finset.univ.filter E, features.prob i := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ E features.prob).trans features.sum_one
    linarith
  have hprob := FiniteLikelihood.all_samples_mass features n (fun i => ¬ E i)
  rw [hmass] at hprob
  rw [← hprob, FinDist.probEvent, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro z _
  have hz : 0 ≤ features.probOf z := Finset.prod_nonneg fun i _ => features.nonneg _
  by_cases h : ∀ i, ¬ E (z i)
  · rw [ite_eq_left h]
    have hex : seeds.expect (fun s => (if nullLow z s then (0:ℝ) else 1) + (if altLow z s then 1 else 0)) = 1 := by
      unfold FinDist.expect
      calc
        _ = ∑ s, seeds.prob s := Finset.sum_congr rfl fun s _ => by
          change seeds.prob s * ((if nullLow z s then 0 else 1) + (if altLow z s then 1 else 0)) = seeds.prob s
          rw [hsame z h s]
          cases altLow z s <;> simp
        _ = 1 := seeds.sum_one
    rw [hex, mul_one]
  · rw [ite_eq_right h]
    apply mul_nonneg hz
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (seeds.nonneg _)
    change 0 ≤ (if nullLow z s then (0:ℝ) else 1) + (if altLow z s then 1 else 0)
    split_ifs <;> norm_num

/-- A finite shot tree on the common null must pay for every address in every shell.
A shell split into h addresses has inclusion mass per address between eta and twice eta
when the research construction uses the floor; this theorem only needs its lower count. -/
public theorem addressed_shells_lower {J I : Type} [Fintype J] (count : J → ℕ)
    (address : (Σ j, Fin (count j)) ↪ I)
    (p g : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (hg : ∀ i, 0 < g i)
    (hgmax : ∀ i, g i ≤ 1/4) (G m : J → ℝ) (hG : ∀ j, 0 < G j)
    (hflat : ∀ j k, g (address ⟨j,k⟩) = G j) (η δ : ℝ) (hη : 0 < η)
    (hd : 0 < δ) (hdsmall : 4*δ ≤ 1) (hsplit : ∀ j, m j ≤ 2*η*count j)
    (t : AuditTree I)
    (halign : ∀ i ∈ Finset.univ.map address, p i = 1/2+g i)
    (ht : ∀ i ∈ Finset.univ.map address, FiniteInformationDivergence.errorSum (t.leafLaw p hp)
      (t.leafLaw (flipAt p i (g i)) (flipAt_valid p hp i (g i) (hg i) (hgmax i)))
      (fun z => !(t.lowReport z)) ≤ 2*δ) :
    (-Real.log (4*δ)/(32*η)) * (∑ j, m j / (G j)^2) ≤
      charge p (fun i => if i ∈ Finset.univ.map address then 1 else 0) t := by
  have h := sameNull_charge_lower p g hp (Finset.univ.map address) hg hgmax halign δ t ht
  rw [Finset.sum_map, Fintype.sum_sigma] at h
  simp only [hflat, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  apply le_trans _ h
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hlog : 0 ≤ -Real.log (4*δ) := neg_nonneg.mpr (Real.log_nonpos (by positivity) hdsmall)
  have hmul := mul_le_mul_of_nonneg_right (hsplit j) hlog
  have hgj := hG j
  field_simp
  nlinarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
