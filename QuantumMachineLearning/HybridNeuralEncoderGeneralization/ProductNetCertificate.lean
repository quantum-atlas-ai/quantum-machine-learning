module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.CertificateSelection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A certificate with separately indexed encoder, slot and head centers

The comparator class contains the recombinations of the projected covers. The
count and the logarithmic concentration cost are computed from its actual
typed index, including a singleton factor for any frozen slot.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- A separate center for the encoder, every fixed slot, and the classical head. -/
public abbrev ProductNetIndex {m : ℕ} (enc : ℕ) (slot : Fin m → ℕ) (head : ℕ) :=
  Fin enc × ((i : Fin m) → Fin (slot i)) × Fin head

/-- The logarithm of the exact comparator count is the sum of the component log counts. -/
public theorem log_card_productNetIndex {m : ℕ} (enc : ℕ) (slot : Fin m → ℕ) (head : ℕ)
    (he : 0 < enc) (hs : ∀ j, 0 < slot j) (hh : 0 < head) :
    Real.log (Fintype.card (ProductNetIndex enc slot head) : ℝ) =
      Real.log (enc : ℝ) + (∑ j, Real.log (slot j : ℝ)) + Real.log (head : ℝ) := by
  have he' : 0 < (enc : ℝ) := Nat.cast_pos.mpr he
  have hh' : 0 < (head : ℝ) := Nat.cast_pos.mpr hh
  have hs' (j : Fin m) : 0 < (slot j : ℝ) := Nat.cast_pos.mpr (hs j)
  simp only [ProductNetIndex, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_prod]
  rw [Real.log_mul he'.ne' (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (hs' j).ne') hh'.ne'),
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun j _ => (hs' j).ne') hh'.ne',
    Real.log_prod (fun j _ => (hs' j).ne'), add_assoc]

/-- A predeclared certificate may select a finite product of covering centers and a
data-dependent predictor from the same training sample. Its exponent charges the
log counts of the encoder, local slots and classical head separately. -/
public theorem uniform_productNet_gap {X : Type} [Fintype X] [DecidableEq X] {ι : Type*}
    {H : ι → Type*} {m n : ℕ} (p : FinDist X)
    (enc : ι → ℕ) (slot : ι → Fin m → ℕ) (head : ι → ℕ)
    (loss : (c : ι) → H c → X → ℝ)
    (center : (c : ι) → ProductNetIndex (enc c) (slot c) (head c) → X → ℝ)
    (ε budget : ι → ℝ) (hn : 0 < n) (he : ∀ c, 0 < enc c) (hs : ∀ c j, 0 < slot c j)
    (hh : ∀ c, 0 < head c) (hb : ∀ c, 0 < budget c ∧ budget c < 1) (hsum : Summable budget)
    (hbounded : ∀ c j x, center c j x ∈ Set.Icc 0 1)
    (hcover : ∀ c (h : H c), ∃ j, ∀ x, |loss c h x - center c j x| ≤ ε c) :
    p.probEvent (fun s : Fin n → X => ∃ c h,
      2 * ε c + Real.sqrt ((Real.log (enc c : ℝ) + (∑ j, Real.log (slot c j : ℝ)) +
        Real.log (head c : ℝ) + Real.log (1 / budget c)) / (2 * (n : ℝ))) ≤
      riskGap p (loss c h) s) ≤ ∑' c, budget c := by
  let size (c : ι) := Fintype.card (ProductNetIndex (enc c) (slot c) (head c))
  let eqv (c : ι) : ProductNetIndex (enc c) (slot c) (head c) ≃ Fin (size c) :=
    Fintype.equivFin _
  let ℓ (c : ι) := Real.log (enc c : ℝ) + (∑ j, Real.log (slot c j : ℝ)) +
    Real.log (head c : ℝ) + Real.log (1 / budget c)
  let t (c : ι) := Real.sqrt (ℓ c / (2 * (n : ℝ)))
  have hℓ (c : ι) : 0 < ℓ c := by
    have h1 : 0 < Real.log (1 / budget c) :=
      Real.log_pos ((lt_div_iff₀ (hb c).1).mpr (by linarith [(hb c).2]))
    have hh' : 0 ≤ Real.log (head c : ℝ) := Real.log_nonneg (by exact_mod_cast hh c)
    have he' : 0 ≤ Real.log (enc c : ℝ) := Real.log_nonneg (by exact_mod_cast he c)
    have hs' : 0 ≤ ∑ j, Real.log (slot c j : ℝ) := Finset.sum_nonneg fun j _ =>
      Real.log_nonneg (by exact_mod_cast hs c j)
    dsimp [ℓ]
    linarith
  have hsize (c : ι) : 0 < (size c : ℝ) := by
    let idx : ProductNetIndex (enc c) (slot c) (head c) :=
      (⟨0, he c⟩, fun j => ⟨0, hs c j⟩, ⟨0, hh c⟩)
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨idx⟩)
  have hcost (c : ι) : (size c : ℝ) * Real.exp (-2 * (n : ℝ) * (t c) ^ 2) ≤ budget c := by
    have hsqt : (t c) ^ 2 = ℓ c / (2 * (n : ℝ)) :=
      Real.sq_sqrt (div_nonneg (hℓ c).le (by positivity))
    have hnorm : -2 * (n : ℝ) * (t c) ^ 2 = -ℓ c := by
      rw [hsqt]
      field_simp
    rw [hnorm]
    have hlogs : ℓ c = Real.log (size c : ℝ) + Real.log (1 / budget c) :=
      congrArg (· + Real.log (1 / budget c)) (log_card_productNetIndex _ _ _ (he c) (hs c) (hh c)).symm
    rw [hlogs, neg_add, Real.exp_add, Real.exp_neg (Real.log (size c : ℝ)),
      Real.exp_log (hsize c), Real.exp_neg (Real.log (1 / budget c)),
      Real.exp_log (one_div_pos.mpr (hb c).1), ← mul_assoc, mul_inv_cancel₀ (hsize c).ne',
      one_mul, one_div, inv_inv]
  refine uniform_certificate_cover_gap p size loss (fun c j => center c ((eqv c).symm j))
    ε t budget hn (fun c => Real.sqrt_pos_of_pos (div_pos (hℓ c) (by positivity)))
    (fun c => (hb c).1.le) hsum hcost (fun c j x => hbounded c ((eqv c).symm j) x) ?_
  intro c h
  obtain ⟨j, hj⟩ := hcover c h
  exact ⟨eqv c j, fun x => by simpa using hj x⟩

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
