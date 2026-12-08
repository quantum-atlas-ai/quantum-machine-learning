module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.CertificateSelection
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.EnvelopeTail
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Same-sample ensemble of empirical envelope certificates

A certificate may combine a uniform approximation remainder with an input-dependent
envelope. Both this envelope and the loss cover are fixed before sampling.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

set_option maxHeartbeats 800000 in
/-- A finite net and a predeclared envelope give a risk penalty of three empirical envelope means plus `8r/N`.
The family can be selected on the observed sample, with the sum of the prespecified
budgets bounding the total failure probability. -/
public theorem uniform_envelope_certificate_gap {X : Type} [Fintype X] [DecidableEq X]
    {n : ℕ} {ι : Type*} {H : ι → Type*} (p : FinDist X) (size : ι → ℕ)
    (loss : (c : ι) → H c → X → ℝ) (center : (c : ι) → Fin (size c) → X → ℝ)
    (envelope : ι → X → ℝ) (ε t r budget : ι → ℝ) (hn : 0 < n)
    (ht : ∀ c, 0 < t c) (hr : ∀ c, 0 ≤ r c)
    (hb : ∀ c, 0 ≤ budget c) (hs : Summable budget)
    (hcost : ∀ c, (size c : ℝ) * Real.exp (-2 * (n : ℝ) * (t c) ^ 2) +
      Real.exp (-r c) ≤ budget c)
    (hcenter : ∀ c j x, center c j x ∈ Set.Icc 0 1)
    (he : ∀ c x, envelope c x ∈ Set.Icc 0 1)
    (hcover : ∀ c (h : H c), ∃ j, ∀ x, |loss c h x - center c j x| ≤ ε c + envelope c x) :
    p.probEvent (fun s : Fin n → X => ∃ c h,
      2 * ε c + 3 * FinDist.avg (envelope c) s + 8 * r c / (n : ℝ) + t c ≤
        riskGap p (loss c h) s) ≤ ∑' c, budget c := by
  classical
  refine probEvent_exists_le_tsum p (fun c s => ∃ h : H c,
    2 * ε c + 3 * FinDist.avg (envelope c) s + 8 * r c / (n : ℝ) + t c ≤
      riskGap p (loss c h) s) budget hb hs ?_
  intro c
  let E (s : Fin n → X) := 2 * FinDist.avg (envelope c) s + 8 * r c / (n : ℝ) ≤
    p.expect (envelope c)
  let F (s : Fin n → X) := ∃ j, t c ≤ riskGap p (center c j) s
  have hE := empiricalEnvelope_tail p (envelope c) hn (he c) (r c) (hr c)
  have hF : p.probEvent F ≤ (size c : ℝ) * Real.exp (-2 * (n : ℝ) * (t c) ^ 2) := by
    simpa [F] using uniform_finite_cover_gap p (center c) (center c) 0 (t c) hn
      (ht c) (hcenter c) (fun j => ⟨j, fun x => by simp⟩)
  let G (b : Fin 2) (s : Fin n → X) := if b = 0 then F s else E s
  have h_inclusion (s : Fin n → X)
      (h : ∃ j : H c, 2 * ε c + 3 * FinDist.avg (envelope c) s + 8 * r c / (n : ℝ) + t c ≤
        riskGap p (loss c j) s) : ∃ b, G b s := by
    by_cases hes : E s
    · exact ⟨1, by simpa [G] using hes⟩
    obtain ⟨j, hj⟩ := h
    obtain ⟨k, hk⟩ := hcover c j
    have hcompar := riskGap_le_comparator p (loss c j) (center c k) s
      (fun x => ε c + envelope c x) hk
    have hexpect : p.expect (fun x => ε c + envelope c x) = ε c + p.expect (envelope c) := by
      unfold FinDist.expect
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    have havg : FinDist.avg (fun x => ε c + envelope c x) s =
        ε c + FinDist.avg (envelope c) s := by
      simp only [FinDist.avg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, add_div]
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    rw [hexpect, havg] at hcompar
    have hf : F s := ⟨k, by dsimp [E] at hes; linarith⟩
    exact ⟨0, by simpa [G] using hf⟩
  calc
    _ ≤ p.probEvent (fun s => ∃ b, G b s) := probability_mono p _ _ h_inclusion
    _ ≤ ∑ b, p.probEvent (G b) := FinDist.union_bound p G
    _ = p.probEvent F + p.probEvent E := by simp [Fin.sum_univ_two, G]
    _ ≤ _ := (add_le_add hF hE).trans (hcost c)

/-- Split each predeclared probability budget evenly between its net and its envelope.
This gives the explicit logarithmic and square-root penalties for a data-selected certificate. -/
public theorem uniform_log_envelope_certificate_gap {X : Type} [Fintype X] [DecidableEq X]
    {n : ℕ} {ι : Type*} {H : ι → Type*} (p : FinDist X) (size : ι → ℕ)
    (loss : (c : ι) → H c → X → ℝ) (center : (c : ι) → Fin (size c) → X → ℝ)
    (envelope : ι → X → ℝ) (ε budget : ι → ℝ) (hn : 0 < n)
    (hsize : ∀ c, 0 < size c) (hb : ∀ c, 0 < budget c ∧ budget c ≤ 1) (hs : Summable budget)
    (hcenter : ∀ c j x, center c j x ∈ Set.Icc 0 1)
    (he : ∀ c x, envelope c x ∈ Set.Icc 0 1)
    (hcover : ∀ c (h : H c), ∃ j, ∀ x, |loss c h x - center c j x| ≤ ε c + envelope c x) :
    let r := fun c => Real.log (2 / budget c)
    let t := fun c => Real.sqrt ((Real.log (size c : ℝ) + r c) / (2 * (n : ℝ)))
    p.probEvent (fun s : Fin n → X => ∃ c h,
      2 * ε c + 3 * FinDist.avg (envelope c) s + 8 * r c / (n : ℝ) + t c ≤
        riskGap p (loss c h) s) ≤ ∑' c, budget c := by
  let r (c : ι) := Real.log (2 / budget c)
  let t (c : ι) := Real.sqrt ((Real.log (size c : ℝ) + r c) / (2 * (n : ℝ)))
  have hr (c : ι) : 0 < r c :=
    Real.log_pos ((lt_div_iff₀ (hb c).1).mpr (by linarith [(hb c).2]))
  have htotal (c : ι) : 0 < Real.log (size c : ℝ) + r c := by
    have hc : (1 : ℝ) ≤ (size c : ℝ) := by exact_mod_cast hsize c
    exact add_pos_of_nonneg_of_pos (Real.log_nonneg hc) (hr c)
  have ht (c : ι) : 0 < t c := Real.sqrt_pos_of_pos (div_pos (htotal c) (by positivity))
  refine uniform_envelope_certificate_gap p size loss center envelope ε t r budget hn ht
    (fun c => (hr c).le) (fun c => (hb c).1.le) hs ?_ hcenter he hcover
  intro c
  have hsiz : 0 < (size c : ℝ) := Nat.cast_pos.mpr (hsize c)
  have hen : Real.exp (-r c) = budget c / 2 := by
    rw [show r c = Real.log (2 / budget c) from rfl, Real.exp_neg,
      Real.exp_log (div_pos (by norm_num) (hb c).1)]
    exact inv_div _ _
  have hscale : -2 * (n : ℝ) * (t c) ^ 2 = -(Real.log (size c : ℝ) + r c) := by
    rw [show (t c) ^ 2 = (Real.log (size c : ℝ) + r c) / (2 * (n : ℝ)) from
      Real.sq_sqrt (div_nonneg (htotal c).le (by positivity))]
    field_simp
  rw [hscale, neg_add, Real.exp_add, Real.exp_neg (Real.log (size c : ℝ)),
    Real.exp_log hsiz, hen, ← mul_assoc, mul_inv_cancel₀ hsiz.ne', one_mul]
  linarith

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
