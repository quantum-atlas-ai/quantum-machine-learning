module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.FixedReadoutControl
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedWalkLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Sample complexity lower bound using only the control encoder

All quantum gates and the readout are held fixed. A repeated unit input
lets the sharp finite fair-sign bound witness the scale of the control
encoder's contribution.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The controls share one learned weight, oriented by each fixed gate sign. -/
@[expose] public def fixedAlignedControlClass (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gates : List ℝ) (r : ℝ) : Set (E → ℝ) :=
  { f | ∃ w : E, ‖w‖ ≤ r ∧ f = fun x => orientedControlReadout gates (inner ℝ w x) }

/-- A repeated unit input witnesses the order of the fixed-readout complexity
with no change in the quantum circuit or measured observable. -/
public theorem empiricalSignedComplexity_fixedAligned_repeated_lower (gates : List ℝ)
    (hbudget : (gates.map abs).sum ≤ 1 / 4) {r : ℝ} (hr : 0 ≤ r) (hrhi : r ≤ 1 / 12)
    {n : ℕ} (hn : 0 < n) (x : E) (hx : ‖x‖ = 1) :
    (r * (gates.map abs).sum / 8 * Real.sqrt ((n : ℝ) / 3)) / n ≤
      empiricalSignedComplexity (fixedAlignedControlClass E gates r) (fun _ : Fin n => x) := by
  let c := r * (gates.map abs).sum / 8
  let q := orientedControlReadout gates 0
  let scores := fixedAlignedControlClass E gates r
  have hc : 0 ≤ c := by
    dsimp [c]
    have hsum : 0 ≤ (gates.map abs).sum :=
      List.sum_nonneg fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        exact abs_nonneg b
    positivity
  have hminus : c ≤ orientedControlReadout gates (-r) - q := by
    simpa only [c, q, zero_sub, neg_neg] using
      orientedControlReadout_secant gates hbudget (neg_le_neg hrhi) (neg_nonpos.mpr hr) (by norm_num)
  have hplus : c ≤ q - orientedControlReadout gates r := by
    simpa only [c, q, sub_zero] using
      orientedControlReadout_secant gates hbudget (by norm_num) hr hrhi
  have hpoint (σ : Fin n → Bool) :
      signedCount σ * q + c * |signedCount σ| ≤
        sSup ((fun f : E → ℝ => ∑ i, fairSign (σ i) * f x) '' scores) := by
    have hbounded : BddAbove ((fun f : E → ℝ => ∑ i, fairSign (σ i) * f x) '' scores) := by
      refine ⟨(n : ℝ), ?_⟩
      rintro _ ⟨f, ⟨w, _, rfl⟩, rfl⟩
      calc
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
          have hsign : |fairSign (σ i)| = 1 := by cases σ i <;> norm_num [fairSign]
          rw [abs_mul, hsign, one_mul]
          exact abs_controlledPauliZ_le_one _ _
        _ = _ := by simp
    have hchoice {t : ℝ} (ht : |t| ≤ r) :
        signedCount σ * orientedControlReadout gates t ≤
          sSup ((fun f : E → ℝ => ∑ i, fairSign (σ i) * f x) '' scores) := by
      have ht' : ‖t • x‖ ≤ r := by simpa [norm_smul, hx, Real.norm_eq_abs] using ht
      have hmem : (fun y : E => orientedControlReadout gates (inner ℝ (t • x) y)) ∈ scores :=
        ⟨t • x, ht', rfl⟩
      have hchosen := le_csSup hbounded (Set.mem_image_of_mem
        (fun f : E → ℝ => ∑ i, fairSign (σ i) * f x) hmem)
      have hin : inner ℝ (t • x) x = t := by
        simp [real_inner_smul_left, hx]
      rw [hin, ← Finset.sum_mul, ← signedCount] at hchosen
      exact hchosen
    by_cases hs : 0 ≤ signedCount σ
    · rw [abs_of_nonneg hs]
      have h := mul_le_mul_of_nonneg_left (show q + c ≤ orientedControlReadout gates (-r) by linarith) hs
      exact (show signedCount σ * q + c * signedCount σ ≤
        signedCount σ * orientedControlReadout gates (-r) by linarith).trans
          (hchoice (by simp [abs_of_nonneg hr]))
    · have hs' := le_of_lt (lt_of_not_ge hs)
      rw [abs_of_neg (lt_of_not_ge hs)]
      have h := mul_le_mul_of_nonpos_left (show orientedControlReadout gates r ≤ q - c by linarith) hs'
      exact (show signedCount σ * q + c * -signedCount σ ≤
        signedCount σ * orientedControlReadout gates r by linarith).trans
          (hchoice (by simp [abs_of_nonneg hr]))
  have hmean : (𝔼 σ : Fin n → Bool, (signedCount σ * q + c * |signedCount σ|)) =
      c * (𝔼 σ : Fin n → Bool, |signedCount σ|) := by
    rw [Finset.expect_add_distrib, ← Finset.expect_mul, mean_signedCount, zero_mul, zero_add,
      Finset.mul_expect]
  unfold empiricalSignedComplexity
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ c * (𝔼 σ : Fin n → Bool, |signedCount σ|) :=
      mul_le_mul_of_nonneg_left (mean_abs_signedCount_ge hn) hc
    _ = _ := hmean.symm
    _ ≤ _ := Finset.expect_le_expect (fun σ _ => hpoint σ)

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
