module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetBank
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedWalkLower

set_option autoImplicit false
set_option warningAsError true

/-!
# An attainable lower bound on the same reset-bank score

A single active write padded by any number of idle channels realizes the
saturation lower bound inside every positive width. The two scores are
evaluated by the reset recurrence, and their signed complexity is averaged
over the actual finite sign words.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two encoder rows are tied at the active write, and all idle rows vanish. -/
@[expose] public noncomputable def paddedBank (m : ℕ) (p : ℝ) (w : E) : List (ResetGate E) :=
  ⟨p, w, w⟩ :: List.replicate m ⟨0, 0, 0⟩

omit [InnerProductSpace ℝ E] in
/-- Every padded endpoint is an admissible width-(m+1) member of the class
with its exact probability budget and two row-norm constraints. -/
public theorem paddedBank_admissible (m : ℕ) {B r : ℝ} (hB : 0 ≤ B) (w : E) (hw : ‖w‖ ≤ r) :
    (paddedBank m (min 1 B) w).length = m+1 ∧
    writeBudget (paddedBank m (min 1 B) w) ≤ B ∧
    ∀ g ∈ paddedBank m (min 1 B) w,
      g.probability ∈ Set.Icc 0 1 ∧ ‖g.first‖ ≤ r ∧ ‖g.second‖ ≤ r := by
  refine ⟨by simp [paddedBank], ?_, ?_⟩
  · simp [paddedBank, writeBudget]
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact ⟨⟨le_min zero_le_one hB, min_le_left _ _⟩, hw, hw⟩
    · obtain rfl := List.eq_of_mem_replicate h
      simp [Set.mem_Icc, (norm_nonneg w).trans hw]

/-- Idle channels leave a unit target expectation intact in either order. -/
private theorem idleScore (m : ℕ) (after : Bool) (x : E) :
    resetScore after x (List.replicate m (⟨0,0,0⟩ : ResetGate E)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, resetScore, ih]

/-- The exact paired value for this family throughout the input domain. -/
public theorem paddedDifference (m : ℕ) (p : ℝ) (w x : E) :
    resetDifference (paddedBank m p w) x =
      p * (Real.cos (inner ℝ w x) - Real.cos (2 * inner ℝ w x)) := by
  simp [resetDifference, paddedBank, resetScore, idleScore, inner_add_left, two_mul]
  ring

/-- The finite sign average for a pair of scores whose values on the repeated
input are zero and s. The two functions need not be constant elsewhere. -/
public theorem repeated_pair_complexity {X : Type*} (f g : X → ℝ) (x : X)
    {s : ℝ} (hs : 0 ≤ s) (hf : f x = 0) (hg : g x = s) (n : ℕ) :
    empiricalSignedComplexity {f,g} (fun _ : Fin n => x) =
      (s/2 * (𝔼 σ : Fin n → Bool, |signedCount σ|)) / n := by
  unfold empiricalSignedComplexity
  simp_rw [Set.image_pair, csSup_pair, hf, hg, mul_zero, Finset.sum_const_zero,
    ← Finset.sum_mul]
  change (𝔼 σ : Fin n → Bool, (0 ⊔ signedCount σ * s)) / n = _
  have h (z : ℝ) : (0 ⊔ z*s) = (s/2)*z + (s/2)*|z| := by
    by_cases hz : 0 ≤ z
    · rw [sup_eq_right.mpr (mul_nonneg hz hs), abs_of_nonneg hz]
      ring
    · have hn := le_of_not_ge hz
      rw [sup_eq_left.mpr (mul_nonpos_of_nonpos_of_nonneg hn hs), abs_of_nonpos hn]
      ring
  simp_rw [h]
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, mean_signedCount, mul_zero,
    zero_add]

/-- The same width-(m+1) bank at rows zero and (π/2)x separates two real
score functions on every repeated unit input and reaches the saturation rate. -/
public theorem reset_repeated_lower (m : ℕ) {B : ℝ} (hB : 0 ≤ B) (x : E) (hx : ‖x‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    ((min 1 B / 2) * Real.sqrt ((n : ℝ)/3)) / n ≤
      empiricalSignedComplexity
        {resetDifference (paddedBank m (min 1 B) (0 : E)),
         resetDifference (paddedBank m (min 1 B) ((Real.pi/2) • x))}
        (fun _ : Fin n => x) := by
  have hs := le_min (by norm_num : (0 : ℝ) ≤ 1) hB
  have hphase : inner ℝ ((Real.pi/2) • x) x = Real.pi/2 := by
    simp [real_inner_smul_left, hx]
  have hf : resetDifference (paddedBank m (min 1 B) (0 : E)) x = 0 := by
    simp [paddedDifference]
  have hg : resetDifference (paddedBank m (min 1 B) ((Real.pi/2) • x)) x = min 1 B := by
    rw [paddedDifference, hphase, show 2*(Real.pi/2) = Real.pi by ring]
    simp
  rw [repeated_pair_complexity _ _ _ hs hf hg n]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mean_abs_signedCount_ge hn) (by positivity)) (by positivity)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
