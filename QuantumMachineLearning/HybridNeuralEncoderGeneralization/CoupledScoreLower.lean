module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.FourierScoreComplexity
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedWalkLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Matching sample-size lower bound from the trainable affine bias

Even with the whole circuit fixed, the two allowed endpoints of the
affine bias give a lower bound for the same jointly trainable score class.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

open scoped BigOperators

/-- All members of the coupled score class are bounded by five quarters. -/
theorem abs_coupledScore_le {ι : Type*} [Fintype ι] {m : ℕ} {r Λ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : f ∈ coupledScoreClass ι m r Λ)
    (x : EuclideanSpace ℝ ι) : |f x| ≤ 5 / 4 := by
  obtain ⟨a, w, controls, slope, bias, _, _, _, _, _, hs, hb, rfl⟩ := hf
  have hs' : |slope| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hb' : |bias| ≤ 1 / 4 := abs_le.mpr hb
  unfold controlledRotationScore
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ 1 * 1 + 1 / 4 :=
      add_le_add (mul_le_mul hs' (abs_controlledPauliZ_le_one _ _) (abs_nonneg _) (by norm_num)) hb'
    _ = _ := by norm_num

/-- Zero encoder weights yield admissible constant scores, at each permitted bias. -/
theorem coupledScoreClass_mem_bias {ι : Type*} [Fintype ι] (m : ℕ) {r Λ : ℝ}
    (hr : 0 ≤ r) (hΛ : 0 ≤ Λ) (b : ℝ) (hb : b ∈ Set.Icc (-(1 / 4)) (1 / 4)) :
    (fun _ : EuclideanSpace ℝ ι =>
      controlledPauliZ (Real.pi / 4) (List.replicate m (Real.pi / 4, 0)) + b) ∈
        coupledScoreClass ι m r Λ := by
  let controls := List.replicate m ((0 : EuclideanSpace ℝ ι), (0 : ℝ))
  refine ⟨0, 0, controls, 1, b, ?_, ?_, ?_, ?_, ?_, ?_, hb, ?_⟩
  · simpa using hr
  · simpa using hr
  · simp [controls]
  · rintro c hc
    have h : c = ((0 : EuclideanSpace ℝ ι), (0 : ℝ)) := List.eq_of_mem_replicate hc
    simpa [h] using hr
  · simpa [couplingMass, controls, List.map_replicate] using hΛ
  · norm_num
  · funext x
    simp [controlledRotationScore, controls, List.map_replicate]

/-- The actual jointly trainable score class has empirical signed complexity
at least one over four times the square root of three times the sample size. -/
public theorem empiricalSignedComplexity_coupledScore_ge {ι : Type*} [Fintype ι]
    {n m : ℕ} (hn : 0 < n) {r Λ : ℝ} (hr : 0 ≤ r) (hΛ : 0 ≤ Λ)
    (x : Fin n → EuclideanSpace ℝ ι) :
    1 / (4 * Real.sqrt (3 * (n : ℝ))) ≤
      empiricalSignedComplexity (coupledScoreClass ι m r Λ) x := by
  let scores := coupledScoreClass ι m r Λ
  let q := controlledPauliZ (Real.pi / 4) (List.replicate m (Real.pi / 4, 0))
  have hpoint (σ : Fin n → Bool) :
      signedCount σ * q + 1 / 4 * |signedCount σ| ≤
        sSup ((fun f => ∑ i, fairSign (σ i) * f (x i)) '' scores) := by
    have hbounded : BddAbove ((fun f => ∑ i, fairSign (σ i) * f (x i)) '' scores) := by
      refine ⟨(n : ℝ) * (5 / 4), ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      calc
        _ ≤ ∑ _ : Fin n, (5 : ℝ) / 4 := by
          refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
          have hsign : |fairSign (σ i)| = 1 := by cases σ i <;> norm_num [fairSign]
          rw [abs_mul, hsign, one_mul]
          exact abs_coupledScore_le hf _
        _ = _ := by simp [nsmul_eq_mul]
    let b : ℝ := if 0 ≤ signedCount σ then 1 / 4 else -(1 / 4)
    have hb : b ∈ Set.Icc (-(1 / 4)) (1 / 4) := by
      by_cases h : 0 ≤ signedCount σ <;> norm_num [b, h]
    have hchosen := le_csSup hbounded (Set.mem_image_of_mem
      (fun f : EuclideanSpace ℝ ι → ℝ => ∑ i, fairSign (σ i) * f (x i))
      (coupledScoreClass_mem_bias m hr hΛ b hb))
    change (∑ i, fairSign (σ i) * (q + b)) ≤ _ at hchosen
    rw [← Finset.sum_mul, ← signedCount] at hchosen
    refine (le_of_eq ?_).trans hchosen
    by_cases h : 0 ≤ signedCount σ
    · rw [abs_of_nonneg h, show b = 1 / 4 by simp [b, h]]
      ring
    · rw [abs_of_neg (lt_of_not_ge h), show b = -(1 / 4) by simp [b, h]]
      ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean : (𝔼 σ : Fin n → Bool, (signedCount σ * q + 1 / 4 * |signedCount σ|)) =
      1 / 4 * (𝔼 σ : Fin n → Bool, |signedCount σ|) := by
    rw [Finset.expect_add_distrib, ← Finset.expect_mul, mean_signedCount, zero_mul, zero_add,
      Finset.mul_expect]
  have hlower : (1 / 4 * Real.sqrt ((n : ℝ) / 3)) / n ≤
      empiricalSignedComplexity scores x := by
    unfold empiricalSignedComplexity
    apply div_le_div_of_nonneg_right _ hn'.le
    calc
      _ ≤ 1 / 4 * (𝔼 σ : Fin n → Bool, |signedCount σ|) :=
        mul_le_mul_of_nonneg_left (mean_abs_signedCount_ge hn) (by norm_num)
      _ = _ := hmean.symm
      _ ≤ _ := Finset.expect_le_expect (fun σ _ => hpoint σ)
  have hroot : (0 : ℝ) < Real.sqrt (3 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hprod : Real.sqrt ((n : ℝ) / 3) * Real.sqrt (3 * (n : ℝ)) = n := by
    rw [← Real.sqrt_mul (show 0 ≤ (n : ℝ) / 3 by positivity),
      show (n : ℝ) / 3 * (3 * n) = (n : ℝ) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg hn'.le]
  have hscale : 1 / (4 * Real.sqrt (3 * (n : ℝ))) =
      (1 / 4 * Real.sqrt ((n : ℝ) / 3)) / n := by
    apply (div_eq_div_iff (mul_ne_zero (by norm_num) hroot.ne') hn'.ne').2
    calc
      _ = Real.sqrt ((n : ℝ) / 3) * Real.sqrt (3 * (n : ℝ)) := by rw [hprod, one_mul]
      _ = _ := by ring
  rw [hscale]
  exact hlower

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
