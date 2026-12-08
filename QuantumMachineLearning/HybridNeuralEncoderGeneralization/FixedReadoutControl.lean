module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ControlledFourier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Quantitative gain of the control encoder with fixed gates and readout

All controls have the same encoded displacement for the lower-bound subfamily.
The target, the controlled gates and the Pauli-Z readout are held fixed.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The negative cosine has slope at least one half on the positive-margin operating band. -/
private theorem cosineSecant {a b : ℝ} (ha : Real.pi / 6 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) : (b - a) / 2 ≤ Real.cos a - Real.cos b := by
  let f := fun t : ℝ => Real.cos t + t / 2
  let g : ℝ → ℝ := fun t => t / 2
  have heq : Real.cos + g = f := by
    funext t
    simp only [Pi.add_apply, g, f]
  have hderiv (t : ℝ) : HasDerivAt f (-Real.sin t + 1 / 2) t := by
    have hg : HasDerivAt g (1 / 2) t := (hasDerivAt_id t).div_const 2
    rw [← heq]
    exact (Real.hasDerivAt_cos t).add hg
  have hanti : AntitoneOn f (Set.Icc (Real.pi / 6) (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
    intro t ht
    have hmem : t ∈ Set.Icc (Real.pi / 6) (Real.pi / 2) := interior_subset ht
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ Real.pi / 6 by linarith [Real.pi_pos]) hmem.2 hmem.1
    rw [Real.sin_pi_div_six] at hs
    rw [(hderiv t).deriv]
    linarith
  have h := hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  change Real.cos b + b / 2 ≤ Real.cos a + a / 2 at h
  linarith

/-- Orient the shared encoder direction according to the sign of its control gate. -/
@[expose] public noncomputable def orientedControlAngle (t g : ℝ) : ℝ :=
  Real.pi / 4 + if 0 ≤ g then t else -t

/-- The score of the sign-aligned encoder subfamily with all gate angles fixed. -/
@[expose] public noncomputable def orientedControlReadout (gates : List ℝ) (t : ℝ) : ℝ :=
  controlledPauliZ (Real.pi / 4) (gates.map fun g => (orientedControlAngle t g, g))

/-- A signed control list changes the operating band by at most the sum of the
absolute gate angles. The cosine secant is preserved by the Born average. -/
private theorem signedTargetSecant (gates : List ℝ) (angle : ℝ → ℝ) {a b : ℝ}
    (ha : Real.pi / 6 ≤ a - (gates.map abs).sum) (hab : a ≤ b)
    (hb : b + (gates.map abs).sum ≤ Real.pi / 2) :
    (b - a) / 2 ≤ controlledPauliZ a (gates.map fun g => (angle g, g)) -
      controlledPauliZ b (gates.map fun g => (angle g, g)) := by
  induction gates generalizing a b with
  | nil =>
    simp only [List.map_nil, controlledPauliZ_nil]
    rw [← Real.cos_two_mul', ← Real.cos_two_mul']
    have ha' : 2 * (a / 2) = a := by ring
    have hb' : 2 * (b / 2) = b := by ring
    rw [ha', hb']
    exact cosineSecant (by simpa using ha) hab (by simpa using hb)
  | cons gate rest ih =>
    simp only [List.map_cons, List.sum_cons] at ha hb
    have h₁ := ih (by linarith [abs_nonneg gate]) hab (by linarith [abs_nonneg gate])
    have h₂ := ih (a := a + gate) (b := b + gate)
      (by linarith [neg_abs_le gate]) (by linarith) (by linarith [le_abs_self gate])
    have hu := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (Real.cos (angle gate / 2)))
    have hv := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Real.sin (angle gate / 2)))
    simp only [List.map_cons, controlledPauliZ_cons]
    nlinarith [Real.sin_sq_add_cos_sq (angle gate / 2)]

/-- The Born probability increases with slope at least one quarter in the
encoder angle on the operating band. -/
private theorem bornAngleSecant {z₀ z₁ : ℝ} (hlo : Real.pi / 6 ≤ z₀)
    (horder : z₀ ≤ z₁) (hhi : z₁ ≤ Real.pi / 2) :
    (z₁ - z₀) / 4 ≤ Real.sin (z₁ / 2) ^ 2 - Real.sin (z₀ / 2) ^ 2 := by
  have hc (z : ℝ) : Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
    conv_lhs => rw [show z = 2 * (z / 2) by ring, Real.cos_two_mul_eq_one_sub]
  have h := cosineSecant hlo horder hhi
  rw [hc z₀, hc z₁] at h
  linarith

/-- The aligned encoder retains the total absolute coupling even when gates
rotate in opposite directions. -/
public theorem orientedControlReadout_secant (gates : List ℝ)
    (hbudget : (gates.map abs).sum ≤ 1 / 4) {t₀ t₁ : ℝ}
    (hlo : -(1 / 12) ≤ t₀) (horder : t₀ ≤ t₁) (hhi : t₁ ≤ 1 / 12) :
    (t₁ - t₀) * (gates.map abs).sum / 8 ≤
      orientedControlReadout gates t₀ - orientedControlReadout gates t₁ := by
  let angle₀ := orientedControlAngle t₀
  let angle₁ := orientedControlAngle t₁
  have hπ := Real.pi_gt_three
  change (t₁ - t₀) * (gates.map abs).sum / 8 ≤
    controlledPauliZ (Real.pi / 4) (gates.map fun g => (angle₀ g, g)) -
      controlledPauliZ (Real.pi / 4) (gates.map fun g => (angle₁ g, g))
  suffices h : ∀ a : ℝ, Real.pi / 6 ≤ a - (gates.map abs).sum →
      a + (gates.map abs).sum ≤ Real.pi / 2 →
      (t₁ - t₀) * (gates.map abs).sum / 8 ≤
        controlledPauliZ a (gates.map fun g => (angle₀ g, g)) -
          controlledPauliZ a (gates.map fun g => (angle₁ g, g)) by
    exact h (Real.pi / 4) (by linarith) (by linarith)
  clear hbudget
  induction gates with
  | nil => simp
  | cons gate rest ih =>
    intro a ha hb
    simp only [List.map_cons, List.sum_cons] at ha hb
    let total := (rest.map abs).sum
    let q₀ := controlledPauliZ a (rest.map fun g => (angle₀ g, g))
    let q₁ := controlledPauliZ a (rest.map fun g => (angle₁ g, g))
    let v₀ := controlledPauliZ (a + gate) (rest.map fun g => (angle₀ g, g))
    let v₁ := controlledPauliZ (a + gate) (rest.map fun g => (angle₁ g, g))
    let p := Real.sin (angle₀ gate / 2) ^ 2
    let q := Real.sin (angle₁ gate / 2) ^ 2
    let d := (t₁ - t₀) / 4
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hp₀ : 0 ≤ p := sq_nonneg _
    have hc₀ : Real.cos (angle₀ gate / 2) ^ 2 = 1 - p := by
      dsimp [p]
      linarith [Real.sin_sq_add_cos_sq (angle₀ gate / 2)]
    have hc₁ : Real.cos (angle₁ gate / 2) ^ 2 = 1 - q := by
      dsimp [q]
      linarith [Real.sin_sq_add_cos_sq (angle₁ gate / 2)]
    have hp₁ : 0 ≤ 1 - p := by rw [← hc₀]; positivity
    have h₁ : (t₁ - t₀) * total / 8 ≤ q₀ - q₁ :=
      ih a (by linarith [abs_nonneg gate]) (by linarith [abs_nonneg gate])
    have h₂ : (t₁ - t₀) * total / 8 ≤ v₀ - v₁ :=
      ih (a + gate) (by linarith [neg_abs_le gate]) (by linarith [le_abs_self gate])
    have h₃ : (t₁ - t₀) * |gate| / 8 ≤ (q - p) * (q₁ - v₁) := by
      by_cases hgate : 0 ≤ gate
      · have hprob : d ≤ q - p := by
          have h := bornAngleSecant (z₀ := Real.pi / 4 + t₀)
            (z₁ := Real.pi / 4 + t₁) (by linarith) (by linarith) (by linarith)
          dsimp [angle₀, angle₁, p, q, d, orientedControlAngle]
          simp only [ite_eq_left hgate]
          linarith
        have hs : gate / 2 ≤ q₁ - v₁ := by
          have h := signedTargetSecant rest angle₁ (a := a) (b := a + gate)
            (by linarith [abs_nonneg gate]) (by linarith) (by linarith [le_abs_self gate])
          dsimp [q₁, v₁]
          linarith
        have hm := mul_le_mul hprob hs (show 0 ≤ gate / 2 by positivity) (hd.trans hprob)
        rw [abs_of_nonneg hgate]
        calc
          (t₁ - t₀) * gate / 8 = d * (gate / 2) := by dsimp [d]; ring
          _ ≤ (q - p) * (q₁ - v₁) := hm
      · have hgate' : gate < 0 := lt_of_not_ge hgate
        have hprob : d ≤ p - q := by
          have h := bornAngleSecant (z₀ := Real.pi / 4 - t₁)
            (z₁ := Real.pi / 4 - t₀) (by linarith) (by linarith) (by linarith)
          dsimp [angle₀, angle₁, p, q, d, orientedControlAngle]
          simp only [ite_eq_right hgate, ← sub_eq_add_neg]
          linarith
        have hs : -gate / 2 ≤ v₁ - q₁ := by
          have h := signedTargetSecant rest angle₁ (a := a + gate) (b := a)
            (by linarith [neg_abs_le gate]) (by linarith) (by linarith [abs_nonneg gate])
          dsimp [q₁, v₁]
          linarith
        have hm := mul_le_mul hprob hs (show 0 ≤ -gate / 2 by linarith) (hd.trans hprob)
        rw [abs_of_neg hgate']
        calc
          (t₁ - t₀) * -gate / 8 = d * (-gate / 2) := by dsimp [d]; ring
          _ ≤ (p - q) * (v₁ - q₁) := hm
          _ = (q - p) * (q₁ - v₁) := by ring
    have hu := mul_le_mul_of_nonneg_left h₁ hp₁
    have hv := mul_le_mul_of_nonneg_left h₂ hp₀
    simp only [List.map_cons, List.sum_cons, controlledPauliZ_cons, hc₀, hc₁]
    change (t₁ - t₀) * (|gate| + total) / 8 ≤ (1 - p) * q₀ + p * v₀ -
      ((1 - q) * q₁ + q * v₁)
    linarith [show (t₁ - t₀) * (|gate| + total) / 8 =
      (1 - p) * ((t₁ - t₀) * total / 8) + p * ((t₁ - t₀) * total / 8) +
        (t₁ - t₀) * |gate| / 8 by ring]

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
