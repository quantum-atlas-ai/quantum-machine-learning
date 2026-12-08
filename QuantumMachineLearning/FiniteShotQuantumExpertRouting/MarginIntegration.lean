module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the margin tail against one finite population

The mass can be the population mass itself or the population mass times the
loss of choosing the wrong expert. The estimate has the Gamma constant of the
research draft and uses the sublevel profile of that very mass.

-/

open scoped BigOperators Classical
open MeasureTheory Set

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The mass of a closed sublevel set of the margin. -/
@[expose] public noncomputable def marginMass {X : Type*} [Fintype X]
    (w g : X → ℝ) (a : ℝ) : ℝ := ∑ x, if g x ≤ a then w x else 0

/-- Converting an exponential layer to a margin sublevel raises the scale
to the given power. -/
private theorem layerRadius_rpow (u c z s : ℝ) (hu : 0 < u) (hc : 0 < c) (hz : 0 < z) :
    (u * Real.sqrt (z / c)) ^ s = (u ^ s * c ^ (-(s / 2))) * z ^ (s / 2) := by
  rw [Real.mul_rpow hu.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * s = s / 2 by ring, Real.div_rpow hz.le hc.le,
    Real.rpow_neg hc.le]
  ring

/-- A polynomial bound for the lower margin tail controls the Gaussian transform,
with the exact Gamma factor. This theorem permits any finite nonnegative mass. -/
public theorem gaussian_margin_sum_le {X : Type*} [Fintype X]
    (w g : X → ℝ) (C s u c : ℝ) (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x)
    (hs : 0 < s) (hu : 0 < u) (hc : 0 < c)
    (htail : ∀ a > 0, marginMass w g a ≤ C * a ^ s) :
    (∑ x, w x * Real.exp (-c * (g x / u) ^ 2)) ≤
      C * u ^ s * c ^ (-(s / 2)) * Real.Gamma (1 + s / 2) := by
  let A (x : X) := c * (g x / u) ^ 2
  let layer (x : X) : ℝ → ℝ := (Ioi (A x)).indicator (fun z => w x * Real.exp (-z))
  let factor := C * u ^ s * c ^ (-(s / 2))
  let base (z : ℝ) := Real.exp (-z) * z ^ (s / 2)
  have hγ : 0 < 1 + s / 2 := by linarith
  have hbase : IntegrableOn base (Ioi 0) := by
    simpa only [base, show 1 + s / 2 - 1 = s / 2 by ring] using Real.GammaIntegral_convergent hγ
  have hI (x : X) : Integrable (layer x) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_neg_Ioi _).const_mul _)
  have hJ : Integrable ((Ioi (0 : ℝ)).indicator (fun z => factor * base z)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (hbase.const_mul factor)
  have hlayer (z : ℝ) : (∑ x, layer x z) ≤
      (Ioi (0 : ℝ)).indicator (fun z => factor * base z) z := by
    by_cases hz : 0 < z
    · let a := u * Real.sqrt (z / c)
      have ha : 0 < a := mul_pos hu (Real.sqrt_pos_of_pos (div_pos hz hc))
      have hsub (x : X) (hx : A x < z) : g x ≤ a := by
        have hsq : (g x / u) ^ 2 ≤ (Real.sqrt (z / c)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          exact (le_div_iff₀ hc).mpr (by dsimp [A] at hx; nlinarith)
        have hh := (sq_le_sq₀ (div_nonneg (hg x) hu.le) (Real.sqrt_nonneg _)).mp hsq
        exact (div_le_iff₀ hu).mp hh |>.trans_eq (mul_comm _ _)
      rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz)]
      calc
        _ ≤ ∑ x, (if g x ≤ a then w x else 0) * Real.exp (-z) := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : A x < z
          · simp [layer, hx, hsub x hx]
          · rw [show layer x z = 0 by simp [layer, hx]]
            exact mul_nonneg (by split <;> first | exact hw x | exact le_rfl) (Real.exp_nonneg _)
        _ ≤ (C * a ^ s) * Real.exp (-z) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (htail a ha) (Real.exp_nonneg _)
        _ = factor * base z := by
          dsimp [a, factor, base]
          rw [layerRadius_rpow u c z s hu hc hz]
          ring
    · rw [indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz)]
      have hz' (x : X) : ¬A x < z := not_lt_of_ge ((le_of_not_gt hz).trans
        (mul_nonneg hc.le (sq_nonneg _)))
      simp [layer, hz']
  have heq (x : X) : (∫ z, layer x z) = w x * Real.exp (-A x) := by
    dsimp [layer]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi]
  calc
    _ = ∫ z, ∑ x, layer x z := by
      rw [integral_finsetSum Finset.univ (fun x _ => hI x)]
      simp only [heq, A, neg_mul]
    _ ≤ ∫ z, (Ioi (0 : ℝ)).indicator (fun z => factor * base z) z :=
      integral_mono (integrable_finsetSum _ (fun x _ => hI x)) hJ hlayer
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul, Real.Gamma_eq_integral hγ]
      simp only [factor, base, show 1 + s / 2 - 1 = s / 2 by ring]

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
