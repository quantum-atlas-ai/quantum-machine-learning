module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.MarginIntegration
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration of the unresolved-row Gaussian for arbitrary input laws

Fubini converts the Gaussian kernel on a possibly nonatomic population to its
margin sublevel mass. The resulting Gamma constant is the same as on a finite
population.

-/

open MeasureTheory Set
open scoped BigOperators

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Polynomial lower-margin mass bounds the integrated measurement Gaussian even
on a nonatomic input law. The price is any measurable function in the unit interval. -/
public theorem gaussian_margin_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (w g : X → ℝ) (hw : Measurable w) (hg : Measurable g)
    (hprice : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hgap : ∀ x, 0 ≤ g x)
    (C s u c : ℝ) (hs : 0 < s) (hu : 0 < u) (hc : 0 < c)
    (htail : ∀ a > 0, (∫ x, if g x ≤ a then w x else 0 ∂μ) ≤ C*a^s) :
    (∫ x, w x * Real.exp (-c*(g x/u)^2) ∂μ) ≤
      C * u^s * c^(-(s/2)) * Real.Gamma (1+s/2) := by
  let A (x : X) := c*(g x/u)^2
  let layer (x : X) (z : ℝ) := (Ioi (A x)).indicator (fun t => w x * Real.exp (-t)) z
  let env (z : ℝ) := (Ioi (0:ℝ)).indicator (fun t => Real.exp (-t)) z
  let base (z : ℝ) := Real.exp (-z) * z^(s/2)
  let factor := C * u^s * c^(-(s/2))
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hA0 (x : X) : 0 ≤ A x := mul_nonneg hc.le (sq_nonneg _)
  have henv : Integrable env := (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
  have hlm : Measurable (Function.uncurry layer) := by
    change Measurable (fun z : X × ℝ => if A z.1 < z.2 then w z.1 * Real.exp (-z.2) else 0)
    exact Measurable.ite (measurableSet_lt (hA.comp measurable_fst) measurable_snd) (by fun_prop) measurable_const
  have hn (x : X) (z : ℝ) : 0 ≤ layer x z := by
    by_cases h : A x < z
    · simpa [layer, h] using mul_nonneg (hprice x).1 (Real.exp_pos (-z)).le
    · simp [layer, h]
  have hdom (x : X) (z : ℝ) : layer x z ≤ env z := by
    by_cases h : A x < z
    · have hpos := (hA0 x).trans_lt h
      simpa [layer, env, h, hpos] using
        (mul_le_mul_of_nonneg_right (hprice x).2 (Real.exp_pos (-z)).le).trans_eq (one_mul _)
    · simp only [layer, mem_Ioi, h, not_false_eq_true, indicator_of_notMem]
      by_cases hz : 0 < z <;> simp [env, hz, (Real.exp_pos _).le]
  have hI : Integrable (Function.uncurry layer) (μ.prod volume) :=
    (henv.comp_snd μ).mono' hlm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      change ‖layer z.1 z.2‖ ≤ env z.2
      rw [Real.norm_eq_abs, abs_of_nonneg (hn z.1 z.2)]; exact hdom _ _)
  have hfactor (x : X) : (∫ z, layer x z) = w x * Real.exp (-A x) := by
    dsimp [layer]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi]
  have hγ : 0 < 1+s/2 := by linarith
  have hbase : IntegrableOn base (Ioi 0) := by
    simpa only [base, show 1+s/2-1=s/2 by ring] using Real.GammaIntegral_convergent hγ
  have hJ : Integrable ((Ioi (0:ℝ)).indicator (fun z => factor*base z)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (hbase.const_mul factor)
  have hpoint (z : ℝ) : (∫ x, layer x z ∂μ) ≤ (Ioi (0:ℝ)).indicator (fun z => factor*base z) z := by
    by_cases hz : 0 < z
    · let a := u*Real.sqrt (z/c)
      have ha : 0 < a := mul_pos hu (Real.sqrt_pos_of_pos (div_pos hz hc))
      have hsub (x : X) (hx : A x < z) : g x ≤ a := by
        have hsq : (g x/u)^2 ≤ (Real.sqrt (z/c))^2 := by
          rw [Real.sq_sqrt (by positivity)]
          exact (le_div_iff₀ hc).mpr (by dsimp [A] at hx; linarith)
        have h := (sq_le_sq₀ (div_nonneg (hgap x) hu.le) (Real.sqrt_nonneg _)).mp hsq
        simpa [a, mul_comm] using (div_le_iff₀ hu).mp h
      let W (x : X) := if g x ≤ a then w x else 0
      have hW : Integrable W μ := by
        apply (integrable_const (1:ℝ)).mono'
        · exact (Measurable.ite (measurableSet_le hg measurable_const) hw measurable_const).aestronglyMeasurable
        · apply Filter.Eventually.of_forall
          intro x
          by_cases h : g x ≤ a <;> simp [W, h, abs_of_nonneg (hprice x).1, (hprice x).2]
      rw [indicator_of_mem (show z ∈ Ioi (0:ℝ) from hz)]
      calc
        _ ≤ ∫ x, W x * Real.exp (-z) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => hn x z)) (hW.mul_const _) _
          apply Filter.Eventually.of_forall
          intro x
          by_cases h : A x < z
          · simp [layer, h, W, hsub x h]
          · simp [layer, h, W]
            split <;> first | positivity | exact mul_nonneg (hprice x).1 (Real.exp_pos _).le
        _ ≤ (C*a^s)*Real.exp (-z) := by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (htail a ha) (Real.exp_pos _).le
        _ = factor*base z := by
          dsimp [a, factor, base]
          rw [Real.mul_rpow hu.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by positivity), show 1/2*s=s/2 by ring, Real.div_rpow hz.le hc.le,
            Real.rpow_neg hc.le]
          ring
    · have h (x : X) : ¬ A x < z := not_lt_of_ge ((le_of_not_gt hz).trans (hA0 x))
      simp [layer, h, hz]
  calc
    _ = ∫ x, ∫ z, layer x z ∂volume ∂μ := by simp only [hfactor, A, neg_mul]
    _ = ∫ z, ∫ x, layer x z ∂μ ∂volume := integral_integral_swap hI
    _ ≤ _ := (integral_mono hI.integral_prod_right hJ hpoint).trans_eq (by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul, Real.Gamma_eq_integral hγ]
      simp only [factor, base, show 1+s/2-1=s/2 by ring])

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
