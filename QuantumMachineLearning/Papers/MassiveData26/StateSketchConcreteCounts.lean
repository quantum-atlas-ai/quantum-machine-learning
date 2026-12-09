module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchArcsinOrder
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedResource

/-!

# Concrete phase-table lengths for D.25

The accuracy allocated to the inner word fixes its actual geometric order.
The fixed-point word has the length bound from the decoded ideal circuit.
These two lengths supply the hypotheses of the nested sample budget.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

/-- Reserve an inner block-encoding tolerance for each outer query. -/
def stateSketchConcreteInnerAccuracy (g ε : ℝ) : ℝ :=
  min stateSketchArcsinApproxFactor (1 / 4) * ε / (80 * g)

/-- The coefficient in the logarithmic bound on the actual inner length. -/
def stateSketchConcreteInnerCountConstant : ℝ :=
  3 + 2 * (1 + Real.log (80 * stateSketchArcsinApproxFactor /
    min stateSketchArcsinApproxFactor (1 / 4))) / (-Real.log (Real.sin 1 ^ 2))

/-- The inner accuracy is admissible for the exact phase-table construction,
and the resulting odd phase-table length has a logarithmic bound. -/
theorem stateSketch_concrete_inner_count {g ε : ℝ}
    (hg : 1 ≤ g) (hε : 0 < ε) (hεone : ε ≤ 1) :
    let η := stateSketchConcreteInnerAccuracy g ε
    0 < η ∧ η ≤ min stateSketchArcsinApproxFactor (1 / 4) ∧
      1 ≤ stateSketchConcreteInnerCountConstant ∧
      ((2 * ⌈stateSketchArcsinRealOrder η⌉₊ + 1 : ℕ) : ℝ) ≤
        stateSketchConcreteInnerCountConstant * (1 + Real.log (g / ε)) := by
  let F := stateSketchArcsinApproxFactor
  let m := min F (1 / 4)
  let k := 80 * F / m
  let rate := -Real.log (Real.sin 1 ^ 2)
  let η := stateSketchConcreteInnerAccuracy g ε
  have hF : 0 < F := by
    have hcos : 0 < Real.cos ((Real.pi / 2 + 1) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    dsimp [F, stateSketchArcsinApproxFactor]
    positivity
  have hm : 0 < m := lt_min hF (by norm_num)
  have hgpos : 0 < g := by linarith
  have hη : η = m * ε / (80 * g) := rfl
  have hηpos : 0 < η := by rw [hη]; positivity
  have hηm : η ≤ m := by
    rw [hη]
    exact (div_le_iff₀ (by positivity)).2
      (mul_le_mul_of_nonneg_left (by linarith) hm.le)
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hs1 : Real.sin 1 < 1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (x := 1) (y := Real.pi / 2) (by linarith [Real.pi_gt_three]) le_rfl
      (by linarith [Real.pi_gt_three])
    rwa [Real.sin_pi_div_two] at h
  have hrate : 0 < rate := neg_pos.mpr (Real.log_neg (by positivity)
    (by nlinarith [mul_pos hs (sub_pos.mpr hs1)]))
  have hk : 1 ≤ k := by
    exact (le_div_iff₀ hm).2 (by have h : m ≤ F := min_le_left _ _; linarith)
  have hx : 1 ≤ g / ε := (le_div_iff₀ hε).2 (by linarith)
  have hlk := Real.log_nonneg hk
  have hlx := Real.log_nonneg hx
  have harg : F / η = k * (g / ε) := by
    rw [hη]
    dsimp only [k]
    field_simp [hm.ne', hε.ne', hgpos.ne']
  have horder : stateSketchArcsinRealOrder η =
      (Real.log k + Real.log (g / ε)) / rate := by
    change Real.log (F / η) / rate = _
    rw [harg, Real.log_mul (by positivity) (by positivity)]
  have horder0 : 0 ≤ stateSketchArcsinRealOrder η := by rw [horder]; positivity
  have hlen := Nat.ceil_lt_add_one horder0
  have hcross : Real.log k + Real.log (g / ε) ≤
      (1 + Real.log k) * (1 + Real.log (g / ε)) := by
    nlinarith [mul_nonneg hlk hlx]
  have hcoef : 0 ≤ 2 * (1 + Real.log k) / rate := by positivity
  refine ⟨hηpos, hηm, ?_, ?_⟩
  · change 1 ≤ 3 + 2 * (1 + Real.log k) / rate
    linarith
  · push_cast
    calc
      _ ≤ 2 * stateSketchArcsinRealOrder η + 3 := by linarith
      _ ≤ (2 * (1 + Real.log k) / rate) * (1 + Real.log (g / ε)) + 3 := by
        rw [horder]
        have h := div_le_div_of_nonneg_right hcross hrate.le
        calc
          _ ≤ 2 * (((1 + Real.log k) * (1 + Real.log (g / ε))) / rate) + 3 :=
            add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
          _ = _ := by ring
      _ ≤ stateSketchConcreteInnerCountConstant * (1 + Real.log (g / ε)) := by
        change _ ≤ (3 + 2 * (1 + Real.log k) / rate) * (1 + Real.log (g / ε))
        nlinarith

/-- The exact outer bound of the decoded fixed-point word has the explicit
square-root/logarithmic form required by the sample budget. -/
theorem stateSketch_concrete_outer_count {ell ε : ℝ}
    (hell : 1 ≤ ell) (hε : 0 < ε) (hεone : ε ≤ 1) :
    12000 * (1 + (1 / (1 / (2 * Real.sqrt (6 * ell)))) * Real.log (2 / ε ^ 2)) + 1 ≤
      160000 * Real.sqrt ell * (1 + Real.log (1 / ε)) := by
  let s := Real.sqrt ell
  let x := Real.log ε⁻¹
  have hs : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hell
  have h6 : Real.sqrt 6 ≤ 3 := by
    have h := Real.sqrt_le_sqrt (show (6 : ℝ) ≤ (3 : ℝ) ^ 2 by norm_num)
    simpa only [Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)] using h
  have hx : 0 ≤ x := by
    dsimp only [x]
    rw [← one_div]
    exact Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hlog : Real.log (2 / ε ^ 2) ≤ 1 + 2 * x := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
    have hx' : x = -Real.log ε := Real.log_inv ε
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    norm_num
    linarith
  have hroot : Real.sqrt (6 * ell) ≤ 3 * s := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  have hlog0 : 0 ≤ Real.log (2 / ε ^ 2) := by
    apply Real.log_nonneg
    exact (le_div_iff₀ (pow_pos hε 2)).2 (by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hεone)])
  have hbound : 2 * Real.sqrt (6 * ell) * Real.log (2 / ε ^ 2) ≤ 6 * s * (1 + 2 * x) :=
    mul_le_mul (by linarith) hlog hlog0 (by positivity)
  simp only [one_div, inv_inv]
  change 12000 * (1 + 2 * Real.sqrt (6 * ell) * Real.log (2 / ε ^ 2)) + 1 ≤ 160000 * s * (1 + x)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hx]

/-- Instantiate the readable-stream sample budget at the actual inverse-sine
length and the decoded fixed-point word's length bound. -/
theorem stateSketch_concrete_nested_budget {g : ℕ} {a R N ell ε : ℝ}
    (ha : 1 ≤ a) (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hell : 1 ≤ ell) (hε : 0 < ε) (hεone : ε ≤ 1) (hg : 0 < g)
    (hgUpper : (g : ℝ) ≤
      12000 * (1 + (1 / (1 / (2 * Real.sqrt (6 * ell)))) * Real.log (2 / ε ^ 2)) + 1) :
    let η := stateSketchConcreteInnerAccuracy g ε
    let q := 2 * ⌈stateSketchArcsinRealOrder η⌉₊ + 1
    let C := max (160000 : ℝ) stateSketchConcreteInnerCountConstant
    let K := 2 * C ^ 2 * (Real.log C + 3)
    let calls := 2 * g * q
    let perCall := ⌈6 * a * R * N * calls / ε⌉₊
    ((calls * perCall : ℕ) : ℝ) ≤
      (6 * a + 1) * K ^ 2 * R * N * ell ^ 2 * (1 + Real.log (1 / ε)) ^ 4 / ε := by
  let C := max (160000 : ℝ) stateSketchConcreteInnerCountConstant
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 160000).trans (le_max_left _ _)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (Nat.succ_le_of_lt hg)
  have hlogInv : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hlogg : 0 ≤ Real.log ((g : ℝ) / ε) := Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  refine stateSketch_nested_sample_budget_le (C := C) hC ha hR hN hell hε hεone hg ?_ ?_
  · exact hgUpper.trans ((stateSketch_concrete_outer_count hell hε hεone).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity)))
  · exact (stateSketch_concrete_inner_count hg1 hε hεone).2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


end
end
end QuantumMachineLearning.Papers.MassiveData26
