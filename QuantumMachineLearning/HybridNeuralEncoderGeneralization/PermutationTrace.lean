module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uncrossing for the permutation quotient of product-state trace covers

The logarithmic overlap cost for the angle-encoded product state is a
convex difference cost. The inequality below is the two-coordinate
step used to replace a crossed matching by the sorted matching.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- For a convex difference cost, matching two ordered pairs in the same order
costs at most the crossed matching, provided both crossed differences lie in the domain. -/
public theorem convex_difference_noncrossing {s : Set ℝ} {cost : ℝ → ℝ}
    (hconv : ConvexOn ℝ s cost) {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v')
    (hL : u - v' ∈ s) (hU : u' - v ∈ s) :
    cost (u - v) + cost (u' - v') ≤ cost (u - v') + cost (u' - v) := by
  let L := u - v'
  let U := u' - v
  let p := u - v
  let q := u' - v'
  have hLp : L ≤ p := sub_le_sub_left hv u
  have hpU : p ≤ U := sub_le_sub_right hu v
  have hpq : p + q = L + U := by dsimp [L, U, p, q]; ring
  rcases eq_or_lt_of_le (hLp.trans hpU) with h | h
  · have hp : p = L := le_antisymm (hpU.trans_eq h.symm) hLp
    have hq : q = U := by linarith
    change cost p + cost q ≤ cost L + cost U
    rw [hp, hq]
  let a := (U - p) / (U - L)
  let b := (p - L) / (U - L)
  have hden : 0 < U - L := sub_pos.mpr h
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hpU) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hLp) hden.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hp : a * L + b * U = p := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hq : b * L + a * U = q := by
    have hsum : (a * L + b * U) + (b * L + a * U) = L + U := by
      calc
        _ = (a + b) * (L + U) := by ring
        _ = L + U := by rw [hab, one_mul]
    linarith
  have hpc := hconv.2 hL hU ha hb hab
  have hqc := hconv.2 hL hU hb ha (by rw [add_comm, hab])
  change cost (a * L + b * U) ≤ a * cost L + b * cost U at hpc
  change cost (b * L + a * U) ≤ b * cost L + a * cost U at hqc
  rw [hp] at hpc
  rw [hq] at hqc
  change cost p + cost q ≤ cost L + cost U
  calc
    _ ≤ (a * cost L + b * cost U) + (b * cost L + a * cost U) := add_le_add hpc hqc
    _ = (a + b) * (cost L + cost U) := by ring
    _ = cost L + cost U := by rw [hab, one_mul]

/-- The negative logarithm of squared single-wire overlap is convex on the
interval of angle differences with positive half-angle cosine. -/
public theorem overlap_cost_convex :
    ConvexOn ℝ (Set.Ioo (-Real.pi) Real.pi)
      (fun t => -2 * Real.log (Real.cos (t / 2))) := by
  have halfMem (x : ℝ) (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
      x / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨convex_Ioo _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hcos := strictConcaveOn_cos_Icc.concaveOn.2
    (show x / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(halfMem x hx).1.le, (halfMem x hx).2.le⟩)
    (show y / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(halfMem y hy).1.le, (halfMem y hy).2.le⟩) ha hb hab
  change a * Real.cos (x / 2) + b * Real.cos (y / 2) ≤
    Real.cos (a * (x / 2) + b * (y / 2)) at hcos
  rw [show a * (x / 2) + b * (y / 2) = (a * x + b * y) / 2 by ring] at hcos
  have hxpos := Real.cos_pos_of_mem_Ioo (halfMem x hx)
  have hypos := Real.cos_pos_of_mem_Ioo (halfMem y hy)
  have hmixpos : 0 < a * Real.cos (x / 2) + b * Real.cos (y / 2) := by
    rcases eq_or_lt_of_le ha with he | ht
    · have hbpos : 0 < b := by linarith
      simpa [← he] using mul_pos hbpos hypos
    · exact add_pos_of_pos_of_nonneg (mul_pos ht hxpos) (mul_nonneg hb hypos.le)
  have hlogs := strictConcaveOn_log_Ioi.concaveOn.2 hxpos hypos ha hb hab
  change a * Real.log (Real.cos (x / 2)) + b * Real.log (Real.cos (y / 2)) ≤
    Real.log (a * Real.cos (x / 2) + b * Real.cos (y / 2)) at hlogs
  have h := hlogs.trans (Real.log_le_log hmixpos hcos)
  change -2 * Real.log (Real.cos ((a * x + b * y) / 2)) ≤
    a * (-2 * Real.log (Real.cos (x / 2))) + b * (-2 * Real.log (Real.cos (y / 2)))
  calc
    _ ≤ -2 * (a * Real.log (Real.cos (x / 2)) + b * Real.log (Real.cos (y / 2))) :=
      mul_le_mul_of_nonpos_left h (by norm_num)
    _ = _ := by ring

/-- An ordered assignment saves actual logarithmic overlap cost over the
crossed assignment for one pair of angle-encoded controls. -/
public theorem overlap_cost_noncrossing {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v')
    (hL : u - v' ∈ Set.Ioo (-Real.pi) Real.pi)
    (hU : u' - v ∈ Set.Ioo (-Real.pi) Real.pi) :
    -2 * Real.log (Real.cos ((u - v) / 2)) +
        (-2 * Real.log (Real.cos ((u' - v') / 2))) ≤
      -2 * Real.log (Real.cos ((u - v') / 2)) +
        (-2 * Real.log (Real.cos ((u' - v) / 2))) :=
  convex_difference_noncrossing overlap_cost_convex hu hv hL hU


end QuantumMachineLearning.HybridNeuralEncoderGeneralization
