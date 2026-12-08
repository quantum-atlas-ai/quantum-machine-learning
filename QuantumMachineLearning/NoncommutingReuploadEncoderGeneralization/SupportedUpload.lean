module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredRisk
public import Qatlib.Foundations.MatrixAlgebra.TensorSupport
public import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false
set_option warningAsError true

/-!
# Charging a full layer only for the uploaded wires in the observable support

Each wire contributes the same three spectral terms as the actual circuit.
A spectator has exact zero off-diagonal bands. The exponential degree weight
increases by at most one per active wire, even when two upload positions reuse
the same Fourier coordinate.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Matrix
open scoped Matrix.Norms.L2Operator Classical

/-- Matrix on the full register indexed by finite bit strings. -/
public abbrev WireMatrix (W : Type) := Matrix (W → Bool) (W → Bool) ℂ

/-- Complementary local spectral projections on one wire, with operator
norm bounds on the entire register (including arbitrary spectators). -/
public structure WireBands (W : Type) [Fintype W] [DecidableEq W] (w : W) where
  p : WireMatrix W
  q : WireMatrix W
  pHerm : p.IsHermitian
  qHerm : q.IsHermitian
  pLocal : p ∈ onSupport {w}
  qLocal : q ∈ onSupport {w}
  sum_one : p + q = 1
  pq : p*q = 0
  qp : q*p = 0
  pNorm : ‖p‖ ≤ 1
  qNorm : ‖q‖ ≤ 1
  diffNorm : ‖p-q‖ ≤ 1

variable {W : Type} [Fintype W] [DecidableEq W] {w : W} {S : Finset W} {m : ℕ}

/-- Norm of one actual operator coefficient multiplied by its frequency weight. -/
@[expose] public noncomputable def opWeight (t : ℝ) (a : WireMatrix W × (Fin m → ℤ)) : ℝ :=
  ‖a.1‖ * Real.exp (t * occurrenceDegree a.2)

/-- Off the observable support the two shifted coefficients vanish identically
and the diagonal coefficient is the observable itself. -/
public theorem WireBands.inactive (b : WireBands W w) {o : WireMatrix W}
    (ho : o ∈ onSupport S) (hw : w ∉ S) :
    b.p*o*b.q = 0 ∧ b.q*o*b.p = 0 ∧ zeroMode b.p b.q o = o := by
  have hd := Finset.disjoint_singleton_right.mpr hw
  have cp := (disjoint_commute hd o b.p ho b.pLocal).eq
  have cq := (disjoint_commute hd o b.q ho b.qLocal).eq
  have hpq : b.p*o*b.q = 0 := by rw [← cp,Matrix.mul_assoc,b.pq,mul_zero]
  have hqp : b.q*o*b.p = 0 := by rw [← cq,Matrix.mul_assoc,b.qp,mul_zero]
  refine ⟨hpq,hqp,?_⟩
  have h : (b.p+b.q)*o*(b.p+b.q) = o := by rw [b.sum_one,one_mul,mul_one]
  simpa [add_mul,mul_add,hpq,hqp,zeroMode] using h

/-- All three actual register coefficients remain in the original support,
including zero terms produced by rotations on spectator wires. -/
public theorem WireBands.support (b : WireBands W w) (j : Fin m)
    (a y : WireMatrix W × (Fin m → ℤ)) (ha : a.1 ∈ onSupport S)
    (hy : y ∈ expandAtom (.rotate j b.p b.q) a) : y.1 ∈ onSupport S := by
  simp only [expandAtom,List.mem_cons,List.not_mem_nil,or_false] at hy
  by_cases hw : w ∈ S
  · have p := support_mono (Finset.singleton_subset_iff.mpr hw) b.pLocal
    have q := support_mono (Finset.singleton_subset_iff.mpr hw) b.qLocal
    rcases hy with rfl | rfl | rfl
    · exact (onSupport S).add_mem ((onSupport S).mul_mem ((onSupport S).mul_mem p ha) p)
        ((onSupport S).mul_mem ((onSupport S).mul_mem q ha) q)
    · exact (onSupport S).mul_mem ((onSupport S).mul_mem p ha) q
    · exact (onSupport S).mul_mem ((onSupport S).mul_mem q ha) p
  · obtain ⟨hp,hq,hz⟩ := b.inactive ha hw
    rcases hy with rfl | rfl | rfl <;> simp [hz,hp,hq,ha]

/-- One active wire costs at most 1+2 exp(t). An inactive wire costs exactly
one regardless of its coordinate, even on a non-Hermitian Fourier term. -/
public theorem WireBands.mass (b : WireBands W w) (j : Fin m) (t : ℝ) (ht : 0≤t)
    (a : WireMatrix W × (Fin m → ℤ)) (ha : a.1 ∈ onSupport S) :
    ((expandAtom (.rotate j b.p b.q) a).map (opWeight t)).sum ≤
      (if w ∈ S then 1+2*Real.exp t else 1) * opWeight t a := by
  by_cases hw : w ∈ S
  · let H := Real.exp (t * occurrenceDegree a.2)
    have shift (u : ℤ) (hu : |(u:ℝ)| = 1) :
        Real.exp (t * occurrenceDegree (shiftFrequency a.2 j u)) ≤ Real.exp t * H := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ t*(occurrenceDegree a.2+1) :=
          mul_le_mul_of_nonneg_left (by simpa only [hu] using degree_shift a.2 j u) ht
        _ = _ := by ring
    have hb := upload_mode_mass_le (Real.exp t) (Real.exp_pos _).le b.p b.q a.1
      b.sum_one b.pNorm b.qNorm b.diffNorm
    simp only [ite_eq_left hw,expandAtom,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,opWeight]
    calc
      _ ≤ ‖zeroMode b.p b.q a.1‖*H + (‖b.p*a.1*b.q‖*(Real.exp t*H) +
          ‖b.q*a.1*b.p‖*(Real.exp t*H)) := by
        gcongr
        · exact shift 1 (by norm_num)
        · exact shift (-1) (by norm_num)
      _ = (‖zeroMode b.p b.q a.1‖ + Real.exp t*‖b.p*a.1*b.q‖ +
          Real.exp t*‖b.q*a.1*b.p‖)*H := by ring
      _ ≤ ((1+2*Real.exp t)*‖a.1‖)*H :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by ring
  · obtain ⟨hp,hq,hz⟩ := b.inactive ha hw
    simp [expandAtom,opWeight,hw,hp,hq,hz]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
