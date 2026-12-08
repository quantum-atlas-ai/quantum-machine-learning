module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OneHotRisk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
set_option warningAsError true

/-!
# Coordinate derivatives at the reachable strongly coupled encoder inputs

The two copies of each angle are differentiated independently before they
are tied. Every inactive wire has both derivatives zero and only the one
addressed by the observation can contribute to the gradient sum.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open scoped Classical

/-- Target Y score with the two occurrences left independent. -/
@[expose] public noncomputable def strongAngles {m : ℕ} (b c : Fin m → ℝ) : ℝ :=
  (∏ j, factor (b j) (c j) (Real.pi/2) (Real.pi/2)).im

/-- Closed complex form of each strongly coupled coordinate factor. -/
private theorem strong_pair (b c : ℝ) :
    factor b c (Real.pi/2) (Real.pi/2) = ⟨-Real.cos c,-Real.sin c*Real.sin b⟩ := by
  apply Complex.ext <;> simp [factor,interleaved]

/-- A fixed inactive coordinate remains constant or has a stationary cosine
when it is perturbed in isolation; both conclusions concern the actual score. -/
private theorem one_coordinate (k : ℕ) (i j : Fin (2*k+2)) (r : ℝ) :
    let v := fun h => if h=i then r else 0
    let d := if j=i then Real.sin r * Real.cos r else 0
    HasDerivAt (fun t => strongAngles (Function.update v j t) v) d (v j) ∧
      HasDerivAt (fun t => strongAngles v (Function.update v j t)) d (v j) := by
  classical
  intro v d
  let f := fun h => factor (v h) (v h) (Real.pi/2) (Real.pi/2)
  let A := ∏ h ∈ Finset.univ.erase j, f h
  have bscore (z : ℝ) : strongAngles (Function.update v j z) v =
      (A*factor z (v j) (Real.pi/2) (Real.pi/2)).im := by
    unfold strongAngles
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro h hh
    simp [f,Function.update_of_ne (Finset.mem_erase.mp hh).1]
  have cscore (z : ℝ) : strongAngles v (Function.update v j z) =
      (A*factor (v j) z (Real.pi/2) (Real.pi/2)).im := by
    unfold strongAngles
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro h hh
    simp [f,Function.update_of_ne (Finset.mem_erase.mp hh).1]
  simp_rw [bscore,cscore,strong_pair,Complex.mul_im]
  by_cases h : j=i
  · subst j
    have hA : A = -1 := by
      calc
        _ = ∏ _h ∈ Finset.univ.erase i, (-1:ℂ) := by
          apply Finset.prod_congr rfl
          intro l hl
          simp [f,v,(Finset.mem_erase.mp hl).1,inactiveStrong]
        _ = -1 := by
          rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
            show 2*k+2-1=2*k+1 by omega,pow_succ,pow_mul]
          norm_num
    constructor
    · simpa [hA,v,d] using (Real.hasDerivAt_sin r).const_mul (Real.sin r)
    · simpa [hA,v,d,mul_comm] using (Real.hasDerivAt_sin r).mul_const (Real.sin r)
  · have hj : v j = 0 := by simp [v,h]
    constructor
    · simpa [d,h,hj] using (hasDerivAt_const (0:ℝ) (-A.im))
    · simpa [d,h,hj] using ((Real.hasDerivAt_cos 0).neg.const_mul A.im)

/-- At every reachable input and every predeclared parameter, the sum of
absolute derivatives across both copies of all coordinates is at most one. -/
public theorem strong_gradient_le (k : ℕ) (i : Fin (2*k+2)) (r : ℝ) :
    let v := fun h => if h=i then r else 0
    (∑ j, (|deriv (fun z => strongAngles (Function.update v j z) v) (v j)| +
      |deriv (fun z => strongAngles v (Function.update v j z)) (v j)|)) ≤ 1 := by
  intro v
  let D := fun j : Fin (2*k+2) => if j=i then Real.sin r*Real.cos r else 0
  have each (j : Fin (2*k+2)) :
      |deriv (fun z => strongAngles (Function.update v j z) v) (v j)| +
        |deriv (fun z => strongAngles v (Function.update v j z)) (v j)| =
      (if j=i then |Real.sin r*Real.cos r|+|Real.sin r*Real.cos r| else 0) := by
    have h := one_coordinate k i j r
    have h1 : deriv (fun z => strongAngles (Function.update v j z) v) (v j) = D j := h.1.deriv
    have h2 : deriv (fun z => strongAngles v (Function.update v j z)) (v j) = D j := h.2.deriv
    rw [h1,h2]
    by_cases eq : j=i <;> simp [D,eq]
  simp_rw [each]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h : |2*(Real.sin r*Real.cos r)| ≤ 1 := by
    simpa [Real.sin_two_mul,mul_assoc] using Real.abs_sin_le_one (2*r)
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),two_mul] at h
  exact h

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
