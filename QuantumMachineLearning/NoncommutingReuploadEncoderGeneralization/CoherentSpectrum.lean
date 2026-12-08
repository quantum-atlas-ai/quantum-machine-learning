module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OccurrenceTrig
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CoherentOrders
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option warningAsError true

/-!
# The small coherent order defect on one control

Both joint encodings and the moved bank give a degree-two expression in
the same two occurrence coordinates. Writing the difference separately
retains the factor of the angle of the bank that was moved.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open scoped Classical
variable {m : ℕ}

/-- Moved local factor on one control, at arbitrary independent angles. -/
@[expose] public noncomputable def movedFactor (b c l μ : ℝ) : ℂ :=
  ⟨Real.cos (l+μ),Real.sin (l+μ)*Real.cos (b+c)⟩

private noncomputable def realForm (b c : Fin m) (a d e f g : ℝ) :=
  twoAngleForm b c (a:ℂ) (d:ℂ) (Complex.I*(e:ℂ)) (Complex.I*(f:ℂ)) (Complex.I*(g:ℂ))

private theorem realForm_bound (b c : Fin m) {t : ℝ} (ht : 0≤t) (a d e f g M S : ℝ)
    (ha : |a|≤M) (hd : |d|≤S) (he : |e|≤S) (hf : |f|≤S) (hg : |g|≤S) :
    let v := Real.exp t
    Expands t 2 (M+(2*v+2*v^2)*S) (realForm b c a d e f g) := by
  intro v
  have h := form_expands b c t ht (a:ℂ) (d:ℂ) (Complex.I*(e:ℂ)) (Complex.I*(f:ℂ)) (Complex.I*(g:ℂ))
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
  apply h.weaken _ le_rfl
  have hv : 0≤v := (Real.exp_pos _).le
  have hvv := mul_nonneg hv hv
  calc
    _ ≤ M+S*v+S*v+S*(v*v)+S*(v*v) := by gcongr
    _ = _ := by ring

private theorem realForm_actual (b c : Fin m) (l μ : ℝ) (z : Fin m → ℝ) :
    factor (z b) (z c) l μ = realForm b c (Real.cos μ*Real.cos l) (-Real.sin μ*Real.sin l)
      (Real.cos μ*Real.sin l) (Real.sin μ*Real.cos l) (-Real.sin μ) z := by
  apply Complex.ext <;> simp [realForm,twoAngleForm,factor,interleaved,Complex.mul_re,Complex.mul_im, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

private theorem realForm_moved (b c : Fin m) (l μ : ℝ) (z : Fin m → ℝ) :
    movedFactor (z b) (z c) l μ = realForm b c (Real.cos (l+μ)) 0 0
      (Real.sin (l+μ)) (-Real.sin (l+μ)) z := by
  apply Complex.ext <;> simp [realForm,twoAngleForm,movedFactor,Real.cos_add,Complex.mul_re,Complex.mul_im, -Complex.ofReal_sin, -Complex.ofReal_cos]
  ring

private theorem realForm_defect (b c : Fin m) (l μ : ℝ) (z : Fin m → ℝ) :
    factor (z b) (z c) l μ-movedFactor (z b) (z c) l μ =
      realForm b c (Real.sin μ*Real.sin l) (-Real.sin μ*Real.sin l)
        (Real.cos μ*Real.sin l) (-(Real.cos μ*Real.sin l))
        (Real.cos μ*Real.sin l+Real.sin μ*(Real.cos l-1)) z := by
  apply Complex.ext <;>
    simp [realForm,twoAngleForm,movedFactor,factor,interleaved,Real.cos_add,Real.sin_add,
      Complex.mul_re,Complex.mul_im, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

/-- The two physical factors cost 1+O(|l|+|μ|), while their difference
costs O(|l|) only. The constants depend solely on the frequency weight. -/
public theorem coherent_factor_budgets (b c : Fin m) (l μ t : ℝ) (ht : 0≤t) :
    let v := Real.exp t
    let K := 2*v+2*v^2
    let F := fun z : Fin m → ℝ => factor (z b) (z c) l μ
    let G := fun z : Fin m → ℝ => movedFactor (z b) (z c) l μ
    Expands t 2 (1+K*(|l|+|μ|)) F ∧ Expands t 2 (1+K*(|l|+|μ|)) G ∧
      Expands t 2 ((1+2*K)*|l|) (fun z => F z-G z) := by
  intro v K F G
  have cs (x y : ℝ) : |Real.cos x*Real.sin y| ≤ |y| := by
    rw [abs_mul]; simpa using mul_le_mul (Real.abs_cos_le_one x) Real.abs_sin_le_abs
      (abs_nonneg _) zero_le_one
  have ss : |Real.sin μ*Real.sin l| ≤ |l| := by
    rw [abs_mul]; simpa using mul_le_mul (Real.abs_sin_le_one μ) Real.abs_sin_le_abs
      (abs_nonneg _) zero_le_one
  have slc : |Real.sin μ*Real.cos l| ≤ |μ| := by rw [mul_comm]; exact cs _ _
  have cc : |Real.cos μ*Real.cos l| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul (Real.abs_cos_le_one μ) (Real.abs_cos_le_one l)
      (abs_nonneg _) zero_le_one
  have c1 : |Real.cos l-1|≤|l| := by simpa using Real.abs_cos_sub_cos_le l 0
  have md : |Real.sin μ*(Real.cos l-1)|≤|l| := by
    rw [abs_mul]; simpa using mul_le_mul (Real.abs_sin_le_one μ) c1 (abs_nonneg _) zero_le_one
  have ml : |Real.sin (l+μ)| ≤ |l|+|μ| := Real.abs_sin_le_abs.trans (abs_add_le _ _)
  have hL : |l| ≤ |l|+|μ| := le_add_of_nonneg_right (abs_nonneg μ)
  have hU : |μ| ≤ |l|+|μ| := le_add_of_nonneg_left (abs_nonneg l)
  have h2 : |l| ≤ 2*|l| := by linarith [abs_nonneg l]
  have a : F = _ := funext (realForm_actual b c l μ)
  have b' : G = _ := funext (realForm_moved b c l μ)
  have d : (fun z => F z-G z) = _ := funext (realForm_defect b c l μ)
  refine ⟨?_,?_,?_⟩
  · rw [a]
    exact realForm_bound b c ht _ _ _ _ _ _ _ cc (by simpa using ss.trans hL)
      ((cs μ l).trans hL) (slc.trans hU) (by simpa using (Real.abs_sin_le_abs (x:=μ)).trans hU)
  · rw [b']
    exact realForm_bound b c ht _ _ _ _ _ _ _ (Real.abs_cos_le_one _) (by simp; positivity)
      (by simp; positivity) ml (by simpa using ml)
  · rw [d]
    have H := realForm_bound b c ht (Real.sin μ*Real.sin l) (-Real.sin μ*Real.sin l)
      (Real.cos μ*Real.sin l) (-(Real.cos μ*Real.sin l)) (Real.cos μ*Real.sin l+Real.sin μ*(Real.cos l-1))
      |l| (2*|l|) ss (by simpa using ss.trans h2)
      ((cs μ l).trans h2) (by simpa using (cs μ l).trans h2)
      ((abs_add_le _ _).trans (by linarith [cs μ l,md]))
    exact H.weaken (by apply le_of_eq; dsimp only [K,v]; ring) le_rfl

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
