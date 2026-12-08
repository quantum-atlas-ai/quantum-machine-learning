module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CoherentOrders
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetEndpoints
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option warningAsError true

/-!
# An all-width coherent order-difference witness with two dense banks

Each ZZ angle is ε/m. The two candidate encoders use the same slope at
every occurrence, including the two data layers. Born values of these
actual circuits are separated at unit input by at least ε/2 at weak
coupling, independently of how many control wires there are.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped Classical

/-- Paired score evaluated by the full register with the two legal orders. -/
@[expose] public noncomputable def coherentDifference (m : ℕ) (ε w x : ℝ) : ℝ :=
  let z : Fin m → ℝ := fun _ => w*x
  let t : Fin m → ℝ := fun _ => ε/m
  targetY (coherentKet z z t t) - targetY (movedKet z z t t)

private theorem norm_endpoint_factor (t : ℝ) :
    ‖(⟨Real.cos t^2,-Real.sin t⟩ : ℂ)‖ ≤ 1 := by
  have h := Real.sin_sq_add_cos_sq t
  have hn := Complex.sq_norm_sub_sq_re (⟨Real.cos t^2,-Real.sin t⟩ : ℂ)
  dsimp only at hn
  nlinarith [norm_nonneg (⟨Real.cos t^2,-Real.sin t⟩ : ℂ),
    mul_nonneg (sq_nonneg (Real.cos t)) (sub_nonneg.mpr (Real.cos_sq_le_one t))]

private theorem im_pow (z : ℂ) (hz : ‖z‖ ≤ 1) (m : ℕ) : |(z^m).im| ≤ m*|z.im| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Complex.mul_im]
    have hn : ‖z^m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have hr := (Complex.abs_re_le_norm (z^m)).trans hn
    have h₁ := (Complex.abs_re_le_norm z).trans hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have a := mul_le_mul_of_nonneg_right hr (abs_nonneg z.im)
    have b := mul_le_mul ih h₁ (abs_nonneg z.re) (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg z.im))
    push_cast
    linarith

private theorem phase_pow (a : ℝ) (m : ℕ) : rotationPhase a ^ m = rotationPhase (m*a) := by
  induction m with
  | zero => simp [rotationPhase]
  | succ m ih =>
    rw [pow_succ,ih]
    simp [rotationPhase,← Complex.exp_add,add_mul,add_comm]

/-- The zero encoder is a true null comparison, for arbitrary coupling. -/
public theorem coherentDifference_zero (m : ℕ) (ε x : ℝ) : coherentDifference m ε 0 x = 0 := by
  unfold coherentDifference
  have h : (movedKet (fun _ : Fin m => 0*x) (fun _ => 0*x) (fun _ => ε/m) (fun _ => ε/m)) =
      coherentKet (fun _ => 0*x) (fun _ => 0*x) (fun _ => ε/m) (fun _ => ε/m) := by
    funext s; simp [movedKet_eq]
  dsimp only
  rw [h,sub_self]

/-- At the nonzero endpoint the moved target reads −sin(2ε) and the other
order has imaginary part at most ε in absolute value. -/
public theorem coherentDifference_separation {m : ℕ} (hm : 0<m) {ε : ℝ}
    (he : 0≤ε) (hsmall : ε≤1/8) : ε/2 ≤ coherentDifference m ε (Real.pi/2) 1 := by
  let t := ε/m
  let a : ℂ := ⟨Real.cos t^2,-Real.sin t⟩
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have mt : (m:ℝ)*t=ε := by dsimp [t]; field_simp
  have hf : factor (Real.pi/2) (Real.pi/2) t t = a := by
    apply Complex.ext <;> simp [factor,interleaved,a,pow_two]
  have hg : (⟨Real.cos (t+t),Real.sin (t+t)*Real.cos (Real.pi/2+Real.pi/2)⟩ : ℂ) =
      rotationPhase (-(t+t)) := by
    apply Complex.ext <;> simp [rotationPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,
      Complex.mul_im,show Real.pi/2+Real.pi/2 = Real.pi by ring, -neg_add_rev]
  have bound := im_pow a (norm_endpoint_factor t) m
  have ha : |(a^m).im|≤ε := by
    refine bound.trans ?_
    change (m:ℝ)*|-Real.sin t| ≤ ε
    rw [abs_neg,← mt]
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs).trans_eq
      (abs_of_nonneg (div_nonneg he hm'.le))) hm'.le
  have eval : coherentDifference m ε (Real.pi/2) 1 = (a^m).im + Real.sin (2*ε) := by
    unfold coherentDifference
    simp only [mul_one,coherent_target_score,moved_target_score,show ε/(m:ℝ)=t from rfl,
      hf,hg,Finset.prod_const,Finset.card_univ,Fintype.card_fin,phase_pow]
    rw [show (m:ℝ)*-(t+t) = -(2*ε) by linarith only [mt]]
    simp [rotationPhase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  rw [eval]
  have sin := Real.sin_ge_sub_cube (mul_nonneg (by norm_num : (0:ℝ)≤2) he)
  have cube : ε^3 ≤ ε*(1/8)^2 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right (sq_le_sq₀ he (by norm_num) |>.mpr hsmall) he]
  linarith [neg_le_of_abs_le ha]

/-- Complete finite-sign average of the two actual dense-bank predictors on
the repeated unit input is bounded below by a fixed multiple of ε/sqrt(n). -/
public theorem coherent_complexity_lower {m n : ℕ} (hm : 0<m) (hn : 0<n) {ε : ℝ}
    (he : 0≤ε) (hsmall : ε≤1/8) :
    ((ε/4)*Real.sqrt ((n:ℝ)/3))/n ≤ empiricalSignedComplexity
      {coherentDifference m ε 0,coherentDifference m ε (Real.pi/2)} (fun _ : Fin n => (1:ℝ)) := by
  have h := coherentDifference_separation hm he hsmall
  have hpos := (by positivity : 0 ≤ ε/2).trans h
  rw [repeated_pair_complexity _ _ _ hpos (coherentDifference_zero ..) rfl n]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (by linarith) (mean_abs_signedCount_ge hn) (Real.sqrt_nonneg _) (by positivity)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
