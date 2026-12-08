module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CoherentRegister

set_option autoImplicit false
set_option warningAsError true

/-!
# Identifying the conditional overlap with the trigonometric readout

All four half-angle gates act on the two control amplitudes before the
target interference is taken. The resulting complex polynomial is the
same factor that appears in the statistical witness and the strong-coupling
counterexample.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Matrix
open scoped Classical

private theorem phase_conj (z : ℝ) : star (rotationPhase z) = rotationPhase (-z) := by
  simp [rotationPhase,← Complex.exp_conj]

private theorem doublePhase (z : ℝ) : (rotationPhase (z/2))^2 = rotationPhase z := by
  simp only [pow_two,rotationPhase,← Complex.exp_add,← add_mul,← Complex.ofReal_add,show z/2+z/2=z by ring]

private theorem spectralOverlap (b c l μ : ℝ) :
    let p : ℂ := Real.cos (b/2)
    let r : ℂ := Real.sin (b/2)
    let a : ℂ := Real.cos (c/2)
    let d : ℂ := Real.sin (c/2)
    p^2*rotationPhase l*(a^2*rotationPhase μ + d^2*rotationPhase (-μ)) +
    r^2*rotationPhase (-l)*(d^2*rotationPhase μ + a^2*rotationPhase (-μ)) +
    2*p*r*a*d*(rotationPhase (-μ)-rotationPhase μ) = factor b c l μ := by
  intro p r a d
  have pc (s : ℝ) : ((Real.cos (s/2):ℂ))^2 = ((1/2 + Real.cos s / 2 : ℝ):ℂ) := by
    exact_mod_cast (by simpa only [show (2:ℝ)*(s/2) = s by ring] using Real.cos_sq (s/2) :
      Real.cos (s/2)^2 = 1/2 + Real.cos s / 2)
  have ps (s : ℝ) : ((Real.sin (s/2):ℂ))^2 = ((1/2 - Real.cos s / 2 : ℝ):ℂ) := by
    have h := Real.sin_sq_add_cos_sq (s/2)
    have hc := Real.cos_sq (s/2)
    rw [show (2:ℝ)*(s/2) = s by ring] at hc
    exact_mod_cast (by linarith : Real.sin (s/2)^2 = 1/2 - Real.cos s / 2)
  have twice (s : ℝ) : (2:ℂ)*(Real.cos (s/2):ℂ)*(Real.sin (s/2):ℂ) = (Real.sin s:ℂ) := by
    have h := Real.sin_two_mul (s/2)
    rw [show (2:ℝ)*(s/2)=s by ring] at h
    have res : 2*Real.cos (s/2)*Real.sin (s/2) = Real.sin s := by linarith
    exact_mod_cast res
  have cross : 2*p*r*a*d = (Real.sin b:ℂ)*(Real.sin c:ℂ)/2 := by
    rw [← twice b,← twice c]
    dsimp [p,r,a,d]
    ring
  rw [cross]
  dsimp only [p,r,a,d]
  rw [pc b,ps b,pc c,ps c]
  have phase (s : ℝ) : rotationPhase s = ⟨Real.cos s,Real.sin s⟩ := by
    apply Complex.ext <;> simp [rotationPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  apply Complex.ext <;>
    simp only [phase,factor,interleaved,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.div_ofNat_re,Complex.div_ofNat_im,Real.cos_neg,Real.sin_neg] <;> ring

/-- The vector of the positive branch is the complex conjugate of the
negative branch. This identity uses the real data rotations and the
actual signs of both controlled Z phases. -/
private theorem local_conj (b c l μ : ℝ) (v : Bool) :
    star (localKet b c l μ false v) = localKet b c l μ true v := by
  cases v <;> simp [localKet,zzBlock,yMatrix,twoAmps,Matrix.mulVec,dotProduct,
    Matrix.diagonal,← Complex.exp_conj,rotationPhase, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_div]

/-- The actual one-control matrix overlap equals the trigonometric factor. -/
public theorem localKet_factor (b c l μ : ℝ) :
    (∑ z, star (localKet b c l μ false z)*localKet b c l μ true z) = factor b c l μ := by
  let p : ℂ := Real.cos (b/2)
  let r : ℂ := Real.sin (b/2)
  let a : ℂ := Real.cos (c/2)
  let d : ℂ := Real.sin (c/2)
  let z := rotationPhase (l/2)
  let y := rotationPhase (-(l/2))
  have hyz : z*y=1 := by simp [z,y,rotationPhase,← Complex.exp_add]
  have negdouble (v : ℝ) : rotationPhase (-(v/2))^2 = rotationPhase (-v) := by
    simpa only [neg_div] using doublePhase (-v)
  have val₀ : localKet b c l μ true false = rotationPhase (μ/2)*(a*z*p-d*y*r) := by
    simp [localKet,zzBlock,yMatrix,twoAmps,Matrix.mulVec,dotProduct,Matrix.diagonal,
      a,z,p,d,y,r]
    left; ring
  have val₁ : localKet b c l μ true true = rotationPhase (-(μ/2))*(d*z*p+a*y*r) := by
    simp [localKet,zzBlock,yMatrix,twoAmps,Matrix.mulVec,dotProduct,Matrix.diagonal,
      a,z,p,d,y,r]
    left; ring
  simp only [local_conj,← pow_two,Fintype.sum_bool,val₀,val₁,mul_pow,doublePhase,negdouble]
  have h := conditionalOverlap_split p r a d z y (rotationPhase μ) (rotationPhase (-μ)) hyz
  rw [show z^2=rotationPhase l from doublePhase l,show y^2=rotationPhase (-l) from negdouble l] at h
  refine Eq.trans ?_ (spectralOverlap b c l μ)
  simpa only [add_comm] using h

/-- Actual target Born expectation after both ZZ banks, at any width. -/
public theorem coherent_target_score {W : Type} [Fintype W] [DecidableEq W] (b c l μ : W → ℝ) :
    targetY (coherentKet b c l μ) = (∏ i, factor (b i) (c i) (l i) (μ i)).im := by
  simp only [coherentRegister_product,localKet_factor]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
