module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OccurrenceAlgebra

set_option autoImplicit false
set_option warningAsError true

/-!
# Explicit occurrence-coordinate sines and cosines

Each trigonometric coordinate has two opposite unit frequencies; both
coefficients have modulus one half. The bounds precede any identification
of the learned scalar functions assigned to these coordinates.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped Classical
variable {m : ℕ}

/-- Signed unit frequency supported on exactly one angle occurrence. -/
@[expose] public def coordFrequency (j : Fin m) (s : ℤ) : Fin m → ℤ := fun i => if i=j then s else 0

private theorem coord_value (z : Fin m → ℝ) (j : Fin m) (s : ℤ) :
    dotAngle (coordFrequency j s) z = (s:ℝ)*z j := by simp [dotAngle,coordFrequency,ite_mul]

private theorem coord_degree (j : Fin m) (s : ℤ) : occurrenceDegree (coordFrequency j s) = |(s:ℝ)| := by
  simp [occurrenceDegree,coordFrequency,apply_ite abs]

/-- The single-coordinate cosine and sine have actual mass exp(t) and degree one. -/
public theorem coord_cos_sin (j : Fin m) (t : ℝ) :
    Expands t 1 (Real.exp t) (fun z => (Real.cos (z j):ℂ)) ∧
    Expands t 1 (Real.exp t) (fun z => (Real.sin (z j):ℂ)) := by
  have cert (u v : ℂ) (hu : ‖u‖=1/2) (hv : ‖v‖=1/2) :
      Expands t 1 (Real.exp t) (fun z => u*rotationPhase (z j)+v*rotationPhase (-(z j))) := by
    refine ⟨[(u,coordFrequency j 1),(v,coordFrequency j (-1))],?_,?_,?_⟩
    · intro z; simp [occEval,coord_value]
    · simp [occurrenceMass,coord_degree,hu,hv]; linarith
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> simp [coord_degree]
  have phase (x : ℝ) : rotationPhase x = ⟨Real.cos x,Real.sin x⟩ := by
    apply Complex.ext <;> simp [rotationPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  constructor
  · convert cert (1/2) (1/2) (by norm_num) (by norm_num) using 2
    apply Complex.ext <;> simp [phase,Complex.mul_re,Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  · convert cert (-Complex.I/2) (Complex.I/2) (by simp) (by simp) using 2
    apply Complex.ext <;> simp [phase,Complex.mul_re,Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

/-- A five-coefficient form shared by each of the two gate orders and their
difference. The frequencies involve the constant, each cosine, and products
of one sine or cosine from each occurrence. -/
@[expose] public noncomputable def twoAngleForm (b c : Fin m) (a₀ a₁ a₂ a₃ a₄ : ℂ)
    (z : Fin m → ℝ) : ℂ :=
  a₀ + a₁*(Real.cos (z c):ℂ) + a₂*(Real.cos (z b):ℂ) +
  a₃*((Real.cos (z b):ℂ)*(Real.cos (z c):ℂ)) + a₄*((Real.sin (z b):ℂ)*(Real.sin (z c):ℂ))

/-- The five coefficients bound the genuine weighted Fourier expansion,
without a dependence on either the number of encoder settings or m. -/
public theorem form_expands (b c : Fin m) (t : ℝ) (ht : 0≤t) (a₀ a₁ a₂ a₃ a₄ : ℂ) :
    let v := Real.exp t
    Expands t 2 (‖a₀‖+‖a₁‖*v+‖a₂‖*v+‖a₃‖*(v*v)+‖a₄‖*(v*v)) (twoAngleForm b c a₀ a₁ a₂ a₃ a₄) := by
  intro v
  have b₀ := coord_cos_sin b t
  have c₀ := coord_cos_sin c t
  have const := (expands_const m t a₀).weaken le_rfl (by decide : 0≤2)
  have first := (c₀.1.scale a₁).weaken le_rfl (by decide : 1≤2)
  have second := (b₀.1.scale a₂).weaken le_rfl (by decide : 1≤2)
  exact ((((const.add first).add second).add ((b₀.1.mul ht c₀.1).scale a₃)).add
    ((b₀.2.mul ht c₀.2).scale a₄))

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
