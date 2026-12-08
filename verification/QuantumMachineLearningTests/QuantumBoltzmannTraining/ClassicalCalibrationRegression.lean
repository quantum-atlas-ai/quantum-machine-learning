import QuantumMachineLearning.QuantumBoltzmannTraining.ClassicalCalibration

/-! Strict consumer for the commuting-case calibration identities of
the research draft. Each `example` restates the full literal type of the
public theorem independently of its source and consumes the implementation. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.ClassicalCalibrationRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

variable {X ι : Type} [Fintype X] [Fintype ι] [Nonempty X]

example (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (E : X → ℝ) :
    0 ≤ ∑ x, p x * (Real.log (p x) - Real.log (Real.exp (-E x) / ∑ y, Real.exp (-E y))) :=
  kl_nonneg_gibbs p hp hp1 E

example (p q f : X → ℝ) (B : ℝ) (hf : ∀ x, |f x| ≤ B) :
    |∑ x, p x * f x - ∑ x, q x * f x| ≤ B * ∑ x, |p x - q x| :=
  abs_expect_sub_le p q f B hf

example (φ : ι → X → ℝ) (a0 : ℝ) (a θ : ι → ℝ) :
    gibbs (fun x => (a0 + ∑ j, a j * φ j x) + ∑ j, θ j * φ j x) =
      gibbs (fun x => (0 : ℝ) + ∑ j, (θ + a) j * φ j x) :=
  gibbs_energy_inSpan φ a0 a θ

example (φ : ι → X → ℝ) (h0 p : X → ℝ) (hp1 : ∑ x, p x = 1) (θh θ : ι → ℝ)
    (hm : ∀ j, ∑ x, p x * φ j x = ∑ x, gibbs (energy φ h0 θh) x * φ j x) :
    kl p (gibbs (energy φ h0 θ)) =
      kl p (gibbs (energy φ h0 θh)) + kl (gibbs (energy φ h0 θh)) (gibbs (energy φ h0 θ)) :=
  kl_pythagoras φ h0 p hp1 θh θ hm

example (φ : ι → X → ℝ) (h0 p : X → ℝ) (hp1 : ∑ x, p x = 1) (θo θh : ι → ℝ)
    (hρ : ∀ j, ∑ x, p x * φ j x = ∑ x, gibbs (energy φ (fun _ => 0) θo) x * φ j x) :
    kl p (gibbs (energy φ h0 θh)) - kl p (gibbs (energy φ (fun _ => 0) θo)) =
      kl (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh)) +
        (∑ x, p x * h0 x - ∑ x, gibbs (energy φ (fun _ => 0) θo) x * h0 x) :=
  excess_eq_kl_add φ h0 p hp1 θo θh hρ

example (φ : ι → X → ℝ) (h0 p : X → ℝ) (hp1 : ∑ x, p x = 1) (θo θh : ι → ℝ)
    (hσ : ∀ j, ∑ x, p x * φ j x = ∑ x, gibbs (energy φ h0 θh) x * φ j x) :
    kl p (gibbs (energy φ h0 θh)) - kl p (gibbs (energy φ (fun _ => 0) θo)) =
      (∑ x, p x * h0 x - ∑ x, gibbs (energy φ h0 θh) x * h0 x) -
        kl (gibbs (energy φ h0 θh)) (gibbs (energy φ (fun _ => 0) θo)) :=
  excess_eq_sub_kl φ h0 p hp1 θo θh hσ

example (φ : ι → X → ℝ) (h0 : X → ℝ) (θo θh : ι → ℝ) (B : ℝ) (hB : ∀ x, |h0 x| ≤ B)
    (hm : ∀ j, ∑ x, gibbs (energy φ (fun _ => 0) θo) x * φ j x =
      ∑ x, gibbs (energy φ h0 θh) x * φ j x) :
    0 ≤ kl (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh)) ∧
      kl (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh)) ≤
        expect (gibbs (energy φ (fun _ => 0) θo)) h0 - expect (gibbs (energy φ h0 θh)) h0 ∧
      expect (gibbs (energy φ (fun _ => 0) θo)) h0 - expect (gibbs (energy φ h0 θh)) h0 ≤
        2 * B :=
  excess_le_two_mul_of_realizable φ h0 θo θh B hB hm

end QuantumMachineLearningTests.QuantumBoltzmannTraining.ClassicalCalibrationRegression
