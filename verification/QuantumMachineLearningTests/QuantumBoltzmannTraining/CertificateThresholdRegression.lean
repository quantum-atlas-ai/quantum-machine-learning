import QuantumMachineLearning.QuantumBoltzmannTraining.CertificateThreshold

/-! Strict consumer for the round-50 certificate threshold (the research draft):
the abstract core (`CertSetup`, `residual`, `Good`, `Certifies`, `cert_sound`, `cert_sufficient`,
`cert_exists`), the moment range of the `η`-ball (`ball_upper`, `ball_lower`), the arithmetic core of
the repelling device (`repel_up`, `repel_down`) and the bridge back to certificates
(`not_certifies_of_upper`). Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.CertificateThresholdRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example {m : ℕ} {S : Type} (TD : S → S → ℝ) (μ : S → Fin m → ℝ) (target : S) (truth : S → S)
    (device : S → S) (η ε : ℝ) (td_triangle : ∀ a b c, TD a c ≤ TD a b + TD b c)
    (td_symm : ∀ a b, TD a b = TD b a) (moment_le : ∀ a b j, |μ a j - μ b j| ≤ 2 * TD a b)
    (moment_bound : ∀ σ j, |μ σ j| ≤ 1) (valid : ∀ θ, TD (device θ) (truth θ) ≤ η) :
    CertSetup m S :=
  { TD, μ, target, truth, device, η, ε, td_triangle, td_symm, moment_le, moment_bound, valid }

example {m : ℕ} {S : Type} (h : CertSetup m S) (σ : S) (j : Fin m) :
    h.residual σ j = |h.μ σ j - h.μ h.target j| := rfl

example {m : ℕ} {S : Type} (h : CertSetup m S) (σ : S) :
    h.Good σ = ∀ j : Fin m, h.residual σ j ≤ h.ε := rfl

example {m : ℕ} {S : Type} (h : CertSetup m S) (θ : S) :
    h.Certifies θ = ∀ σ, h.TD σ (h.device θ) ≤ h.η → h.Good σ := rfl

example {m : ℕ} {S : Type} (h : CertSetup m S) {θ : S} (hc : h.Certifies θ) :
    h.Good (h.truth θ) :=
  h.cert_sound hc

example {m : ℕ} {S : Type} (h : CertSetup m S) {θ : S} (hη : 0 ≤ h.η)
    (hr : ∀ j, h.residual (h.device θ) j ≤ h.ε - 2 * h.η) : h.Certifies θ :=
  h.cert_sufficient hη hr

example {m : ℕ} {S : Type} (h : CertSetup m S) {θ : S} (hη : 0 ≤ h.η)
    (hr : ∀ j, h.residual (h.truth θ) j ≤ h.ε - 4 * h.η) : h.Certifies θ :=
  h.cert_exists hη hr

example {m : ℕ} {S : Type} (h : CertSetup m S) {σ τ : S} {j : Fin m} (hη : 0 ≤ h.η)
    (ht : h.TD σ τ ≤ h.η) :
    h.μ σ j ≤ min 1 (h.μ τ j + 2 * h.η) :=
  h.ball_upper hη ht

example {m : ℕ} {S : Type} (h : CertSetup m S) {σ τ : S} {j : Fin m} (hη : 0 ≤ h.η)
    (ht : h.TD σ τ ≤ h.η) :
    max (-1) (h.μ τ j - 2 * h.η) ≤ h.μ σ j :=
  h.ball_lower hη ht

example {a x η ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hηε : ε / 4 < η)
    (ha : |a| ≤ 1) (ha2 : ε < 1 - |a|) (hx : |x| ≤ 1) (hax : 0 < x - a)
    (w : ℝ) (hw : w = min η ((1 - x) / 2)) :
    a + ε < min 1 (x + 2 * w + 2 * min η ((1 + x) / 2 + w)) :=
  CertSetup.repel_up hε hε1 hη hηε ha ha2 hx hax w hw

example {a x η ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hηε : ε / 4 < η)
    (ha : |a| ≤ 1) (ha2 : ε < 1 - |a|) (hx : |x| ≤ 1) (hax : x - a ≤ 0)
    (w : ℝ) (hw : w = min η ((1 + x) / 2)) :
    max (-1) (x - 2 * w - 2 * min η ((1 - x) / 2 + w)) < a - ε :=
  CertSetup.repel_down hε hε1 hη hηε ha ha2 hx hax w hw

example {m : ℕ} {S : Type} (h : CertSetup m S) {θ : S} {j : Fin m} (hη : 0 ≤ h.η)
    (hreach : h.μ h.target j + h.ε < min 1 (h.μ (h.device θ) j + 2 * h.η))
    (hach : ∃ σ : S, h.TD σ (h.device θ) ≤ h.η ∧
      h.μ σ j = min 1 (h.μ (h.device θ) j + 2 * h.η)) :
    ¬ h.Certifies θ :=
  h.not_certifies_of_upper hη hreach hach

end QuantumMachineLearningTests.QuantumBoltzmannTraining.CertificateThresholdRegression
