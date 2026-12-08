import QuantumMachineLearning.QuantumBoltzmannTraining.OperatorSteps

/-! Strict consumer for the operator-level algebra of Theorems 5, 6, 47 and Lemma 32 of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.OperatorStepsRegression

open Real Matrix
open QuantumMachineLearning.QuantumBoltzmannTraining.OperatorSteps

variable {n ι R : Type} [Fintype n] [DecidableEq n] [Fintype ι] [CommRing R]

example (η σh lη lh lσ : Matrix n n R) (P : ι → Matrix n n R) (c : ι → R) (d : R)
    (hlog : lh - lσ = ∑ k, c k • P k + d • (1 : Matrix n n R))
    (hmom : ∀ k, trace (η * P k) = trace (σh * P k)) (htr : trace η = trace σh) :
    trace (η * (lη - lσ)) = trace (η * (lη - lh)) + trace (σh * (lh - lσ)) :=
  pythagoras η σh lη lh lσ P c d hlog hmom htr

example (η ρ lη lρ lσ H0 : Matrix n n R) (β : R) (P : ι → Matrix n n R) (c : ι → R) (d : R)
    (hlog : lρ - lσ = β • H0 + (∑ k, c k • P k + d • (1 : Matrix n n R)))
    (hmom : ∀ k, trace (η * P k) = trace (ρ * P k)) (htr : trace η = trace ρ) :
    trace (η * (lη - lσ)) - trace (η * (lη - lρ)) =
      trace (ρ * (lρ - lσ)) + β * (trace (η * H0) - trace (ρ * H0)) :=
  excess_first_form η ρ lη lρ lσ H0 β P c d hlog hmom htr

example (η σ lη lρ lσ H0 : Matrix n n R) (β : R) (P : ι → Matrix n n R) (c : ι → R) (d : R)
    (hlog : lρ - lσ = β • H0 + (∑ k, c k • P k + d • (1 : Matrix n n R)))
    (hmom : ∀ k, trace (η * P k) = trace (σ * P k)) (htr : trace η = trace σ) :
    trace (η * (lη - lσ)) - trace (η * (lη - lρ)) =
      β * (trace (η * H0) - trace (σ * H0)) - trace (σ * (lσ - lρ)) :=
  excess_second_form η σ lη lρ lσ H0 β P c d hlog hmom htr

example (ρ σ lρ lσ : Matrix n n R) :
    trace (ρ * (lρ - lσ)) + trace (σ * (lσ - lρ)) = trace ((ρ - σ) * (lρ - lσ)) :=
  rel_add_rel ρ σ lρ lσ

example {gAg nAg2 g2 s L A2 γ : ℝ} (hg : s * g2 ≤ gAg) (hA : nAg2 ≤ A2 * g2) (hg2 : 0 ≤ g2)
    (hγ : 0 ≤ γ) (hL : 0 < L) (hA2 : 0 < A2) (hstep : γ ≤ s / (L * A2)) :
    -γ * gAg + L * γ ^ 2 / 2 * nAg2 ≤ -(γ * s / 2) * g2 :=
  descent_step hg hA hg2 hγ hL hA2 hstep

example (a w : ι → ℝ) (m : ℝ) (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, m ≤ w i) :
    m * ∑ i, a i ≤ ∑ i, a i * w i := weighted_sum_ge a w m ha hw

example [Nonempty ι] (E : ι → ℝ) {β Emin Emax : ℝ} (hβ : 0 ≤ β) (hlo : ∀ i, Emin ≤ E i)
    (hhi : ∀ i, E i ≤ Emax) (i : ι) :
    exp (-(β * (Emax - Emin))) / (Fintype.card ι : ℝ) ≤
      exp (-(β * E i)) / ∑ k, exp (-(β * E k)) := gibbs_weight_ge E hβ hlo hhi i

example {x y t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) * x + t * y ≤ max x y := mix_le_max h0 h1

example {ct ch k v N g : ℝ} (hch : 0 ≤ ch) (hv : v ≤ g) (hN : N ≤ g) :
    ct * g + 2 * ch * sqrt k * (v + N) ≤ g * (ct + 4 * ch * sqrt k) := thm47_coarse hch hv hN

end QuantumMachineLearningTests.QuantumBoltzmannTraining.OperatorStepsRegression
