import QuantumMachineLearning.QuantumParameterGeneration.Anticoncentration
import QuantumMachineLearning.QuantumParameterGeneration.SparseCover
import QuantumMachineLearning.QuantumParameterGeneration.AnsatzLipschitz
/-! Independent full-type consumers of the partial intake endpoints.
These keep general parameters and the actual record/readout expressions visible.
They do not certify original G5/G10/G11, a sampler, or full machine costs. -/

set_option autoImplicit false
open Qatlib.QuantumParameterGeneration
open scoped BigOperators

example (M T : ℕ) [NeZero M] [NeZero T] (i : Fin M) :
    expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) =
      ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) :=
  exp_sq_dev_eq M T i

example (M T : ℕ) (hM : 2 ≤ M) (hT : M ≤ T) :
    (1 / (16 * Real.sqrt 2)) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤
      expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) ∧
    expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) ≤
      Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
  have : NeZero M := ⟨by omega⟩
  have : NeZero T := ⟨by omega⟩
  exact ⟨exp_l1_ge hM hT, exp_l1_le M T⟩

example {M T : ℕ} [NeZero M] [NeZero T] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hT : ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) ≤ (T : ℝ)) :
    recordProb M T {f | ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} ≤ δ :=
  risk_budget_sufficient hε hδ hT

-- The sampling budget is a hypothesis, not a necessity conclusion.
example {M T : ℕ} [NeZero M] [NeZero T] {ε δ : ℝ}
    (hT : ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) ≤ (T : ℝ))
    {k : ℕ} (w : Fin k → Fin M) (hcover : ∀ i : Fin M, ∃ t : Fin k, w t = i) :
    ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) + 2 * (M : ℝ) ≤
      (T : ℝ) + (k : ℝ) + (M : ℝ) :=
  pipeline_cost_contract hT w hcover

example {M p : ℕ} {L : ℝ} (hL : (1 : ℝ) ≤ L)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ L * d)
    (hcover : ∀ b : Fin M → Bool, ∃ φ : Fin p → ℝ,
      (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M b i| ≤ 1 / 4) :
    2 ^ M ≤ (2 * Nat.ceil (2 * L)) ^ p :=
  packing_separation hL hlip hcover

example {M p : ℕ} (hp : 0 < p) (hMp : M ≤ 3 ^ p) :
    ∃ A : (Fin p → ℝ) → (Fin M → ℝ),
      (∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
        ∑ i, |A φ i - A φ' i| ≤ 16 * d) ∧
      (∀ m : Fin M, ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
        A φ = cornerVec M (fun i' => i' = m)) :=
  sparse_cover_exists hp hMp

-- This exact binomial bound is not a uniform Theta(k log M) statement.
example {M p k : ℕ} (hk : 0 < k)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ (16 * k) * d)
    (hcover : ∀ s : Finset (Fin M), s.card = k → ∃ φ : Fin p → ℝ,
      (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M (fun i' => i' ∈ s) i| ≤ 1 / 4) :
    Nat.choose M k ≤ (64 * k) ^ p :=
  ksparse_cover_sixfold hk hlip hcover

example {p : ℕ} (n : ℕ) (ι : Fin p → Fin n) :
    ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ o, |(circuitState p (fun k t => ryTensorGate (ι k) t) (zeroState n) θ o) ^ 2 -
        (circuitState p (fun k t => ryTensorGate (ι k) t) (zeroState n) θ' o) ^ 2| ≤
        ((p : ℕ) : ℝ) * d :=
  ryTensor_born_lipschitz n ι

example {M T : ℕ} [NeZero M]
    (E : Set (Fin T → Fin M)) [DecidablePred (· ∈ E)] :
    simProb E = recordProb M T E :=
  simProb_eq_recordProb E
