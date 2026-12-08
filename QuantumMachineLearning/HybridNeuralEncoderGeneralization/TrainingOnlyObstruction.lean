module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A training-only obstruction for a hybrid encoder

Inputs are the one-hot vectors with the uniform law and fixed positive labels. The
network described here is a one-hidden-layer ReLU encoder followed by the exact
Pauli-Z score of one angle-encoded qubit, with all downstream parameters fixed.

-/

open scoped BigOperators

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The distinct inputs present in the training sample. -/
@[expose] public def seen {m N : ℕ} (sample : Fin N → Fin m) : Finset (Fin m) :=
  Finset.univ.image sample

/-- The input vector corresponding to atom `k`. -/
@[expose] public def oneHot {m : ℕ} (k : Fin m) (j : Fin m) : ℝ :=
  if j = k then 1 else 0

/-- The trained output weights of the ReLU layer, each between zero and `2π`. -/
@[expose] public noncomputable def weight {m N : ℕ} (sample : Fin N → Fin m)
    (j : Fin m) : ℝ :=
  if j ∈ seen sample then 0 else 2 * Real.pi

/-- All trainable output weights lie in the same interval, independently of the sample. -/
public theorem weight_mem_Icc {m N : ℕ} (sample : Fin N → Fin m) (j : Fin m) :
    weight sample j ∈ Set.Icc 0 (2 * Real.pi) := by
  have h : (0 : ℝ) ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  by_cases hj : j ∈ seen sample
  · exact ⟨by simp [weight, hj], by simpa [weight, hj] using h⟩
  · simp [weight, hj, h]

/-- The encoder angle, with width `m` and the fixed ReLU bias `-1/2`. -/
@[expose] public noncomputable def angle {m N : ℕ} (sample : Fin N → Fin m)
    (x : Fin m → ℝ) : ℝ :=
  ∑ j, weight sample j * max 0 (x j - 1 / 2)

/-- The two real amplitudes of the encoded qubit, squared and weighted by the
two Pauli-Z eigenvalues. -/
@[expose] public noncomputable def encodedQubitZ (θ : ℝ) : ℝ :=
  Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2

/-- The two Born masses of the one-qubit encoder sum to one. -/
public theorem encodedQubit_born_normalized (θ : ℝ) :
    Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (θ / 2)

/-- Computing the diagonal Pauli-Z observable gives the cosine of the angle. -/
public theorem encodedQubitZ_eq_cos (θ : ℝ) : encodedQubitZ θ = Real.cos θ := by
  unfold encodedQubitZ
  rw [← Real.cos_two_mul', show 2 * (θ / 2) = θ by ring]

/-- Exact Z expectation of a qubit reached by a Y rotation of the encoder angle. -/
@[expose] public noncomputable def score {m N : ℕ} (sample : Fin N → Fin m)
    (x : Fin m → ℝ) : ℝ :=
  encodedQubitZ (angle sample x)

/-- The bounded clipped absolute loss for positive labels. -/
@[expose] public noncomputable def positiveLoss (value : ℝ) : ℝ :=
  min 1 (|value - 1| / 2)

/-- The empirical risk on the given sequence, including any repeated atoms. -/
@[expose] public noncomputable def empiricalRisk {m N : ℕ} (sample : Fin N → Fin m) : ℝ :=
  (∑ i, positiveLoss (score sample (oneHot (sample i)))) / (N : ℝ)

/-- The population risk for a uniformly distributed one-hot input. -/
@[expose] public noncomputable def populationRisk {m N : ℕ} (sample : Fin N → Fin m) : ℝ :=
  (∑ j, positiveLoss (score sample (oneHot j))) / (m : ℝ)

/-- The number of distinct seen inputs is bounded by the sequence length. -/
public theorem seen_card_le {m N : ℕ} (sample : Fin N → Fin m) :
    (seen sample).card ≤ N := by
  simpa [seen] using Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := sample)

/-- At the one-hot inputs the angle is zero if seen and `π` otherwise. -/
public theorem angle_oneHot {m N : ℕ} (sample : Fin N → Fin m) (k : Fin m) :
    angle sample (oneHot k) = if k ∈ seen sample then 0 else Real.pi := by
  classical
  unfold angle
  rw [Finset.sum_eq_single k]
  · by_cases hk : k ∈ seen sample
    · simp [weight, oneHot, hk]
    · simp [weight, oneHot, hk]
      norm_num
      ring
  · intro j _ hne
    simp [oneHot, hne]
  · simp

/-- Even the entire encoder path from zero weights has constant angle on a neighbourhood
of a seen input: any scalar multiple of the fitted output weights makes the same angle. -/
public theorem scaled_angle_eq_zero_near_seen {m N : ℕ} (sample : Fin N → Fin m)
    (k : Fin m) (hk : k ∈ seen sample) (x : Fin m → ℝ)
    (hneighbour : ∀ j, j ≠ k → x j ≤ 1 / 2) (scale : ℝ) :
    (∑ j, (scale * weight sample j) * max 0 (x j - 1 / 2)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = k
  · subst j
    simp [weight, hk]
  · rw [max_eq_left (sub_nonpos.mpr (hneighbour j hj)), mul_zero]

/-- Exactly the unseen atoms incur unit loss. -/
public theorem loss_oneHot {m N : ℕ} (sample : Fin N → Fin m) (k : Fin m) :
    positiveLoss (score sample (oneHot k)) = if k ∈ seen sample then 0 else 1 := by
  unfold score
  rw [encodedQubitZ_eq_cos, angle_oneHot]
  by_cases hk : k ∈ seen sample
  · simp [positiveLoss, hk]
  · norm_num [positiveLoss, hk, Real.cos_pi]

/-- The fitted encoder interpolates every sample sequence. -/
public theorem empiricalRisk_eq_zero {m N : ℕ} (sample : Fin N → Fin m) :
    empiricalRisk sample = 0 := by
  unfold empiricalRisk
  have hm (i : Fin N) : sample i ∈ seen sample :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp_rw [loss_oneHot, ite_eq_left (hm _)]
  simp

/-- The fitted model misses at least a fraction `1 - N/m` of the uniform population. -/
public theorem populationRisk_lower {m N : ℕ} (sample : Fin N → Fin m) (hm : 0 < m) :
    1 - (N : ℝ) / (m : ℝ) ≤ populationRisk sample := by
  classical
  have hsum :
      (∑ j : Fin m, positiveLoss (score sample (oneHot j))) =
        (m : ℝ) - ((seen sample).card : ℝ) := by
    simp_rw [loss_oneHot]
    have heq (j : Fin m) :
        (if j ∈ seen sample then (0 : ℝ) else 1) =
          1 - (if j ∈ seen sample then (1 : ℝ) else 0) := by split <;> norm_num
    simp_rw [heq]
    rw [Finset.sum_sub_distrib]
    simp
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hc : ((seen sample).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast seen_card_le sample
  unfold populationRisk
  rw [hsum, sub_div, div_self (ne_of_gt hm')]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hc hm'.le) _

/-- The zero-displacement training example can have generalization gap at least one half. -/
public theorem gap_at_least_half {m N : ℕ} (sample : Fin N → Fin m)
    (hm : 0 < m) (hsize : 2 * N ≤ m) :
    1 / 2 ≤ populationRisk sample - empiricalRisk sample := by
  rw [empiricalRisk_eq_zero, sub_zero]
  refine le_trans ?_ (populationRisk_lower sample hm)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : (2 : ℝ) * (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsize
  have hdiv : (N : ℝ) / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hm').2 (by linarith)
  linarith

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
