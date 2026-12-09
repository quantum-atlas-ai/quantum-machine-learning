import QuantumMachineLearning.ShortPath.Clock
import QuantumMachineLearning.ShortPath.Completion

set_option autoImplicit false
set_option warningAsError true

open ShortPath
open scoped BigOperators

namespace L44Consumer

/-- At every legal guess, integer clamping and ranking give a uniformly accurate block. -/
theorem integerComparator (valid : Bool) (h : ℕ) (a v f h₀ j c : ℤ)
    (hv : 0 < v) (hh : 0 < h₀) (hf : 0 < f) (hj : a < v * j) :
    let k := fixedCode valid h
      (h₀ * (v * c - a) - (h₀ - f) * (v * j - a)) (f * (v * j - a))
    let V := if valid then min 1 (max 0
      (((c : ℝ) - ((a : ℝ) / v + (1 - (f : ℝ) / h₀) * ((j : ℝ) - (a : ℝ) / v))) /
        ((f : ℝ) / h₀ * ((j : ℝ) - (a : ℝ) / v)))) else 0
    0 ≤ k ∧ k ≤ (2 : ℤ) ^ h ∧
      0 ≤ V - uniformBlock h k.toNat ∧ V - uniformBlock h k.toNat < ((2 : ℝ) ^ h)⁻¹ :=
  candidate_block valid h a v f h₀ j c hv hh hf hj

/-- The compiler covers both an overflowing wrong guess and the off-slice amplitude. -/
theorem boundaryCases :
    potential true 0 (1 / 2) 1 2 = 1 ∧
    fixedCode true 3 (numerator 0 1 1 2 1 2) (denominator 0 1 1 1) = 8 ∧
    uniformBlock 3 8 = 1 ∧ potential false 0 (1 / 2) 1 2 = 0 ∧
    potential true 0 (1 / 2) 1 (1 / 2) = 0 := by
  refine ⟨saturates _ _ _ _ (by norm_num) (by norm_num) (by norm_num), ?_, ?_, rfl, ?_⟩
  · decide
  · rw [uniformBlock_eq _ _ (by decide)]
    norm_num
  · exact below_threshold _ _ _ _ (by norm_num) (by norm_num) (by norm_num [threshold])

/-- For every vector of possibly erroneous candidate reports, a verified optimum
from the correct candidate survives the final comparison. -/
theorem publicClock {X : Type*} [DecidableEq X] (E K M : ℕ) (s : ℝ)
    (valid : X → Bool) (score : X → ℕ) (fallback : X)
    (reports : Fin E → Fin 64 → Option X) (h₀ : valid fallback = true)
    (hpos : 0 < M) (hE : M ≤ E) (hs : s < (M : ℝ))
    (hmax : ∀ x, valid x = true → score x ≤ M) :
    Fintype.card (Fin E × Fin 64 × Fin K) = E * 64 * K ∧
    ∃ j : Fin E, j.val + 1 = M ∧ ∃ out ∈ verified s valid score fallback reports,
      valid out = true ∧ (∀ x ∈ verified s valid score fallback reports, score x ≤ score out) ∧
      ((∃ t : Fin 64, ∃ x, reports j t = some x ∧ valid x = true ∧ M ≤ score x) →
        score out = M) :=
  ⟨clock_slots E K, fixed_clock_coverage s valid score fallback reports M h₀ hpos hE hs hmax⟩

/-- The fixed 64 attempts suffice after whole-output error of at most 1/10. -/
theorem successAfterNoise (miss : ℕ → ℝ) (actual : ℝ)
    (hinit : miss 0 ≤ 1) (hstep : ∀ i < 64, miss (i + 1) ≤ miss i * (15 / 16))
    (hnoise : actual ≥ 1 - miss 64 - 1 / 10) :
    actual ≥ 2 / 3 :=
  fixed_restarts miss actual hinit hstep hnoise

/-- In the actual independent graph model, exponentially small annealed mass
implies exponentially small quenched mass except on exponentially few graphs. -/
theorem graphTail (m : ℕ) [Nonempty (Slice m)]
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (D α : ℝ)
    (hD : 0 < D) (hα : 0 < α) (hs : α ≤ 2 * D) (hμ : (m : ℝ) ^ 2 * p ≤ D * (2 * m)) :
    chance (erLaw (2 * m) p hp₀ hp₁)
      (fun g => Real.exp (-(α ^ 2 / (4 * D)) * m) <
        tailFraction g ((m : ℝ) ^ 2 * p + α * (2 * m))) ≤
      Real.exp (-(α ^ 2 / (4 * D)) * m) :=
  sparse_low_mass m p hp₀ hp₁ D α hD hα hs hμ

/-- The same unconditional cut-score tail threshold is valid for both shifts. -/
theorem shifts (m E I M μ₀ D κ : ℝ) (hm : 2 ≤ m) (hD : 0 < D) (hκ : 0 < κ)
    (hME : M ≤ E) (hE : E ≤ D * (2 * m)) (hI : κ * (2 * m) ≤ I)
    (hcompletion : I + (E - I) * (m / (2 * m - 1)) ≤ M)
    (hmean : |E * (m / (2 * m - 1)) - μ₀| ≤ κ * (2 * m) / 12) :
    let μ := E * (m / (2 * m - 1))
    μ < threshold μ (1 / 2) M ∧ μ < threshold 0 (κ / (12 * D)) M ∧
    μ₀ + κ / 12 * (2 * m) ≤ threshold μ (1 / 2) M ∧
    μ₀ + κ / 12 * (2 * m) ≤ threshold 0 (κ / (12 * D)) M := by
  have hn : 0 < 2 * m := by linarith
  have hI₀ : 0 ≤ I := (mul_pos hκ hn).le.trans hI
  have hgap := isolated_gap m E I M hm hI₀ hcompletion
  exact both_thresholds M _ μ₀ E D κ _ hD hκ hn hME hE (by linarith) hmean

/-- The separation bound applies to the literal G(2m,d/(2m−1)) model with
the S173 cut-score thresholds and public constants. -/
theorem fixedDegree (m : ℕ) (hm : 2 ≤ m) (d : ℝ) (hd : 0 < d)
    (hhalf : d / ((↑(2 * m) : ℝ) - 1) ≤ 1 / 2)
    (hp₀ : 0 ≤ d / ((↑(2 * m) : ℝ) - 1)) (hp₁ : d / ((↑(2 * m) : ℝ) - 1) ≤ 1) :
    let p := d / ((↑(2 * m) : ℝ) - 1)
    let D := 1 + ⌈d⌉₊
    let κ := d / (8 * (3 : ℝ) ^ (4 * D))
    let c := (κ / 12) ^ 2 / (4 * D)
    chance (erLaw (2 * m) p hp₀ hp₁) (fun g =>
      let μ := totalEdges g * ((m : ℝ) / (2 * m - 1))
      let τc := μ + (maxCut g - μ) / 2
      let τu := (1 - κ / (12 * D)) * maxCut g
      ¬ (μ < τc ∧ μ < τu ∧ tailFraction g τc ≤ Real.exp (-c * m) ∧
        tailFraction g τu ≤ Real.exp (-c * m))) ≤
      (d / 2 + 2 * d ^ 3) / (κ ^ 2 * (2 * m)) + (d / 2) / (2 * m) +
      ((d / 2) / ((κ / 12) ^ 2 * (2 * m)) + Real.exp (-c * m)) := by
  intro p D κ c
  have hc (μ M : ℝ) : threshold μ (1 / 2) M = μ + (M - μ) / 2 := by
    unfold threshold
    ring
  have hu (η M : ℝ) : threshold 0 η M = (1 - η) * M := by simp [threshold]
  simpa only [hc, hu, kappa] using fixed_degree_separation m hm d hd hhalf hp₀ hp₁

end L44Consumer

#print axioms ShortPath.potential_range
#print axioms ShortPath.correct_candidate
#print axioms ShortPath.below_threshold
#print axioms ShortPath.fixedCode_floor
#print axioms ShortPath.compareFlag_involutive
#print axioms ShortPath.uniformBlock_eq
#print axioms ShortPath.diagonal_error
#print axioms ShortPath.compiled_diagonal
#print axioms ShortPath.paddedLoop_eq
#print axioms ShortPath.public_binary_clock
#print axioms ShortPath.mixed_attempt
#print axioms ShortPath.fixed_clock_mass
#print axioms ShortPath.edge_mgf
#print axioms ShortPath.edge_tail
#print axioms ShortPath.crossEdges_card
#print axioms ShortPath.cylinder_probability
#print axioms ShortPath.isolated_probability
#print axioms ShortPath.isolated_conflict
#print axioms ShortPath.isolated_pair
#print axioms ShortPath.isolated_mean
#print axioms ShortPath.isolated_variance
#print axioms ShortPath.sparse_moments
#print axioms ShortPath.residual_bisection
#print axioms ShortPath.complete_isolated_edges
#print axioms ShortPath.uniform_cut_mean
#print axioms ShortPath.fixed_degree_separation
#print axioms ShortPath.sparse_strength
#print axioms ShortPath.sparse_drift
#print axioms ShortPath.sparse_gains
#print axioms ShortPath.exp_failure_le_inverse
#print axioms L44Consumer.integerComparator
#print axioms L44Consumer.boundaryCases
#print axioms L44Consumer.publicClock
#print axioms L44Consumer.successAfterNoise
#print axioms L44Consumer.graphTail
#print axioms L44Consumer.shifts
#print axioms L44Consumer.fixedDegree
