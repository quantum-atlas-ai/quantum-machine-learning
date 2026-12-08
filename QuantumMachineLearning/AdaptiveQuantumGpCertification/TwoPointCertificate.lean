module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false
set_option warningAsError true

/-!

# Two-point regularized posterior certificate

Exact rational identities for one fidelity pair under `A = K + s I`.
The symmetric family has an identically zero posterior mean and variance
`a / (2 + a)`. A transcript predicate controls that variance conditionally
on an explicit ball around the empirical off-diagonal. The module does not
prove a Bernoulli tail, optional stopping, or a uniform guarantee over all
legal kernels.
-/

namespace QuantumMachineLearning.AdaptiveQuantumGpCertification

/-- Determinant of the regularized two-by-two fidelity block. -/
def regDet (a s : ℚ) : ℚ := (1 + s) ^ 2 - a ^ 2

/-- First coordinate of `A⁻¹ y`. -/
def alpha0 (a s y0 y1 : ℚ) : ℚ := ((1 + s) * y0 - a * y1) / regDet a s

/-- Second coordinate of `A⁻¹ y`. -/
def alpha1 (a s y0 y1 : ℚ) : ℚ := (-a * y0 + (1 + s) * y1) / regDet a s

/-- Posterior mean `kᵀ A⁻¹ y` for a cross row `(p, q)`. -/
def mu (a s y0 y1 p q : ℚ) : ℚ :=
  p * alpha0 a s y0 y1 + q * alpha1 a s y0 y1

/-- Quadratic form `kᵀ A⁻¹ k`. -/
def quad (a s p q : ℚ) : ℚ :=
  ((1 + s) * (p ^ 2 + q ^ 2) - 2 * a * p * q) / regDet a s

/-- Latent posterior variance `1 - kᵀ A⁻¹ k`, without the known observation noise. -/
def posteriorVariance (a s p q : ℚ) : ℚ := 1 - quad a s p q

/-- Larger eigenvalue of `A(a, 1)`. -/
def lambdaMax (a : ℚ) : ℚ := 2 + a

/-- Smaller eigenvalue of `A(a, 1)`. -/
def lambdaMin (a : ℚ) : ℚ := 2 - a

/-- Empirical off-diagonal from `h` successes in `n` shots. -/
def kernelHat (h n : ℕ) : ℚ := (h : ℚ) / (n : ℚ)

/-- Conditional variance modulus `2t / (λ_max(â) - t) / λ_max(â)`. -/
def varianceCertificate (hat t : ℚ) : ℚ :=
  2 * t / ((lambdaMax hat - t) * lambdaMax hat)

/-- Stopping predicate. It reads the transcript and the declared radius only. -/
structure TranscriptStop (h n : ℕ) (t ε : ℚ) : Prop where
  n_pos : 0 < n
  h_le : h ≤ n
  t_nonneg : 0 ≤ t
  t_le_hat : t ≤ kernelHat h n
  hat_nonneg : 0 ≤ kernelHat h n
  hat_le_one : kernelHat h n ≤ 1
  ball_invertible : kernelHat h n + t < 2
  lambda_max_slack : 0 < lambdaMax (kernelHat h n) - t
  eps_nonneg : 0 ≤ ε
  certificate_le : varianceCertificate (kernelHat h n) t ≤ ε

/-- On the symmetric family the regularized determinant factors. -/
lemma sym_regDet (a : ℚ) : regDet a 1 = lambdaMin a * lambdaMax a := by
  simp only [regDet, lambdaMin, lambdaMax]
  ring

/-- The symmetric posterior mean is identically zero whenever `A` is invertible. -/
theorem sym_mu_zero (a : ℚ) (h2 : a ≠ 2) (hm2 : a ≠ -2) :
    mu a 1 1 (-1) 1 1 = 0 := by
  simp only [mu, alpha0, alpha1, regDet]
  have hdet : (1 + (1 : ℚ)) ^ 2 - a ^ 2 ≠ 0 := by
    have hfac : (1 + (1 : ℚ)) ^ 2 - a ^ 2 = (2 - a) * (2 + a) := by ring
    rw [hfac]
    refine mul_ne_zero ?_ ?_
    · intro hzero
      apply h2
      linarith [hzero]
    · intro hzero
      apply hm2
      linarith [hzero]
  field_simp [hdet]
  ring

/-- The symmetric posterior variance is the rational function `a / λ_max`. -/
theorem sym_variance_closed (a : ℚ) (h2 : a ≠ 2) (hm2 : a ≠ -2) :
    posteriorVariance a 1 1 1 = a / lambdaMax a := by
  simp only [posteriorVariance, quad, regDet, lambdaMax]
  have hnum : (1 + (1 : ℚ)) * ((1 : ℚ) ^ 2 + 1 ^ 2) - 2 * a * 1 * 1 = 2 * (2 - a) := by ring
  have hfac : (1 + (1 : ℚ)) ^ 2 - a ^ 2 = (2 - a) * (2 + a) := by ring
  rw [hnum, hfac]
  have hmin : (2 - a) ≠ 0 := by
    intro hzero
    apply h2
    linarith [hzero]
  have hmax : (2 + a) ≠ 0 := by
    intro hzero
    apply hm2
    linarith [hzero]
  field_simp [hmin, hmax]
  ring

/-- Moving the symmetric off-diagonal from `0` to `1/2` does not move the mean. -/
theorem sym_mean_shift_zero :
    mu (1 / 2) 1 1 (-1) 1 1 - mu 0 1 1 (-1) 1 1 = 0 := by
  simp only [mu, alpha0, alpha1, regDet]
  norm_num

/-- The same move changes the latent variance by exactly `1/5`. -/
theorem sym_variance_shift :
    posteriorVariance (1 / 2) 1 1 1 - posteriorVariance 0 1 1 1 = 1 / 5 := by
  simp only [posteriorVariance, quad, regDet]
  norm_num

/-- The rank-one score is positive where the symmetric mean response vanishes. -/
theorem rank_one_score_misses_symmetric_mean :
    |alpha0 0 1 1 (-1) * alpha1 0 1 1 (-1)| = 1 / 4 ∧
      mu (1 / 2) 1 1 (-1) 1 1 - mu 0 1 1 (-1) 1 1 = 0 ∧
      posteriorVariance (1 / 2) 1 1 1 - posteriorVariance 0 1 1 1 = 1 / 5 := by
  simp only [alpha0, alpha1, mu, posteriorVariance, quad, regDet]
  norm_num

/-- A pure cross-row change moves the mean while the training block stays fixed. -/
theorem cross_row_mean_shift :
    mu 0 1 1 0 (1 / 2) 0 - mu 0 1 1 0 0 0 = 1 / 4 := by
  simp only [mu, alpha0, alpha1, regDet]
  norm_num

/-- Difference of the closed variance function, before specializing to eigenvalues. -/
lemma variance_ratio_diff (a b : ℚ) (ha : lambdaMax a ≠ 0) (hb : lambdaMax b ≠ 0) :
    a / lambdaMax a - b / lambdaMax b =
      2 * (a - b) / (lambdaMax a * lambdaMax b) := by
  unfold lambdaMax at *
  field_simp [ha, hb]
  ring

/-- Conditional modulus of `a/λ_max` on a ball with `λ_max(â) - t > 0`. -/
theorem variance_ratio_ball (a hat t : ℚ) (ht : 0 ≤ t) (hball : |a - hat| ≤ t)
    (hslack : 0 < lambdaMax hat - t) :
    |a / lambdaMax a - hat / lambdaMax hat| ≤
      2 * t / ((lambdaMax hat - t) * lambdaMax hat) := by
  have ha_ge : hat - t ≤ a := by
    rcases abs_le.mp hball with ⟨hlo, _⟩
    linarith [hlo]
  have ha_le_shift : a - hat ≤ t := by
    rcases abs_le.mp hball with ⟨_, hhi⟩
    linarith [hhi]
  have hmax_hat_pos : 0 < lambdaMax hat := by
    have hslack' : 0 < 2 + hat - t := by simpa [lambdaMax] using hslack
    have : 0 < 2 + hat := by linarith [hslack', ht]
    simpa [lambdaMax] using this
  have hmax_a_pos : 0 < lambdaMax a := by
    have hge : 2 + hat - t ≤ 2 + a := by linarith [ha_ge]
    have hslack' : 0 < 2 + hat - t := by simpa [lambdaMax] using hslack
    have : 0 < 2 + a := by linarith [hge, hslack']
    simpa [lambdaMax] using this
  have hmax_a_ge : lambdaMax hat - t ≤ lambdaMax a := by
    simpa [lambdaMax] using (show 2 + hat - t ≤ 2 + a by linarith [ha_ge])
  have hshift_nonneg : 0 ≤ a - hat + t := by linarith [ha_ge]
  have hdiff :=
    variance_ratio_diff a hat (ne_of_gt hmax_a_pos) (ne_of_gt hmax_hat_pos)
  rw [hdiff]
  refine abs_le.mpr ?_
  constructor
  · have hgap :
        (a - hat) * (lambdaMax hat - t) + t * lambdaMax a =
          lambdaMax hat * (a - hat + t) := by
      simp only [lambdaMax]
      ring
    have hbase : 0 ≤ (a - hat) * (lambdaMax hat - t) + t * lambdaMax a := by
      rw [hgap]
      exact mul_nonneg (le_of_lt hmax_hat_pos) hshift_nonneg
    have hdiff_nonneg :
        0 ≤ 2 * (a - hat) * ((lambdaMax hat - t) * lambdaMax hat) -
          (-(2 * t) * (lambdaMax a * lambdaMax hat)) := by
      have heq :
          2 * (a - hat) * ((lambdaMax hat - t) * lambdaMax hat) -
            (-(2 * t) * (lambdaMax a * lambdaMax hat)) =
            (2 * lambdaMax hat) *
              ((a - hat) * (lambdaMax hat - t) + t * lambdaMax a) := by
        simp only [lambdaMax]
        ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hmax_hat_pos)) hbase
    have hnum :
        -(2 * t) * (lambdaMax a * lambdaMax hat) ≤
          2 * (a - hat) * ((lambdaMax hat - t) * lambdaMax hat) := by
      linarith [hdiff_nonneg]
    have hdenL : 0 < (lambdaMax hat - t) * lambdaMax hat := mul_pos hslack hmax_hat_pos
    have hdenR : 0 < lambdaMax a * lambdaMax hat := mul_pos hmax_a_pos hmax_hat_pos
    -- `abs_le` negates the whole quotient. This library states `(-a) / b = -(a / b)`.
    rw [← neg_div]
    exact (div_le_div_iff₀ hdenL hdenR).mpr hnum
  · have hstep1 : (a - hat) * (lambdaMax hat - t) ≤ t * (lambdaMax hat - t) :=
      mul_le_mul_of_nonneg_right ha_le_shift (le_of_lt hslack)
    have hstep2 : t * (lambdaMax hat - t) ≤ t * lambdaMax a :=
      mul_le_mul_of_nonneg_left hmax_a_ge ht
    have hcore : (a - hat) * (lambdaMax hat - t) ≤ t * lambdaMax a :=
      le_trans hstep1 hstep2
    have hfactor : 0 ≤ 2 * lambdaMax hat :=
      mul_nonneg (by norm_num) (le_of_lt hmax_hat_pos)
    have hmul :
        (a - hat) * (lambdaMax hat - t) * (2 * lambdaMax hat) ≤
          t * lambdaMax a * (2 * lambdaMax hat) :=
      mul_le_mul_of_nonneg_right hcore hfactor
    have hnum :
        2 * (a - hat) * ((lambdaMax hat - t) * lambdaMax hat) ≤
          2 * t * (lambdaMax a * lambdaMax hat) := by
      have heqL :
          2 * (a - hat) * ((lambdaMax hat - t) * lambdaMax hat) =
            (a - hat) * (lambdaMax hat - t) * (2 * lambdaMax hat) := by
        simp only [lambdaMax]
        ring
      have heqR :
          2 * t * (lambdaMax a * lambdaMax hat) =
            t * lambdaMax a * (2 * lambdaMax hat) := by
        simp only [lambdaMax]
        ring
      linarith [hmul, heqL, heqR]
    have hdenL : 0 < lambdaMax a * lambdaMax hat := mul_pos hmax_a_pos hmax_hat_pos
    have hdenR : 0 < (lambdaMax hat - t) * lambdaMax hat := mul_pos hslack hmax_hat_pos
    exact (div_le_div_iff₀ hdenL hdenR).mpr hnum

/-- Under the transcript predicate and `|a - â| ≤ t`, the symmetric errors meet `ε`.

The same hypotheses keep `λ_min(A(a))` and `λ_max(A(a))` positive. The
probability of the radius event, optional stopping, and every other kernel
remain outside this theorem. -/
theorem transcript_stop_controls_symmetric_family (h n : ℕ) (t ε a : ℚ)
    (hs : TranscriptStop h n t ε) (hball : |a - kernelHat h n| ≤ t) :
    |mu a 1 1 (-1) 1 1 - mu (kernelHat h n) 1 1 (-1) 1 1| = 0 ∧
      |posteriorVariance a 1 1 1 - posteriorVariance (kernelHat h n) 1 1 1| ≤ ε ∧
      0 < lambdaMin a ∧ 0 < lambdaMax a := by
  set hat : ℚ := kernelHat h n
  have ht : 0 ≤ t := hs.t_nonneg
  have hhat : 0 ≤ hat := hs.hat_nonneg
  have ht_le : t ≤ hat := hs.t_le_hat
  have hinvert : hat + t < 2 := hs.ball_invertible
  have ha_ge : hat - t ≤ a := by
    rcases abs_le.mp hball with ⟨hlo, _⟩
    linarith [hlo]
  have ha_le : a ≤ hat + t := by
    rcases abs_le.mp hball with ⟨_, hhi⟩
    linarith [hhi]
  have ha2 : a ≠ 2 := ne_of_lt (lt_of_le_of_lt ha_le hinvert)
  have ham2 : a ≠ -2 := by
    have hlt : -2 < a := by linarith [ha_ge, ht_le, hhat]
    exact ne_of_gt hlt
  have hhat2 : hat ≠ 2 := by
    have hlt : hat < 2 := by linarith [hinvert, ht]
    exact ne_of_lt hlt
  have hhatm2 : hat ≠ -2 := by
    have hlt : -2 < hat := by linarith [hhat]
    exact ne_of_gt hlt
  have hmu_a : mu a 1 1 (-1) 1 1 = 0 := sym_mu_zero a ha2 ham2
  have hmu_hat : mu hat 1 1 (-1) 1 1 = 0 := sym_mu_zero hat hhat2 hhatm2
  have hv_a : posteriorVariance a 1 1 1 = a / lambdaMax a := sym_variance_closed a ha2 ham2
  have hv_hat : posteriorVariance hat 1 1 1 = hat / lambdaMax hat :=
    sym_variance_closed hat hhat2 hhatm2
  have hmin_pos : 0 < lambdaMin a := by
    have : 0 < 2 - a := by linarith [ha_le, hinvert]
    simpa [lambdaMin] using this
  have hmax_pos : 0 < lambdaMax a := by
    have hslack' : 0 < 2 + hat - t := by simpa [lambdaMax] using hs.lambda_max_slack
    have : 0 < 2 + a := by linarith [ha_ge, hslack']
    simpa [lambdaMax] using this
  refine ⟨?_, ?_, hmin_pos, hmax_pos⟩
  · rw [hmu_a, hmu_hat, sub_zero, abs_zero]
  · rw [hv_a, hv_hat]
    exact le_trans (variance_ratio_ball a hat t ht hball hs.lambda_max_slack) hs.certificate_le

/-- The printed plug-in factor `1 + 3x` fails when a zero weight becomes positive. -/
theorem plug_in_multiplier_step_fails :
    let a1 : ℚ := 1
    let a2 : ℚ := 0
    let b1 : ℚ := 1
    let b2 : ℚ := 1 / 100
    let s1 : ℚ := 1
    let t1 : ℚ := 1
    let t2 : ℚ := 1 / 10
    let x : ℚ := 1 / 100
    let Z : ℚ := s1
    let Zhat : ℚ := t1 + t2
    s1 ^ 2 = a1 ∧ t1 ^ 2 = b1 ∧ t2 ^ 2 = b2 ∧
      |a1 - b1| ≤ x * a1 ∧ |a2 - b2| ≤ x * a1 ∧ x ≤ (1 : ℚ) / 2 ∧ 0 < a1 ∧
      Zhat * (a1 / t1 + a2 / t2) > (1 + 3 * x) * Z ^ 2 := by
  dsimp
  norm_num

end QuantumMachineLearning.AdaptiveQuantumGpCertification
