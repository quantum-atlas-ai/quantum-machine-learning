module

public import QuantumMachineLearning.QuantumParameterGeneration.Anticoncentration

/-!
# Shifted second-moment lower tails for the finite uniform record law

For `E X ≥ a`, `E X² ≤ v`, and `0 ≤ ε < a`, centering at the threshold
gives `P[X > ε] ≥ (a - ε)² / (v - 2*a*ε + ε²)`.  The proof uses finite
sums, nonnegative squares, and the existing finite Cauchy–Schwarz lemma.
It does not require `X` to be nonnegative or introduce a new probability law.

For the empirical uniform-law ℓ₁ error, the existing sharp mean lower bound
and the second-moment upper bound yield the full family
`P[X > θ*sqrt(v)/2] ≥ (1-θ)² / (4-2*θ+θ²)` for `0 ≤ θ < 1`.
At `θ = 1/2`, the lower bound is `1/13` at threshold `sqrt(v)/4`.
These are moment-based bounds for the empirical estimator, not a minimax
claim or a resolution of the original quantum-parameter-generation goal.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

private theorem sum_record_sub_sq {M T : ℕ}
    (X : (Fin T → Fin M) → ℝ) (c : ℝ) :
    (∑ f : Fin T → Fin M, (X f - c) ^ 2)
      = (∑ f : Fin T → Fin M, (X f) ^ 2)
        - (2 * c) * (∑ f : Fin T → Fin M, X f)
        + (M : ℝ) ^ T * c ^ 2 := by
  classical
  calc
    (∑ f : Fin T → Fin M, (X f - c) ^ 2)
        = ∑ f : Fin T → Fin M, ((X f) ^ 2 - (2 * c) * X f + c ^ 2) :=
      Finset.sum_congr rfl (fun f _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, card_recordSpace, Nat.cast_pow]

/-- A finite uniform-record lower tail with the threshold retained in the
second-moment denominator.  The hypotheses imply that the denominator is
strictly positive; no pointwise sign hypothesis on `X` is needed. -/
theorem recordProb_ge_shifted_second_moment {M T : ℕ} [NeZero M]
    {X : (Fin T → Fin M) → ℝ} {a v ε : ℝ}
    (hε : 0 ≤ ε) (hεa : ε < a)
    (hmean : a ≤ expRecord M T X)
    (hsecond : expRecord M T (fun f => (X f) ^ 2) ≤ v) :
    (a - ε) ^ 2 / (v - 2 * a * ε + ε ^ 2)
      ≤ recordProb M T {f : Fin T → Fin M | ε < X f} := by
  classical
  set N : ℝ := (M : ℝ) ^ T with hN
  set D : ℝ := v - 2 * a * ε + ε ^ 2 with hD
  set S : Finset (Fin T → Fin M) :=
    Finset.univ.filter (fun f => ε < X f) with hS
  have hNpos : 0 < N :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) T
  have ha : 0 < a := lt_of_le_of_lt hε hεa
  have hd : 0 < a - ε := sub_pos.mpr hεa
  have hmeanSum : a * N ≤ ∑ f : Fin T → Fin M, X f := by
    apply (le_div_iff₀ hNpos).mp
    exact hmean
  have hsecondSum : (∑ f : Fin T → Fin M, (X f) ^ 2) ≤ v * N := by
    apply (div_le_iff₀ hNpos).mp
    exact hsecond

  -- Positivity of the proposed denominator is derived, not assumed.
  have hvariance : a ^ 2 ≤ v := by
    have hcenter : 0 ≤ ∑ f : Fin T → Fin M, (X f - a) ^ 2 :=
      Finset.sum_nonneg (fun f _ => sq_nonneg _)
    rw [sum_record_sub_sq X a] at hcenter
    have hmul := mul_le_mul_of_nonneg_left hmeanSum
      (show 0 ≤ 2 * a by positivity)
    have hprod : 0 ≤ N * (v - a ^ 2) := by
      nlinarith [hcenter, hsecondSum, hmul]
    by_contra hnot
    have hneg : v - a ^ 2 < 0 := by linarith
    have hprodneg := mul_neg_of_pos_of_neg hNpos hneg
    linarith
  have hDlower : (a - ε) ^ 2 ≤ D := by
    rw [hD]
    nlinarith [hvariance]
  have hDpos : 0 < D := lt_of_lt_of_le (pow_pos hd 2) hDlower

  have hshiftMean : (a - ε) * N
      ≤ ∑ f : Fin T → Fin M, (X f - ε) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, card_recordSpace, Nat.cast_pow]
    nlinarith [hmeanSum]
  have hshiftSecond : (∑ f : Fin T → Fin M, (X f - ε) ^ 2) ≤ N * D := by
    rw [sum_record_sub_sq X ε]
    have hmul := mul_le_mul_of_nonneg_left hmeanSum
      (show 0 ≤ 2 * ε by positivity)
    rw [hD]
    nlinarith [hsecondSum, hmul]

  -- The complement contributes a nonpositive centered first moment.
  have hcompl : ∑ f ∈ Sᶜ, (X f - ε) ≤ 0 := by
    apply Finset.sum_nonpos
    intro f hf
    have hle : X f ≤ ε := by
      simpa only [Finset.mem_compl, hS, Finset.mem_filter,
        Finset.mem_univ, true_and, not_lt] using hf
    linarith
  have hsplit := Finset.sum_add_sum_compl S (fun f => X f - ε)
  have hpartial : (a - ε) * N ≤ ∑ f ∈ S, (X f - ε) := by
    linarith [hshiftMean, hcompl, hsplit]
  have hsmallnn : 0 ≤ (a - ε) * N := (mul_pos hd hNpos).le
  have hpartialnn : 0 ≤ ∑ f ∈ S, (X f - ε) := hsmallnn.trans hpartial
  have hpartialSq : ((a - ε) * N) ^ 2 ≤ (∑ f ∈ S, (X f - ε)) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hpartial hpartial hsmallnn hpartialnn
  have hcs : (∑ f ∈ S, (X f - ε)) ^ 2
      ≤ (S.card : ℝ) * ∑ f ∈ S, (X f - ε) ^ 2 := by
    simpa only [pow_two] using sum_sq_finset_le S (fun f => X f - ε)
  have hrestrictedSecond : (∑ f ∈ S, (X f - ε) ^ 2) ≤ N * D := by
    have hsplit2 := Finset.sum_add_sum_compl S (fun f => (X f - ε) ^ 2)
    have hnonneg : 0 ≤ ∑ f ∈ Sᶜ, (X f - ε) ^ 2 :=
      Finset.sum_nonneg (fun f _ => sq_nonneg _)
    linarith [hsplit2, hnonneg, hshiftSecond]
  have hchain : ((a - ε) * N) ^ 2 ≤ (S.card : ℝ) * (N * D) :=
    hpartialSq.trans (hcs.trans
      (mul_le_mul_of_nonneg_left hrestrictedSecond (Nat.cast_nonneg _)))
  have hcancel : ((a - ε) ^ 2 * N) * N ≤ ((S.card : ℝ) * D) * N := by
    nlinarith only [hchain]
  have hfinal : (a - ε) ^ 2 * N ≤ (S.card : ℝ) * D :=
    (mul_le_mul_iff_left₀ hNpos).mp hcancel
  have hprob : recordProb M T {f : Fin T → Fin M | ε < X f}
      = (S.card : ℝ) / N := by
    have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
        = (↑S : Set (Fin T → Fin M)) := by
      ext f
      simp [hS]
    rw [hset, recordProb_eq_card_finset]
  change (a - ε) ^ 2 / D ≤ _
  rw [hprob]
  exact (div_le_div_iff₀ hDpos hNpos).mpr hfinal

/-- The existing coordinate second-moment computation, factored into a
reusable bound on the empirical ℓ₁ second moment. -/
theorem exp_l1_sq_le {M T : ℕ} [NeZero M] [NeZero T] :
    expRecord M T (fun f =>
      (∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) ^ 2)
      ≤ ((M - 1 : ℕ) : ℝ) / (T : ℝ) := by
  classical
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hX
  set N : ℝ := (M : ℝ) ^ T with hN
  set v : ℝ := ((M - 1 : ℕ) : ℝ) / (T : ℝ) with hv
  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hNpos : 0 < N := pow_pos hMn T
  have hN0 : N ≠ 0 := hNpos.ne'
  have hsum2 : ∑ f : Fin T → Fin M, (X f) ^ 2 ≤ N * v := by
    have hper : ∀ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ i : Fin M,
          (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      intro f
      have hcs := ExplicitLaw.sum_sq_le_card_sum_sq
        (fun i : Fin M => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      rw [Finset.sum_congr rfl (fun i _ => sq_abs _)] at hcs
      exact hcs
    have hDi : ∀ i : Fin M, ∑ f : Fin T → Fin M,
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      intro i
      have hE := exp_sq_dev_eq (M := M) (T := T) i
      unfold expRecord at hE
      have h2 := (div_eq_iff hN0).mp hE
      rw [mul_comm] at h2
      exact h2
    have hstep1 : ∑ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
          (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      refine le_trans (Finset.sum_le_sum (fun f _ => hper f)) ?_
      rw [← Finset.mul_sum]
    have hstep2 : (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = (M : ℝ) * ∑ i : Fin M,
          N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      rw [Finset.sum_comm]
      exact congrArg ((M : ℝ) * ·) (Finset.sum_congr rfl (fun i _ => hDi i))
    refine le_trans hstep1 ?_
    rw [hstep2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_two, hv]
    field_simp
    exact le_rfl
  change (∑ f : Fin T → Fin M, (X f) ^ 2) / N ≤ v
  exact (div_le_iff₀ hNpos).mpr (by simpa only [mul_comm] using hsum2)

/-- Full relative-threshold family for the empirical ℓ₁ error under
`2 ≤ M ≤ T`.  Here `θ` is relative to the certified mean lower bound
`sqrt((M-1)/T)/2`, not to the unknown exact mean. -/
theorem l1_tail_shifted_theta {M T : ℕ} [NeZero M] [NeZero T]
    (hM2 : 2 ≤ M) (hTM : M ≤ T) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) ^ 2 / (4 - 2 * θ + θ ^ 2)
      ≤ recordProb M T {f : Fin T → Fin M |
        θ * ((1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)))
          < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  set v : ℝ := ((M - 1 : ℕ) : ℝ) / (T : ℝ) with hv
  set r : ℝ := (1 / 2) * Real.sqrt v with hr
  have hvpos : 0 < v := by
    rw [hv]
    apply div_pos
    · exact_mod_cast (by omega : (0 : ℕ) < M - 1)
    · exact Nat.cast_pos.mpr (NeZero.pos T)
  have hrpos : 0 < r := mul_pos (by norm_num) (Real.sqrt_pos.mpr hvpos)
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hrpos 2).ne'
  have hvr : v = 4 * r ^ 2 := by
    rw [hr]
    nlinarith [Real.sq_sqrt hvpos.le]
  have hden : 0 < 4 - 2 * θ + θ ^ 2 := by
    nlinarith [sq_nonneg (θ - 1)]
  have heps : 0 ≤ θ * r := mul_nonneg hθ0 hrpos.le
  have hepsr : θ * r < r := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hθ1 hrpos
  have hmean : r ≤ expRecord M T (fun f =>
      ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
    simpa only [hr, hv] using exp_l1_ge_sharp hM2 hTM
  have hsecond : expRecord M T (fun f =>
      (∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) ^ 2) ≤ v :=
    exp_l1_sq_le (M := M) (T := T)
  have h := recordProb_ge_shifted_second_moment heps hepsr hmean hsecond
  have hratio : (r - θ * r) ^ 2 / (v - 2 * r * (θ * r) + (θ * r) ^ 2)
      = (1 - θ) ^ 2 / (4 - 2 * θ + θ ^ 2) := by
    calc
      _ = (r ^ 2 * (1 - θ) ^ 2) / (r ^ 2 * (4 - 2 * θ + θ ^ 2)) := by
        rw [hvr]
        congr 1 <;> ring
      _ = _ := by
        field_simp [hr2, hden.ne']
  rw [hratio] at h
  exact h

/-- At half of the certified mean scale, the shifted denominator improves
the earlier unshifted `1/16` bound to `1/13`. -/
theorem l1_tail_shifted_half {M T : ℕ} [NeZero M] [NeZero T]
    (hM2 : 2 ≤ M) (hTM : M ≤ T) :
    (1 : ℝ) / 13 ≤ recordProb M T {f : Fin T → Fin M |
      (1 / 4) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
        < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  have h := l1_tail_shifted_theta hM2 hTM (θ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hconstant : (1 - (1 / 2 : ℝ)) ^ 2 / (4 - 2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2)
      = (1 : ℝ) / 13 := by norm_num
  have hthreshold : (1 / 2 : ℝ) * ((1 / 2) *
      Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)))
      = (1 / 4) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by ring
  rw [hconstant, hthreshold] at h
  exact h

end Qatlib.QuantumParameterGeneration
