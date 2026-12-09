module

public import QuantumMachineLearning.ShortPath.Isolation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ShortPath

noncomputable section

/-- The total number of present edges in the labeled graph. -/
def totalEdges {n : ℕ} (g : Edge n → Bool) : ℝ := edgeCountOn Finset.univ g

/-- The actual maximum over the balanced cut scores of the same graph. -/
def maxCut {m : ℕ} (g : Edge (2 * m) → Bool) : ℝ :=
  (Finset.univ.image (cutScore g)).max' (Finset.univ_nonempty.image _)

/-- No balanced cut can score more than the edge count of the graph. -/
theorem maxCut_le_edges {m : ℕ} (g : Edge (2 * m) → Bool) : maxCut g ≤ totalEdges g := by
  classical
  apply Finset.max'_le
  intro c hc
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intro e _ _
    cases g e <;> simp)

/-- The graph has n(n−1)/2 potential edges. -/
theorem edge_card_real (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hc : Fintype.card (Edge n) = n.choose 2 := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hnat : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hreal : (n.choose 2 : ℝ) * 2 = (↑(n * (n - 1)) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at hreal
  rw [hc]
  linarith only [hreal]

/-- The report's isolated-edge density constant for a public integer D. -/
def kappa (d : ℝ) (D : ℕ) : ℝ := d / (8 * (3 : ℝ) ^ (4 * D))

/-- The no-extra-edge factor at rate d/(n−1) stays above exp(−4d). -/
theorem survival_bound (n : ℕ) (hn : 2 ≤ n) (d : ℝ) (hd : 0 < d)
    (hhalf : d / ((n : ℝ) - 1) ≤ 1 / 2) :
    Real.exp (-4 * d) ≤ (1 - d / ((n : ℝ) - 1)) ^ (2 * (n - 2)) := by
  let ρ := d / ((n : ℝ) - 1)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 1 := by linarith
  have hp : 0 < ρ := div_pos hd hden
  change ρ ≤ 1 / 2 at hhalf
  have hp' : 0 < 1 - ρ := by linarith
  have hlog : -2 * ρ ≤ Real.log (1 - ρ) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp')
    have hinv : 1 / (1 - ρ) ≤ 1 + 2 * ρ := by
      apply (div_le_iff₀ hp').2
      nlinarith only [mul_nonneg hp.le (show 0 ≤ 1 - 2 * ρ by linarith)]
    rw [← one_div]
    linarith only [hinv]
  change Real.exp (-4 * d) ≤ (1 - ρ) ^ (2 * (n - 2))
  rw [← Real.exp_log hp', ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hnρ : ((n : ℝ) - 1) * ρ = d := by dsimp [ρ]; field_simp
  have hcast : (↑(2 * (n - 2)) : ℝ) = 2 * ((n : ℝ) - 2) := by
    simp [Nat.cast_sub hn]
  rw [hcast]
  have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * ((n : ℝ) - 2) by linarith)
  nlinarith only [hs, hnρ, hp]

/-- The denominator in the explicit density constant is large enough to
absorb the exponential isolation factor. -/
theorem isolation_constant (d : ℝ) (D : ℕ) (hdD : d ≤ (D : ℝ)) :
    ((3 : ℝ) ^ (4 * D))⁻¹ ≤ Real.exp (-4 * d) := by
  have hD : (4 * d : ℝ) ≤ (↑(4 * D) : ℝ) := by push_cast; linarith
  rw [show -4 * d = -(4 * d) by ring, Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  calc
    _ ≤ Real.exp (↑(4 * D) * 1) := Real.exp_le_exp.mpr (by simpa using hD)
    _ = (Real.exp 1) ^ (4 * D) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

/-- Explicit Erdős–Rényi moments at fixed average degree.
The variance constants depend on d alone and are uniform in n. -/
theorem sparse_moments (n : ℕ) (hn : 4 ≤ n) (d : ℝ) (D : ℕ) (hd : 0 < d)
    (hdD : d ≤ (D : ℝ)) (hhalf : d / ((n : ℝ) - 1) ≤ 1 / 2)
    (hp₀ : 0 ≤ d / ((n : ℝ) - 1)) (hp₁ : d / ((n : ℝ) - 1) ≤ 1) :
    let ρ := d / ((n : ℝ) - 1)
    let p := erLaw n ρ hp₀ hp₁
    let e₀ := d * n / 2
    let i₀ := e₀ * (1 - ρ) ^ (2 * (n - 2))
    4 * kappa d D * n ≤ i₀ ∧
      mean p (fun g => (totalEdges g - e₀) ^ 2) ≤ (d / 2) * n ∧
      mean p (fun g => (isolatedCount g - i₀) ^ 2) ≤ (d / 2 + 2 * d ^ 3) * n := by
  intro ρ p e₀ i₀
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 1 := by linarith
  have hL := edge_card_real n (by omega)
  have he : (Fintype.card (Edge n) : ℝ) * ρ = e₀ := by
    rw [hL]
    dsimp [ρ, e₀]
    field_simp
  have hs := (isolation_constant d D hdD).trans (survival_bound n (by omega) d hd hhalf)
  refine ⟨?_, ?_, ?_⟩
  · have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ e₀ by dsimp [e₀]; positivity)
    refine le_trans ?_ hs'
    dsimp [kappa, e₀]
    rw [← one_div]
    field_simp
    norm_num
  · have hev := total_edges_variance (E := Edge n) ρ hp₀ hp₁
    change mean p (fun g => (totalEdges g - (Fintype.card (Edge n) : ℝ) * ρ) ^ 2) ≤ _ at hev
    rw [he] at hev
    exact hev.trans_eq (by dsimp [e₀]; ring)
  · have hiv := isolated_variance hn ρ hp₀ hp₁
    dsimp only at hiv
    rw [← mul_assoc, he] at hiv
    refine hiv.trans ?_
    rw [hL]
    have heq : ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 * (4 * ρ ^ 3) =
        d ^ 3 * (n : ℝ) ^ 2 / ((n : ℝ) - 1) := by
      dsimp [ρ]
      field_simp [ne_of_gt hden]
      norm_num
    rw [heq]
    have hv : d ^ 3 * (n : ℝ) ^ 2 / ((n : ℝ) - 1) ≤ 2 * d ^ 3 * (n : ℝ) := by
      apply (div_le_iff₀ hden).2
      nlinarith only [mul_nonneg (by positivity : 0 ≤ d ^ 3 * (n : ℝ))
        (show 0 ≤ (n : ℝ) - 2 by linarith)]
    dsimp [e₀]
    linarith only [hv]

/-- At fixed degree, actual random edge and isolation counts supply all the
probabilistic hypotheses for simultaneous separation of the two thresholds. -/
theorem er_separation (m : ℕ) (hm : 2 ≤ m) (d : ℝ) (D : ℕ)
    (hd : 0 < d) (hdD : d + 1 ≤ (D : ℝ))
    (hhalf : d / ((↑(2 * m) : ℝ) - 1) ≤ 1 / 2)
    (hp₀ : 0 ≤ d / ((↑(2 * m) : ℝ) - 1)) (hp₁ : d / ((↑(2 * m) : ℝ) - 1) ≤ 1)
    (hcompletion : ∀ g : Edge (2 * m) → Bool,
      isolatedCount g + (totalEdges g - isolatedCount g) * ((m : ℝ) / (2 * m - 1)) ≤ maxCut g) :
    let ρ := d / ((↑(2 * m) : ℝ) - 1)
    let κ := kappa d D
    let μ := fun g => totalEdges g * ((m : ℝ) / (2 * m - 1))
    let τc := fun g => threshold (μ g) (1 / 2) (maxCut g)
    let τu := fun g => threshold 0 (κ / (12 * D)) (maxCut g)
    let c := (κ / 12) ^ 2 / (4 * D)
    chance (erLaw (2 * m) ρ hp₀ hp₁) (fun g =>
      ¬ (μ g < τc g ∧ μ g < τu g ∧ tailFraction g (τc g) ≤ Real.exp (-c * m) ∧
        tailFraction g (τu g) ≤ Real.exp (-c * m))) ≤
      (d / 2 + 2 * d ^ 3) / (κ ^ 2 * (2 * m)) + (d / 2) / (2 * m) +
      ((d / 2) / ((κ / 12) ^ 2 * (2 * m)) + Real.exp (-c * m)) := by
  intro ρ κ μ τc τu c
  let n : ℕ := 2 * m
  let p := erLaw n ρ hp₀ hp₁
  let e₀ : ℝ := d * n / 2
  let i₀ : ℝ := e₀ * (1 - ρ) ^ (2 * (n - 2))
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hncast : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; rfl
  have hden : 0 < (2 : ℝ) * m - 1 := by linarith
  have hratio : (m : ℝ) / (2 * m - 1) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have hrad : 0 ≤ (m : ℝ) / (2 * m - 1) := by positivity
  have hD : (0 : ℝ) < D := by linarith
  have hκ : 0 < κ := by dsimp [κ, kappa]; positivity
  have hpow : (1 : ℝ) ≤ 3 ^ (4 * D) := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 3) (4 * D)
  have hκd : κ ≤ d := by
    apply (div_le_iff₀ (show 0 < 8 * (3 : ℝ) ^ (4 * D) by positivity)).2
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hpow), hd]
  have hαD : κ / 12 ≤ 2 * (D : ℝ) := by linarith
  obtain ⟨hImean, hEvar, hIvar⟩ := sparse_moments n (by dsimp [n]; omega) d D hd
    (by linarith) hhalf hp₀ hp₁
  have hEvar' : mean p (fun g => (totalEdges g - e₀) ^ 2) ≤ (d / 2) * (2 * m) := by
    change mean p (fun g => (totalEdges g - e₀) ^ 2) ≤ (d / 2) * (n : ℝ) at hEvar
    rwa [hncast] at hEvar
  have hIvar' : mean p (fun g => (isolatedCount g - i₀) ^ 2) ≤ (d / 2 + 2 * d ^ 3) * (2 * m) := by
    change mean p (fun g => (isolatedCount g - i₀) ^ 2) ≤ (d / 2 + 2 * d ^ 3) * (n : ℝ) at hIvar
    rwa [hncast] at hIvar
  have hμeq : (m : ℝ) ^ 2 * ρ = e₀ * ((m : ℝ) / (2 * m - 1)) := by
    dsimp only [ρ, e₀]
    rw [show (↑(2 * m) : ℝ) = 2 * (m : ℝ) from hncast]
    ring
  have hEmean : e₀ + 2 * m ≤ (D : ℝ) * (2 * m) := by
    dsimp only [e₀]
    rw [hncast]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdD) (show (0 : ℝ) ≤ m by positivity),
      mul_nonneg hd.le (show (0 : ℝ) ≤ m by positivity)]
  have hepos : 0 ≤ e₀ := by dsimp [e₀]; positivity
  have hμ₀ : (m : ℝ) ^ 2 * ρ ≤ (D : ℝ) * (2 * m) := by
    rw [hμeq]
    linarith only [hEmean, mul_le_mul_of_nonneg_left hratio hepos,
      show (0 : ℝ) ≤ m by positivity]
  have hμv : mean p
      (fun g => (μ g - (m : ℝ) ^ 2 * ρ) ^ 2) ≤ (d / 2) * (2 * m) := by
    refine (mean_mono p ?_).trans hEvar'
    intro g
    have hrel : μ g - (m : ℝ) ^ 2 * ρ =
        (totalEdges g - e₀) * ((m : ℝ) / (2 * m - 1)) := by
      rw [hμeq]
      dsimp [μ]
      ring
    rw [hrel, mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hrad hratio) (sq_nonneg _)).trans_eq (mul_one _)
  have hI₀ (g : Edge (2 * m) → Bool) : 0 ≤ isolatedCount g := by
    apply Finset.sum_nonneg
    intro e _
    by_cases h : isolated e g <;> simp [indicator, h]
  have hi : 2 * κ * (2 * m) ≤ i₀ := by
    change 4 * κ * (n : ℝ) ≤ i₀ at hImean
    rw [hncast] at hImean
    nlinarith only [hImean, mul_nonneg hκ.le (show (0 : ℝ) ≤ m by positivity)]
  exact sparse_separation m hm ρ hp₀ hp₁ D κ hD hκ hαD hμ₀ totalEdges isolatedCount maxCut
    e₀ i₀ (d / 2 + 2 * d ^ 3) (d / 2) (d / 2) maxCut_le_edges hI₀ hcompletion
    hEmean hi hEvar' hIvar' hμv

/-- The cutoff-mass bound allows the same public potential strength in both shifts,
using the report's lower bound 1/(2m) for the log-Sobolev constant. -/
theorem sparse_strength (m c D q : ℝ) (hm : 0 < m) (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (htail : q ≤ Real.exp (-c * m)) :
    c / (6 * D) ≤ (2 / 3) * (1 / (2 * m)) * Real.log (1 / q) := by
  have hlog := Real.log_le_log hq htail
  rw [Real.log_exp] at hlog
  have hb : c / (6 * D) ≤ c / 3 := by
    apply div_le_div_of_nonneg_left hc.le (by norm_num)
    linarith
  refine hb.trans ?_
  rw [Real.log_div one_ne_zero hq.ne', Real.log_one, zero_sub]
  calc
    c / 3 = (2 / 3) * (1 / (2 * m)) * (c * m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The centered and raw normalizations give the public one-step drift bounds. -/
theorem sparse_drift (m M μ η : ℝ) (hm : 0 < m) (hμ : 0 ≤ μ) (hM : μ < M) (hη : 0 < η) :
    let gap := 2 * (2 * m - 1) / m ^ 2
    gap * (M - μ) / ((1 / 2) * (M - μ)) ≤ 8 / m ∧
      gap * (M - μ) / (η * M) ≤ 4 / (η * m) := by
  intro gap
  have hM' : 0 < M := lt_of_le_of_lt hμ hM
  have hl : gap ≤ 4 / m := by
    dsimp [gap]
    apply (div_le_iff₀ (sq_pos_of_pos hm)).2
    have hright : (4 / m) * m ^ 2 = 4 * m := by field_simp
    rw [hright]
    linarith
  constructor
  · have hre : gap * (M - μ) / ((1 / 2) * (M - μ)) = 2 * gap := by
      field_simp [ne_of_gt (sub_pos.mpr hM)]
    rw [hre]
    calc
      _ ≤ 2 * (4 / m) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ = _ := by ring
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hM.le))
      (by positivity)).trans ?_
    have hmul : (4 / m) * (M - μ) ≤ (4 / m) * M :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (div_le_div_of_nonneg_right hmul (by positivity)).trans_eq ?_
    field_simp

end

end ShortPath
