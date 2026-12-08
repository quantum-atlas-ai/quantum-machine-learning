module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# Operator-level algebra of Theorems 5, 6, 47 and Lemma 32 (round 17)

Research draft `closed-loop-calibration`.
Matrices are over an arbitrary commutative ring; the matrix logarithm is *abstracted*: `la`
stands for `log a`, and the relative entropy is `rel a la lb = Tr[a (la - lb)]`. The only input
about logarithms is the affine form `log ρ − log σ = β H_0 + Σ_k c_k P_k + d I` that holds for
Gibbs families (exact since both are exponentials of Hermitian operators). Proved here:

* `trace_sub_mul_affine_eq_zero` — moment matching plus equal traces kill the in-span part
  (the step used in every part of Theorem 6);
* `pythagoras` — Theorem 6.1, `S(η‖σ_θ) = S(η‖σ_θ̂) + S(σ_θ̂‖σ_θ)`;
* `excess_first_form`, `excess_second_form` — the two exact forms of Theorem 6.2;
* `rel_add_rel` — `S(ρ‖σ) + S(σ‖ρ) = Tr[(ρ − σ)(log ρ − log σ)]` (Theorem 6.3);
* `descent_step` — the descent inequality of Theorem 5(2) from `gᵀAg ≥ s‖g‖²`,
  `‖Ag‖² ≤ ‖A‖²‖g‖²` and `γ ≤ s/(L‖A‖²)`;
* `weighted_sum_ge`, `gibbs_weight_ge` — Lemma 32's two inequalities: a nonnegative sum with
  weights `≥ m` is `≥ m · Σ`, and Gibbs weights obey `p_i ≥ e^{−β(E_max − E_min)}/d`;
* `mix_le_max`, `thm47_coarse` — the two scalar steps of Theorem 47.

Not formalised: the matrix logarithm and exponential themselves (existence, the affine form for
Gibbs families, Klein/Pinsker), the Kubo–Mori/BKM metric, Fréchet derivatives of `log`, the
eigenbasis expansion in Lemma 32 and the integral `∫_0^1 (1 − t)^{−1/2} dt = 2` in Theorem 47.
-/

@[expose] public section

open Real Matrix

namespace QuantumMachineLearning.QuantumBoltzmannTraining.OperatorSteps

variable {n ι R : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [CommRing R]

/-- Relative entropy with abstract logarithms: `rel a la lb = Tr[a (la − lb)]`. -/
def rel (a la lb : Matrix n n R) : R := trace (a * (la - lb))

theorem trace_sub_mul_affine_eq_zero (η σ : Matrix n n R) (P : ι → Matrix n n R) (c : ι → R)
    (d : R) (hmom : ∀ k, trace (η * P k) = trace (σ * P k)) (htr : trace η = trace σ) :
    trace ((η - σ) * (∑ k, c k • P k + d • (1 : Matrix n n R))) = 0 := by
  simp [sub_mul, mul_add, Finset.mul_sum, trace_sum, hmom, htr]

theorem pythagoras (η σh lη lh lσ : Matrix n n R) (P : ι → Matrix n n R) (c : ι → R) (d : R)
    (hlog : lh - lσ = ∑ k, c k • P k + d • (1 : Matrix n n R))
    (hmom : ∀ k, trace (η * P k) = trace (σh * P k)) (htr : trace η = trace σh) :
    rel η lη lσ = rel η lη lh + rel σh lh lσ := by
  have h0 := trace_sub_mul_affine_eq_zero η σh P c d hmom htr
  rw [← hlog, sub_mul, trace_sub, sub_eq_zero] at h0
  unfold rel
  have : lη - lσ = (lη - lh) + (lh - lσ) := by abel
  rw [this, mul_add, trace_add, h0]

theorem excess_first_form (η ρ lη lρ lσ H0 : Matrix n n R) (β : R) (P : ι → Matrix n n R)
    (c : ι → R) (d : R)
    (hlog : lρ - lσ = β • H0 + (∑ k, c k • P k + d • (1 : Matrix n n R)))
    (hmom : ∀ k, trace (η * P k) = trace (ρ * P k)) (htr : trace η = trace ρ) :
    rel η lη lσ - rel η lη lρ = rel ρ lρ lσ + β * (trace (η * H0) - trace (ρ * H0)) := by
  have h0 := trace_sub_mul_affine_eq_zero η ρ P c d hmom htr
  rw [sub_mul, trace_sub, sub_eq_zero] at h0
  unfold rel
  have e : trace (η * (lη - lσ)) - trace (η * (lη - lρ)) = trace (η * (lρ - lσ)) := by
    rw [← trace_sub, ← mul_sub]; congr 2; abel
  rw [e, hlog, mul_add η (β • H0), mul_add ρ (β • H0), trace_add, trace_add, h0, mul_smul_comm,
    mul_smul_comm, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem excess_second_form (η σ lη lρ lσ H0 : Matrix n n R) (β : R) (P : ι → Matrix n n R)
    (c : ι → R) (d : R)
    (hlog : lρ - lσ = β • H0 + (∑ k, c k • P k + d • (1 : Matrix n n R)))
    (hmom : ∀ k, trace (η * P k) = trace (σ * P k)) (htr : trace η = trace σ) :
    rel η lη lσ - rel η lη lρ = β * (trace (η * H0) - trace (σ * H0)) - rel σ lσ lρ := by
  have h0 := trace_sub_mul_affine_eq_zero η σ P c d hmom htr
  rw [sub_mul, trace_sub, sub_eq_zero] at h0
  unfold rel
  have e : trace (η * (lη - lσ)) - trace (η * (lη - lρ)) = trace (η * (lρ - lσ)) := by
    rw [← trace_sub, ← mul_sub]; congr 2; abel
  have e2 : trace (σ * (lσ - lρ)) = - trace (σ * (lρ - lσ)) := by
    rw [← trace_neg, ← mul_neg, neg_sub]
  rw [e, e2, hlog, mul_add η (β • H0), mul_add σ (β • H0), trace_add, trace_add, h0, mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq n] [Fintype ι] in
theorem rel_add_rel (ρ σ lρ lσ : Matrix n n R) :
    rel ρ lρ lσ + rel σ lσ lρ = trace ((ρ - σ) * (lρ - lσ)) := by
  unfold rel
  rw [sub_mul, trace_sub, ← neg_sub lρ lσ, mul_neg, trace_neg]
  ring

/-- Theorem 5(2): `−γ gᵀAg + (Lγ²/2)‖Ag‖² ≤ −(γ s/2)‖g‖²`. -/
theorem descent_step {gAg nAg2 g2 s L A2 γ : ℝ} (hg : s * g2 ≤ gAg) (hA : nAg2 ≤ A2 * g2)
    (hg2 : 0 ≤ g2) (hγ : 0 ≤ γ) (hL : 0 < L) (hA2 : 0 < A2) (hstep : γ ≤ s / (L * A2)) :
    -γ * gAg + L * γ ^ 2 / 2 * nAg2 ≤ -(γ * s / 2) * g2 := by
  have h1 : L * A2 * γ ≤ s := by
    have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ L * A2)
    rwa [mul_div_cancel₀ _ (by positivity : L * A2 ≠ 0)] at this
  have h2 : L * γ ^ 2 / 2 * nAg2 ≤ L * γ ^ 2 / 2 * (A2 * g2) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h3 : L * γ ^ 2 / 2 * (A2 * g2) ≤ γ * s / 2 * g2 := by
    have : γ * (L * A2 * γ) * g2 ≤ γ * s * g2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hγ) hg2
    nlinarith
  have h4 : -γ * gAg ≤ -γ * (s * g2) := by nlinarith
  nlinarith

/-- Lemma 32, first inequality. -/
theorem weighted_sum_ge (a w : ι → ℝ) (m : ℝ) (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, m ≤ w i) :
    m * ∑ i, a i ≤ ∑ i, a i * w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [ha i, hw i]

/-- Lemma 32, second inequality: `p_i ≥ e^{−β(E_max − E_min)}/d`. -/
theorem gibbs_weight_ge [Nonempty ι] (E : ι → ℝ) {β Emin Emax : ℝ} (hβ : 0 ≤ β)
    (hlo : ∀ i, Emin ≤ E i) (hhi : ∀ i, E i ≤ Emax) (i : ι) :
    exp (-(β * (Emax - Emin))) / (Fintype.card ι : ℝ) ≤
      exp (-(β * E i)) / ∑ k, exp (-(β * E k)) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hS : 0 < ∑ k, exp (-(β * E k)) :=
    Finset.sum_pos (fun k _ => exp_pos _) Finset.univ_nonempty
  have hnum : exp (-(β * Emax)) ≤ exp (-(β * E i)) :=
    exp_le_exp.mpr (by nlinarith [hhi i])
  have hden : ∑ k, exp (-(β * E k)) ≤ (Fintype.card ι : ℝ) * exp (-(β * Emin)) := by
    have : ∑ k, exp (-(β * E k)) ≤ ∑ _k : ι, exp (-(β * Emin)) :=
      Finset.sum_le_sum fun k _ => exp_le_exp.mpr (by nlinarith [hlo k])
    simpa using this
  have hsplit : exp (-(β * (Emax - Emin))) = exp (-(β * Emax)) / exp (-(β * Emin)) := by
    rw [← exp_sub]; ring_nf
  rw [hsplit, div_div, div_le_div_iff₀ (by positivity) hS]
  calc exp (-(β * Emax)) * ∑ k, exp (-(β * E k))
      ≤ exp (-(β * E i)) * ((Fintype.card ι : ℝ) * exp (-(β * Emin))) :=
        mul_le_mul hnum hden hS.le (exp_pos _).le
    _ = exp (-(β * E i)) * (exp (-(β * Emin)) * (Fintype.card ι : ℝ)) := by ring

/-- Theorem 47: `ρ ≤ c σ_v` and `ρ ≤ c̃ σ̃_v` give `ρ ≤ max(c, c̃) S_t` on the segment. -/
theorem mix_le_max {x y t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) * x + t * y ≤ max x y := by
  have hx := le_max_left x y; have hy := le_max_right x y
  nlinarith

/-- Theorem 47, coarse form: `c̃ g + 2 ĉ √κ̄ (√Var + |N|) ≤ g (c̃ + 4 ĉ √κ̄)` when both are `≤ g`. -/
theorem thm47_coarse {ct ch k v N g : ℝ} (hch : 0 ≤ ch) (hv : v ≤ g) (hN : N ≤ g) :
    ct * g + 2 * ch * sqrt k * (v + N) ≤ g * (ct + 4 * ch * sqrt k) := by
  have hs : 0 ≤ ch * sqrt k := mul_nonneg hch (sqrt_nonneg k)
  nlinarith

end QuantumMachineLearning.QuantumBoltzmannTraining.OperatorSteps
