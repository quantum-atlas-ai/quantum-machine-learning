module

public import QuantumMachineLearning.ShortPath.FiniteLaw
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ShortPath

/-- The Bernoulli mass at one edge bit. -/
def bitWeight (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1 - ρ

/-- The law of independent Bernoulli edges on any finite set of potential edges. -/
noncomputable def bernoulliGraph (E : Type*) [Fintype E] [DecidableEq E]
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : FiniteLaw (E → Bool) where
  weight g := ∏ e, bitWeight ρ (g e)
  nonneg g := Finset.prod_nonneg fun e _ => by cases g e <;> simp [bitWeight, *]
  total := by
    classical
    rw [← Fintype.prod_sum]
    simp [Fintype.univ_bool, bitWeight]

/-- An expectation of coordinate products factors under the independent graph law. -/
theorem mean_product {E : Type*} [Fintype E] [DecidableEq E] (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : E → Bool → ℝ) :
    mean (bernoulliGraph E ρ hρ₀ hρ₁) (fun g => ∏ e, f e (g e)) =
      ∏ e, (ρ * f e true + (1 - ρ) * f e false) := by
  classical
  simp only [mean, bernoulliGraph, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (e : E) (b : Bool) => bitWeight ρ b * f e b)]
  apply Finset.prod_congr rfl
  intro e _
  simp [Fintype.univ_bool, bitWeight]

/-- The number of present edges in a prescribed subset of potential edges. -/
def edgeCountOn {E : Type*} (s : Finset E) (g : E → Bool) : ℝ :=
  ∑ e ∈ s, if g e then 1 else 0

/-- The exact exponential moment of the number of present edges. -/
theorem edge_mgf {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (u : ℝ) :
    mean (bernoulliGraph E ρ hρ₀ hρ₁) (fun g => Real.exp (u * edgeCountOn s g)) =
      (1 + ρ * (Real.exp u - 1)) ^ s.card := by
  have heq (g : E → Bool) :
      Real.exp (u * edgeCountOn s g) =
        ∏ e : E, (if e ∈ s then if g e then Real.exp u else 1 else 1) := by
    rw [edgeCountOn, Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.prod_congr rfl
    intro e _
    cases g e <;> simp
  rw [funext heq, mean_product ρ hρ₀ hρ₁
    (fun (e : E) (b : Bool) => if e ∈ s then if b then Real.exp u else 1 else 1)]
  have hfactor (e : E) :
      ρ * (if e ∈ s then if true then Real.exp u else 1 else 1) +
        (1 - ρ) * (if e ∈ s then if false then Real.exp u else 1 else 1) =
      if e ∈ s then (1 + ρ * (Real.exp u - 1)) else 1 := by
    by_cases he : e ∈ s
    · simp [he]
      ring
    · simp [he]
  refine (Finset.prod_congr rfl (fun e _ => hfactor e)).trans ?_
  rw [← Finset.prod_filter]
  simp

/-- A bound on the exact edge-count moment for the Chernoff range 0 ≤ u ≤ 1. -/
theorem edge_mgf_bound {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (u : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    mean (bernoulliGraph E ρ hρ₀ hρ₁) (fun g => Real.exp (u * edgeCountOn s g)) ≤
      Real.exp ((s.card : ℝ) * ρ * (u + u ^ 2)) := by
  rw [edge_mgf s ρ hρ₀ hρ₁ u]
  have hrem := (le_abs_self (Real.exp u - 1 - u)).trans
    (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hu₀]))
  have hm : ρ * (Real.exp u - 1) ≤ ρ * (u + u ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hρ₀
  have hb : 0 ≤ 1 + ρ * (Real.exp u - 1) := by
    have he : 1 ≤ Real.exp u := by simpa using Real.exp_le_exp.mpr hu₀
    linarith [mul_nonneg hρ₀ (sub_nonneg.mpr he)]
  calc
    _ ≤ (Real.exp (ρ * (u + u ^ 2))) ^ s.card :=
      pow_le_pow_left₀ hb (by linarith [Real.add_one_le_exp (ρ * (u + u ^ 2))]) _
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-- The S173 one-cut Chernoff bound for a cut crossing L potential edges.
The upper bound on its mean is public. -/
theorem edge_tail {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (D n α : ℝ)
    (hD : 0 < D) (hα : 0 < α) (hαD : α ≤ 2 * D)
    (hμ : (s.card : ℝ) * ρ ≤ D * n) :
    chance (bernoulliGraph E ρ hρ₀ hρ₁)
      (fun g => (s.card : ℝ) * ρ + α * n ≤ edgeCountOn s g) ≤
        Real.exp (-(α ^ 2 / (4 * D)) * n) := by
  let u := α / (2 * D)
  let μ := (s.card : ℝ) * ρ
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hm :
      chance (bernoulliGraph E ρ hρ₀ hρ₁) (fun g => μ + α * n ≤ edgeCountOn s g) ≤
        mean (bernoulliGraph E ρ hρ₀ hρ₁) (fun g => Real.exp (u * edgeCountOn s g)) /
          Real.exp (u * (μ + α * n)) := by
    refine (chance_mono _ ?_).trans
      (chance_markov _ _ (fun _ => (Real.exp_pos _).le) (Real.exp_pos _))
    intro g hg
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg hu.le)
  refine hm.trans ((div_le_div_of_nonneg_right (edge_mgf_bound s ρ hρ₀ hρ₁ u hu.le hu₁)
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right hμ (sq_nonneg u)
  have hid : D * n * u ^ 2 - u * (α * n) = -(α ^ 2 / (4 * D)) * n := by
    dsimp [u]
    field_simp
    ring
  change μ * u ^ 2 ≤ D * n * u ^ 2 at hmul
  change μ * (u + u ^ 2) - u * (μ + α * n) ≤ _
  nlinarith only [hmul, hid]

end ShortPath
