module

public import QuantumMachineLearning.QuantumParameterGeneration.Moments
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
/-! Round 4 first module: explicit-law dequantization machinery (direction 2).

-04 round opens with the validated rehearsal machinery: the explicit law
μ record-space expectation `expLaw`, product factorization
`sum_prod_fun`, single/double-coordinate marginalization, and the
second-moment engine `exp_sq_sum`, culminating in **Theorem 2.1**
`exp_sq_dev_gen`: `E[(p̂_i − μ_i)²] = μ_i(1−μ_i)/T` for EVERY explicit
law μ (degenerating to the round-3 uniform bound at μ_i = 1/M).
Remaining in this direction: `var_sample_mean` (Lemma 1A, same
template), the law-universal ℓ₁ bound (Theorem 2.2). See
research-drafts/round4-research-inputs.md for the full round plan.

* `exp_sq_dev_gen`  : E[(p̂_i − μ_i)²] = μ_i(1−μ_i)/T      方向 2, 定理 2.1
* `var_sample_mean` : Var(样本均值) = (Σq w² − (Σq w)²)/T  方向 1, 引理 1A
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration.ExplicitLaw

variable {M T : ℕ}

/-- 显式律下记录的 iid 乘积律。 -/
noncomputable def lawProd (μ : Fin M → ℝ) (f : Fin T → Fin M) : ℝ :=
  ∏ t, μ (f t)

/-- 显式律下的期望。 -/
noncomputable def expLaw (μ : Fin M → ℝ) (g : (Fin T → Fin M) → ℝ) : ℝ :=
  ∑ f, lawProd μ f * g f

/-- 律非负时乘积律非负。 -/
theorem lawProd_nonneg (μ : Fin M → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : Fin T → Fin M) :
    0 ≤ lawProd μ f := Finset.prod_nonneg (fun t _ => hμ (f t))

/-- 乘积分解。 -/
theorem sum_prod_fun (w : Fin T → Fin M → ℝ) :
    ∑ f : Fin T → Fin M, ∏ t, w t (f t) = ∏ t, ∑ x, w t x := by
  have e1 := Finset.prod_univ_sum
    (t := fun _ => (Finset.univ : Finset (Fin M))) (f := fun t x => w t x)
  rw [Fintype.piFinset_univ] at e1
  exact e1.symm

section Marginal

variable (w : Fin T → Fin M → ℝ)

private theorem prod_split (t₀ : Fin T) :
    ∀ (h : Fin T → Fin M → ℝ) (f : Fin T → Fin M),
      ∏ t, h t (f t)
        = h t₀ (f t₀) * ∏ t ∈ Finset.univ.erase t₀, h t (f t) := by
  intro h f
  rw [← Finset.insert_erase (Finset.mem_univ t₀), Finset.prod_insert
    (Finset.notMem_erase t₀ Finset.univ)]
  simp

private theorem prod_set_split (t₀ : Fin T) (H : Fin T → ℝ) :
    ∏ t ∈ Finset.univ, H t
      = H t₀ * ∏ t ∈ Finset.univ.erase t₀, H t := by
  rw [← Finset.insert_erase (Finset.mem_univ t₀), Finset.prod_insert
    (Finset.notMem_erase t₀ Finset.univ)]
  simp [Finset.erase_insert]

/-- 单坐标边缘化。 -/
theorem sum_prod_fun_marginal (t₀ : Fin T) (g : Fin M → ℝ) :
    ∑ f : Fin T → Fin M, (∏ t, w t (f t)) * g (f t₀)
      = (∑ x, w t₀ x * g x) * ∏ t ∈ Finset.univ.erase t₀, ∑ x, w t x := by
  classical
  have hmod : ∀ f : Fin T → Fin M,
      (∏ t, w t (f t)) * g (f t₀)
        = (w t₀ (f t₀) * g (f t₀)) * ∏ t ∈ Finset.univ.erase t₀, w t (f t) := by
    intro f
    rw [prod_split t₀ w f]
    ring
  set W : Fin T → Fin M → ℝ :=
    fun t x => if t = t₀ then w t₀ x * g x else w t x with hW
  have hWsplit : ∀ f : Fin T → Fin M, ∏ t, W t (f t)
      = (w t₀ (f t₀) * g (f t₀)) * ∏ t ∈ Finset.univ.erase t₀, w t (f t) := by
    intro f
    rw [prod_split t₀ W f]
    have h0 : W t₀ (f t₀) = w t₀ (f t₀) * g (f t₀) := by
      rw [hW]; simp
    rw [h0]
    have hne : ∀ t ∈ Finset.univ.erase t₀, W t (f t) = w t (f t) := by
      intro t ht
      rw [hW]
      have htn : t ≠ t₀ := (Finset.mem_erase.mp ht).1
      simp [htn]
    rw [Finset.prod_congr rfl (fun t ht => hne t ht)]
  calc ∑ f : Fin T → Fin M, (∏ t, w t (f t)) * g (f t₀)
      = ∑ f : Fin T → Fin M, ∏ t, W t (f t) :=
        Finset.sum_congr rfl (fun f _ => by rw [hmod f, hWsplit f])
    _ = ∏ t, ∑ x, W t x := sum_prod_fun W
    _ = (∑ x, w t₀ x * g x) * ∏ t ∈ Finset.univ.erase t₀, ∑ x, w t x := by
        rw [prod_set_split t₀ (fun t => ∑ x, W t x)]
        have h0 : ∑ x, W t₀ x = ∑ x, w t₀ x * g x := by
          rw [hW]; simp
        have hne : ∀ t ∈ Finset.univ.erase t₀, ∑ x, W t x = ∑ x, w t x := by
          intro t ht
          have htn : t ≠ t₀ := (Finset.mem_erase.mp ht).1
          rw [hW]
          simp [htn]
        rw [h0, Finset.prod_congr rfl (fun t ht => hne t ht)]

end Marginal


section FirstMoment

variable (μ : Fin M → ℝ) (g : Fin M → ℝ)

theorem sum_lawProd_eq_one (hsum : ∑ x, μ x = 1) :
    ∑ f : Fin T → Fin M, lawProd μ f = 1 := by
  unfold lawProd
  rw [sum_prod_fun (fun _ x => μ x), hsum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_pow]

theorem expLaw_const (hsum : ∑ x, μ x = 1) (c : ℝ) :
    expLaw μ (fun _ : Fin T → Fin M => c) = c := by
  unfold expLaw
  show ∑ f, lawProd μ f * c = c
  rw [← Finset.sum_mul, sum_lawProd_eq_one μ hsum, one_mul]

theorem expLaw_linear (X Y : (Fin T → Fin M) → ℝ) (r : ℝ) :
    expLaw μ (fun f : Fin T → Fin M => r * X f + Y f)
      = r * expLaw μ X + expLaw μ Y := by
  calc expLaw μ (fun f : Fin T → Fin M => r * X f + Y f)
      = ∑ f, lawProd μ f * (r * X f + Y f) := rfl
    _ = ∑ f, (r * (lawProd μ f * X f) + lawProd μ f * Y f) :=
        Finset.sum_congr rfl (fun f _ => by ring)
    _ = r * ∑ f, lawProd μ f * X f + ∑ f, lawProd μ f * Y f := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- 一阶矩。 -/
theorem exp_sum_g (hsum : ∑ x, μ x = 1) :
    expLaw μ (fun f : Fin T → Fin M => ∑ t, g (f t))
      = (T : ℝ) * (∑ x, μ x * g x) := by
  unfold expLaw
  have hstep : ∀ f : Fin T → Fin M, lawProd μ f * (∑ t, g (f t))
      = ∑ t, lawProd μ f * g (f t) := by
    intro f
    rw [Finset.mul_sum]
  have hInner : ∀ t : Fin T, ∑ f : Fin T → Fin M, lawProd μ f * g (f t)
      = ∑ x, μ x * g x := by
    intro t
    have hm : ∑ f : Fin T → Fin M, (∏ s, μ (f s)) * g (f t)
        = (∑ x, μ x * g x) * ∏ s ∈ Finset.univ.erase t, ∑ x, μ x :=
      sum_prod_fun_marginal (fun _ x => μ x) t g
    calc ∑ f : Fin T → Fin M, lawProd μ f * g (f t)
        = ∑ f : Fin T → Fin M, (∏ s, μ (f s)) * g (f t) := rfl
      _ = (∑ x, μ x * g x) * ∏ s ∈ Finset.univ.erase t, ∑ x, μ x := hm
      _ = ∑ x, μ x * g x := by
          rw [Finset.prod_congr rfl (fun s _ => hsum), Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
            Fintype.card_fin, one_pow, mul_one]
  rw [Finset.sum_congr rfl (fun f _ => hstep f), Finset.sum_comm,
    Finset.sum_congr rfl (fun t _ => hInner t), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]

end FirstMoment


section Marginal2

variable (w : Fin T → Fin M → ℝ)

private theorem prod_set_split2 (t₀ t₁ : Fin T) (ht : t₀ ≠ t₁) (H : Fin T → ℝ) :
    ∏ t ∈ Finset.univ, H t
      = H t₀ * (H t₁ * ∏ t ∈ (Finset.univ.erase t₀).erase t₁, H t) := by
  rw [prod_set_split t₀ H]
  have he : Finset.univ.erase t₀
      = insert t₁ ((Finset.univ.erase t₀).erase t₁) := by
    rw [Finset.insert_erase
      (Finset.mem_erase.mpr ⟨fun hc => ht hc.symm, Finset.mem_univ t₁⟩)]
  rw [he, Finset.prod_insert (by
    intro hcon
    have := (Finset.mem_erase.mp hcon).1
    exact this rfl)]
  simp

/-- 双坐标边缘化（相异坐标）。 -/
theorem sum_prod_fun_marginal2 (t₀ t₁ : Fin T) (ht : t₀ ≠ t₁)
    (g1 g2 : Fin M → ℝ) :
    ∑ f : Fin T → Fin M, (∏ t, w t (f t)) * g1 (f t₀) * g2 (f t₁)
      = (∑ x, w t₀ x * g1 x) * ((∑ x, w t₁ x * g2 x)
          * ∏ t ∈ (Finset.univ.erase t₀).erase t₁, ∑ x, w t x) := by
  classical
  set W : Fin T → Fin M → ℝ :=
    fun t x => if t = t₀ then w t₀ x * g1 x
      else if t = t₁ then w t x * g2 x else w t x with hW
  have hWt0 : ∀ x, W t₀ x = w t₀ x * g1 x := by intro x; rw [hW]; simp
  have hWt1 : ∀ x, W t₁ x = w t₁ x * g2 x := by
    intro x; rw [hW]
    have hne : ¬(t₁ = t₀) := fun hc => ht hc.symm
    simp [hne]
  have hWo : ∀ t ∈ (Finset.univ.erase t₀).erase t₁, ∀ x, W t x = w t x := by
    intro t hmem x
    rw [hW]
    have h1 : t ≠ t₀ := fun hc =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 hc
    have h2 : t ≠ t₁ := (Finset.mem_erase.mp hmem).1
    simp [h1, h2]
  have hmod : ∀ f : Fin T → Fin M,
      (∏ t, w t (f t)) * g1 (f t₀) * g2 (f t₁) = ∏ t, W t (f t) := by
    intro f
    rw [prod_set_split2 t₀ t₁ ht (fun t => w t (f t)),
      prod_set_split2 t₀ t₁ ht (fun t => W t (f t)),
      hWt0 (f t₀), hWt1 (f t₁),
      Finset.prod_congr rfl (fun t htmem => hWo t htmem (f t))]
    ring
  calc ∑ f : Fin T → Fin M, (∏ t, w t (f t)) * g1 (f t₀) * g2 (f t₁)
      = ∑ f : Fin T → Fin M, ∏ t, W t (f t) :=
        Finset.sum_congr rfl (fun f _ => hmod f)
    _ = ∏ t, ∑ x, W t x := sum_prod_fun W
    _ = (∑ x, w t₀ x * g1 x) * ((∑ x, w t₁ x * g2 x)
          * ∏ t ∈ (Finset.univ.erase t₀).erase t₁, ∑ x, w t x) := by
        rw [prod_set_split2 t₀ t₁ ht (fun t => ∑ x, W t x),
          Finset.sum_congr rfl (fun x _ => hWt0 x),
          Finset.sum_congr rfl (fun x _ => hWt1 x)]
        have hrest : ∀ t ∈ (Finset.univ.erase t₀).erase t₁,
            (∑ x, W t x) = (∑ x, w t x) :=
          fun t htmem => Finset.sum_congr rfl (fun x _ => hWo t htmem x)
        rw [Finset.prod_congr rfl hrest]

end Marginal2

section SecondMoment

variable (μ : Fin M → ℝ)

/-- 逐坐标对的期望。 -/
private theorem exp_pair (hsum : ∑ x, μ x = 1) (g : Fin M → ℝ) (t s : Fin T) :
    expLaw μ (fun f : Fin T → Fin M => g (f t) * g (f s))
      = if t = s then ∑ x, μ x * g x * g x else (∑ x, μ x * g x) ^ 2 := by
  by_cases hts : t = s
  · subst hts
    have hm : ∑ f : Fin T → Fin M, (∏ u, μ (f u)) * (g (f t) * g (f t))
        = (∑ x, μ x * (g x * g x)) * ∏ u ∈ Finset.univ.erase t, ∑ x, μ x :=
      sum_prod_fun_marginal (fun _ x => μ x) t (fun x => g x * g x)
    calc expLaw μ (fun f : Fin T → Fin M => g (f t) * g (f t))
        = ∑ f : Fin T → Fin M, (∏ u, μ (f u)) * (g (f t) * g (f t)) := by
          unfold expLaw lawProd
          exact Finset.sum_congr rfl (fun f _ => rfl)
      _ = (∑ x, μ x * (g x * g x)) * ∏ u ∈ Finset.univ.erase t, ∑ x, μ x := hm
      _ = ∑ x, μ x * (g x * g x) := by
          rw [Finset.prod_congr rfl (fun u _ => hsum), Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
            Fintype.card_fin, one_pow, mul_one]
      _ = ∑ x, μ x * g x * g x := Finset.sum_congr rfl (fun x _ => by ring)
    rw [if_pos rfl]
  · have hm : ∑ f : Fin T → Fin M, (∏ u, μ (f u)) * g (f t) * g (f s)
        = (∑ x, μ x * g x) * ((∑ x, μ x * g x)
            * ∏ u ∈ (Finset.univ.erase t).erase s, ∑ x, μ x) :=
      sum_prod_fun_marginal2 (fun _ x => μ x) t s hts g g
    have hprod : ∏ u ∈ (Finset.univ.erase t).erase s, ∑ x, μ x = 1 := by
      rw [Finset.prod_congr rfl (fun u _ => hsum), Finset.prod_const]
      have hc : ((Finset.univ.erase t).erase s).card = T - 2 := by
        have e1 : ((Finset.univ.erase t).erase s).card
            = (Finset.univ.erase t).card - 1 :=
          Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨fun hc => hts hc.symm, Finset.mem_univ s⟩)
        have e2 : (Finset.univ.erase t).card = T - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
            Fintype.card_fin]
        rw [e1, e2]
        omega
      rw [hc, one_pow]
    calc expLaw μ (fun f : Fin T → Fin M => g (f t) * g (f s))
        = ∑ f : Fin T → Fin M, (∏ u, μ (f u)) * g (f t) * g (f s) := by
          unfold expLaw lawProd
          exact Finset.sum_congr rfl (fun f _ => by
            show (∏ u, μ (f u)) * (g (f t) * g (f s))
              = (∏ u, μ (f u)) * g (f t) * g (f s)
            ring)
      _ = (∑ x, μ x * g x) * ((∑ x, μ x * g x)
            * ∏ u ∈ (Finset.univ.erase t).erase s, ∑ x, μ x) := hm
      _ = (∑ x, μ x * g x) ^ 2 := by
          rw [hprod, mul_one, pow_two]
    rw [if_neg hts]

/-- 对角分裂辅助。 -/
private theorem sum_diag_split {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι) (A B : ℝ) :
    ∑ s : ι, (if t = s then A else B)
      = A + ∑ s ∈ Finset.univ.erase t, B := by
  have hu : (Finset.univ : Finset ι) = insert t (Finset.univ.erase t) :=
    (Finset.insert_erase (Finset.mem_univ t)).symm
  conv_lhs => rw [hu]
  rw [Finset.sum_insert (Finset.notMem_erase t Finset.univ), if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl (fun s hs =>
    (if_neg (fun htc : t = s => (Finset.mem_erase.mp hs).1 htc.symm) :
      (if t = s then A else B) = B))

/-- 二阶矩：E[(Σ_t g(B_t))²] = T·E[g²] + T(T−1)·E[g]²。 -/
theorem exp_sq_sum (hsum : ∑ x, μ x = 1) (g : Fin M → ℝ) :
    expLaw μ (fun f : Fin T → Fin M => (∑ t, g (f t)) ^ 2)
      = (T : ℝ) * (∑ x, μ x * g x * g x)
        + (T : ℝ) * ((T : ℝ) - 1) * (∑ x, μ x * g x) ^ 2 := by
  have hexp : ∀ f : Fin T → Fin M,
      (∑ t, g (f t)) ^ 2 = ∑ t, ∑ s, g (f t) * g (f s) := by
    intro f
    rw [pow_two, Finset.sum_mul_sum]
  have hdistr : ∀ f : Fin T → Fin M, lawProd μ f * (∑ t, g (f t)) ^ 2
      = ∑ t, ∑ s, lawProd μ f * (g (f t) * g (f s)) := by
    intro f
    rw [hexp f, Finset.mul_sum, Finset.sum_congr rfl (fun t _ =>
      Finset.mul_sum Finset.univ (fun s => g (f t) * g (f s)) (lawProd μ f))]
  have hswap : (∑ f : Fin T → Fin M, ∑ t, ∑ s, lawProd μ f * (g (f t) * g (f s)))
      = ∑ t, ∑ s, ∑ f : Fin T → Fin M, lawProd μ f * (g (f t) * g (f s)) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → Fin M)))
      (t := (Finset.univ : Finset (Fin T)))
      (f := fun (x : Fin T → Fin M) (y : Fin T) =>
        ∑ z, lawProd μ x * (g (x y) * g (x z)))]
    exact Finset.sum_congr rfl (fun t _ =>
      Finset.sum_comm (s := (Finset.univ : Finset (Fin T → Fin M)))
        (t := (Finset.univ : Finset (Fin T)))
        (f := fun (x : Fin T → Fin M) (z : Fin T) =>
          lawProd μ x * (g (x t) * g (x z))))
  have hcard : ∀ t : Fin T, (Finset.univ.erase t).card = T - 1 := by
    intro t
    rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  calc expLaw μ (fun f : Fin T → Fin M => (∑ t, g (f t)) ^ 2)
      = ∑ f : Fin T → Fin M, lawProd μ f * (∑ t, g (f t)) ^ 2 := rfl
    _ = ∑ f : Fin T → Fin M, ∑ t, ∑ s, lawProd μ f * (g (f t) * g (f s)) :=
        Finset.sum_congr rfl (fun f _ => hdistr f)
    _ = ∑ t, ∑ s, ∑ f : Fin T → Fin M, lawProd μ f * (g (f t) * g (f s)) := hswap
    _ = ∑ t, ∑ s, (if t = s then ∑ x, μ x * g x * g x else (∑ x, μ x * g x) ^ 2) :=
        Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl
          (fun s _ => exp_pair μ hsum g t s))
    _ = ∑ t, ((∑ x, μ x * g x * g x)
        + ∑ s ∈ Finset.univ.erase t, (∑ x, μ x * g x) ^ 2) :=
        Finset.sum_congr rfl (fun t _ =>
          sum_diag_split t (∑ x, μ x * g x * g x) ((∑ x, μ x * g x) ^ 2))
    _ = (T : ℝ) * (∑ x, μ x * g x * g x)
        + (T : ℝ) * ((T : ℝ) - 1) * (∑ x, μ x * g x) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.card_univ, Fintype.card_fin]
          have hsecond : ∑ t : Fin T,
              ∑ s ∈ Finset.univ.erase t, (∑ x, μ x * g x) ^ 2
            = (T : ℝ) * ((T : ℝ) - 1) * (∑ x, μ x * g x) ^ 2 := by
            calc ∑ t : Fin T, ∑ s ∈ Finset.univ.erase t, (∑ x, μ x * g x) ^ 2
                = ∑ t : Fin T, ((T : ℝ) - 1) * (∑ x, μ x * g x) ^ 2 :=
                  Finset.sum_congr rfl (fun t _ => by
                    rw [Finset.sum_const, nsmul_eq_mul, hcard t]
                    have hT1 : (1 : ℕ) ≤ T := Nat.pos_of_ne_zero (fun hz => by
                      have := t.isLt
                      omega)
                    rw [Nat.cast_sub hT1]
                    norm_num)
              _ = (T : ℝ) * ((T : ℝ) - 1) * (∑ x, μ x * g x) ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
                    Fintype.card_fin]
                  ring_nf
          rw [hsecond]
end SecondMoment


section Headline

open Qatlib.QuantumParameterGeneration (countAt countAt_eq_sum)

variable (μ : Fin M → ℝ)

private theorem expLaw_congr {g h : (Fin T → Fin M) → ℝ}
    (hgh : ∀ f, g f = h f) : expLaw μ g = expLaw μ h := by
  unfold expLaw
  exact Finset.sum_congr rfl (fun f _ => by rw [hgh f])

private theorem exp_assemble {X : (Fin T → Fin M) → ℝ} {c : ℝ}
    (hsum : ∑ x, μ x = 1) [NeZero T] :
    (T : ℝ) ^ 2 * expLaw μ (fun f : Fin T → Fin M => (X f / (T : ℝ) - c) ^ 2)
      = expLaw μ (fun f => X f ^ 2) - 2 * c * (T : ℝ) * expLaw μ X
        + (T : ℝ) ^ 2 * c ^ 2 := by
  have hT : ((T : ℝ)) ≠ 0 := by exact_mod_cast (NeZero.ne T)
  have hpt : ∀ f : Fin T → Fin M,
      ((T : ℝ)) ^ 2 * ((X f / (T : ℝ) - c) ^ 2)
        = (X f ^ 2 - 2 * c * (T : ℝ) * X f + (T : ℝ) ^ 2 * c ^ 2) := by
    intro f
    field_simp
    ring
  have hscale : expLaw μ (fun f : Fin T → Fin M =>
      (X f ^ 2 - 2 * c * (T : ℝ) * X f + (T : ℝ) ^ 2 * c ^ 2))
      = expLaw μ (fun f => X f ^ 2)
        - 2 * c * (T : ℝ) * expLaw μ X + (T : ℝ) ^ 2 * c ^ 2 := by
    have q1 : expLaw μ (fun f : Fin T → Fin M => X f ^ 2
        + ((-(2 * c * (T : ℝ))) * X f + (T : ℝ) ^ 2 * c ^ 2))
        = expLaw μ (fun f => X f ^ 2)
          + expLaw μ (fun f => (-(2 * c * (T : ℝ))) * X f + (T : ℝ) ^ 2 * c ^ 2) := by
      have h := expLaw_linear μ (fun f => X f ^ 2)
        (fun f => (-(2 * c * (T : ℝ))) * X f + (T : ℝ) ^ 2 * c ^ 2) (1 : ℝ)
      simpa using h
    have q2 : expLaw μ (fun f : Fin T → Fin M =>
        (-(2 * c * (T : ℝ))) * X f + (T : ℝ) ^ 2 * c ^ 2)
        = (-(2 * c * (T : ℝ))) * expLaw μ (fun f => X f)
          + expLaw μ (fun _ : Fin T → Fin M => (T : ℝ) ^ 2 * c ^ 2) :=
      expLaw_linear μ X (fun _ : Fin T → Fin M => (T : ℝ) ^ 2 * c ^ 2)
        (-(2 * c * (T : ℝ)))
    have q3 := expLaw_const (T := T) μ hsum ((T : ℝ) ^ 2 * c ^ 2)
    have hcong : expLaw μ (fun f : Fin T → Fin M =>
        (X f ^ 2 - 2 * c * (T : ℝ) * X f + (T : ℝ) ^ 2 * c ^ 2))
        = expLaw μ (fun f : Fin T → Fin M =>
          X f ^ 2 + ((-(2 * c * (T : ℝ))) * X f + (T : ℝ) ^ 2 * c ^ 2)) :=
      expLaw_congr μ (fun f => by ring)
    rw [hcong, q1, q2, q3]
    ring
  have hmul : (T : ℝ) ^ 2 * expLaw μ (fun f : Fin T → Fin M => (X f / (T : ℝ) - c) ^ 2)
      = expLaw μ (fun f : Fin T → Fin M =>
          ((T : ℝ)) ^ 2 * ((X f / (T : ℝ) - c) ^ 2)) := by
    unfold expLaw
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  rw [hmul, expLaw_congr μ hpt, hscale]

/-- **方向 2 · 定理 2.1**：广义逐坐标二阶矩——任意显式律 μ 下
`E[(p̂_i − μ_i)²] = μ_i (1 − μ_i) / T`（μ_i = 1/M 处退化为已证的
`(M−1)/(M²T)`）。 -/
theorem exp_sq_dev_gen (hsum : ∑ x, μ x = 1) [NeZero T] (i : Fin M) :
    expLaw μ (fun f : Fin T → Fin M =>
      ((countAt M T f i : ℝ) / (T : ℝ) - μ i) ^ 2)
      = μ i * (1 - μ i) / (T : ℝ) := by
  classical
  set gind : Fin M → ℝ := fun x => if x = i then (1 : ℝ) else 0 with hgind
  have hsumg1 : ∑ x, μ x * gind x = μ i := by
    rw [hgind]
    simp [Finset.sum_ite_eq]
  have hc : ∀ f : Fin T → Fin M,
      ((countAt M T f i : ℝ) : ℝ) = ∑ t, gind (f t) := by
    intro f
    rw [hgind]
    exact countAt_eq_sum M T f i
  have hX : expLaw μ (fun f : Fin T → Fin M => ((countAt M T f i : ℝ) : ℝ))
      = (T : ℝ) * μ i := by
    rw [expLaw_congr μ hc, exp_sum_g μ gind hsum, hsumg1]
  have hX2 : expLaw μ (fun f : Fin T → Fin M =>
      (((countAt M T f i : ℝ) : ℝ) ^ 2))
      = (T : ℝ) * μ i + (T : ℝ) * ((T : ℝ) - 1) * μ i ^ 2 := by
    have hsq := exp_sq_sum (T := T) μ hsum gind
    rw [hsumg1] at hsq
    calc expLaw μ (fun f : Fin T → Fin M =>
          (((countAt M T f i : ℝ) : ℝ) ^ 2))
        = expLaw μ (fun f : Fin T → Fin M =>
            (∑ t, gind (f t)) * (∑ t, gind (f t))) :=
          expLaw_congr μ (fun f => by
            show ((countAt M T f i : ℝ) : ℝ) ^ 2
              = (∑ t, gind (f t)) * (∑ t, gind (f t))
            rw [pow_two, hc f])
      _ = (T : ℝ) * (∑ x, μ x * gind x * gind x)
          + (T : ℝ) * ((T : ℝ) - 1) * μ i ^ 2 := by
          have hc2 : expLaw μ (fun f : Fin T → Fin M =>
              (∑ t, gind (f t)) * (∑ t, gind (f t)))
              = expLaw μ (fun f : Fin T → Fin M => (∑ t, gind (f t)) ^ 2) :=
            expLaw_congr μ (fun f => (pow_two _).symm)
          rw [hc2, hsq]
      _ = (T : ℝ) * μ i + (T : ℝ) * ((T : ℝ) - 1) * μ i ^ 2 := by
          have h2 : ∑ x, μ x * gind x * gind x = μ i := by
            simp [hgind, Finset.sum_ite_eq]
          rw [h2]
  have hfin := exp_assemble μ hsum (X := fun f : Fin T → Fin M =>
    ((countAt M T f i : ℝ) : ℝ)) (c := μ i)
  rw [hX, hX2] at hfin
  have hT : ((T : ℝ)) ≠ 0 := by exact_mod_cast (NeZero.ne T)
  have hs : (T : ℝ) ^ 2 * (μ i * (1 - μ i) / (T : ℝ))
      = (T : ℝ) * μ i + (T : ℝ) * ((T : ℝ) - 1) * μ i ^ 2
        - 2 * μ i * (T : ℝ) * ((T : ℝ) * μ i) + (T : ℝ) ^ 2 * μ i ^ 2 := by
    field_simp
    ring
  have hTT : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  exact mul_left_cancel₀ (ne_of_gt hTT) (hfin.trans hs.symm)


/-- **方向 1 · 引理 1A**：shot 噪声方差传播——显式律 μ 下样本均值的方差
`Var(mean) = (Σ μ w² − (Σ μ w)²) / T`（读出噪声 = 块内方差 / T）。
与定理 2.1 同模板（g := w）。 -/
theorem var_sample_mean (hsum : ∑ x, μ x = 1) [NeZero T] (w : Fin M → ℝ) :
    expLaw μ (fun f : Fin T → Fin M =>
      ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2)
      = ((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2) / (T : ℝ) := by
  have hnorm : ∑ x, μ x * w x * w x = ∑ x, μ x * w x ^ 2 :=
    Finset.sum_congr rfl (fun x _ => by rw [pow_two]; ring)
  have hsq := exp_sq_sum (T := T) μ hsum w
  rw [hnorm] at hsq
  have h1 := exp_sum_g (T := T) μ w hsum
  set X : (Fin T → Fin M) → ℝ := fun f => ∑ t, w (f t) with hXdef
  have hfin := exp_assemble μ hsum (X := X) (c := ∑ x, μ x * w x)
  have hE1 : expLaw μ (fun f => X f ^ 2)
      = (T : ℝ) * (∑ x, μ x * w x ^ 2)
        + (T : ℝ) * ((T : ℝ) - 1) * (∑ x, μ x * w x) ^ 2 := hsq
  have hE2 : expLaw μ (fun f => X f)
      = (T : ℝ) * (∑ x, μ x * w x) := h1
  rw [hE1, hE2] at hfin
  rw [hXdef] at hfin
  beta_reduce at hfin
  have hT0 : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
  have hTT : (0 : ℝ) < (T : ℝ) ^ 2 := pow_pos hT0 2
  have hTne : ((T : ℝ)) ≠ 0 := ne_of_gt hT0
  have hs : (T : ℝ) ^ 2 * (((∑ x, μ x * w x ^ 2)
        - (∑ x, μ x * w x) ^ 2) / (T : ℝ))
      = (T : ℝ) * (∑ x, μ x * w x ^ 2) + (T : ℝ) * ((T : ℝ) - 1) * (∑ x, μ x * w x) ^ 2
        - 2 * (∑ x, μ x * w x) * (T : ℝ) * ((T : ℝ) * ∑ x, μ x * w x)
        + (T : ℝ) ^ 2 * (∑ x, μ x * w x) ^ 2 := by
    field_simp
    ring
  have hRT : (T : ℝ) ^ 2 * (((∑ x, μ x * w x ^ 2)
        - (∑ x, μ x * w x) ^ 2) / (T : ℝ))
      = (T : ℝ) * (∑ x, μ x * w x ^ 2)
        + (T : ℝ) * ((T : ℝ) - 1) * (∑ x, μ x * w x) ^ 2
        - 2 * (∑ x, μ x * w x) * (T : ℝ) * ((T : ℝ) * ∑ x, μ x * w x)
        + (T : ℝ) ^ 2 * (∑ x, μ x * w x) ^ 2 := by
    field_simp
    ring
  have hgoal2 : (T : ℝ) ^ 2 * (expLaw μ (fun f : Fin T → Fin M =>
      ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2))
      = (T : ℝ) ^ 2 * (((∑ x, μ x * w x ^ 2)
        - (∑ x, μ x * w x) ^ 2) / (T : ℝ)) := hfin.trans hRT.symm
  exact mul_left_cancel₀ (ne_of_gt hTT) hgoal2

end Headline

section LawUniversal

variable (μ : Fin M → ℝ)

/-- expLaw 的逐点单调。 -/
theorem expLaw_mono (hμ : ∀ x, 0 ≤ μ x)
    {g h : (Fin T → Fin M) → ℝ} (hgh : ∀ f, g f ≤ h f) :
    expLaw μ g ≤ expLaw μ h := by
  unfold expLaw
  refine Finset.sum_le_sum (fun f _ => ?_)
  exact mul_le_mul_of_nonneg_left (hgh f) (lawProd_nonneg μ hμ f)

/-- expLaw 与逐点求和换序。 -/
theorem expLaw_sum (g : Fin M → (Fin T → Fin M) → ℝ) :
    expLaw μ (fun f => ∑ i, g i f)
      = ∑ i, expLaw μ (fun f => g i f) := by
  unfold expLaw
  have hstep : ∀ f : Fin T → Fin M, lawProd μ f * (∑ i, g i f)
      = ∑ i, lawProd μ f * g i f := by
    intro f
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun f _ => hstep f), Finset.sum_comm]

/-- 加权绝对值界：`(E|X|)² ≤ E[X²]`（AM-GM 路线，需律非负）。 -/
theorem exp_abs_sq_le (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    (X : (Fin T → Fin M) → ℝ) :
    expLaw μ (fun f => |X f|) ^ 2 ≤ expLaw μ (fun f => X f ^ 2) := by
  have hQ : (0 : ℝ) ≤ expLaw μ (fun f => X f ^ 2) := by
    unfold expLaw
    exact Finset.sum_nonneg (fun f _ =>
      mul_nonneg (lawProd_nonneg μ hμ f) (sq_nonneg _))
  by_contra hcon
  push_neg at hcon
  have hE : (0 : ℝ) ≤ expLaw μ (fun f => |X f|) := by
    unfold expLaw
    exact Finset.sum_nonneg (fun f _ =>
      mul_nonneg (lawProd_nonneg μ hμ f) (abs_nonneg _))
  rcases eq_or_lt_of_le hE with hE0 | hEpos
  · rw [← hE0] at hcon
    norm_num at hcon
    linarith
  · have hEpos' : (0 : ℝ) < expLaw μ (fun f => |X f|) := hEpos
    have ham : ∀ f : Fin T → Fin M,
        |X f| ≤ (X f ^ 2 + expLaw μ (fun f => |X f|) ^ 2)
          / (2 * expLaw μ (fun f => |X f|)) := by
      intro f
      have h2E : (0 : ℝ) < 2 * expLaw μ (fun f => |X f|) := by linarith
      rw [le_div_iff₀ h2E]
      have hexp : 0 ≤ (|X f| - expLaw μ (fun f => |X f|)) ^ 2 := sq_nonneg _
      have habs : |X f| ^ 2 = X f ^ 2 := sq_abs (X f)
      have hopen : (|X f| - expLaw μ (fun f => |X f|)) ^ 2
          = |X f| ^ 2 - 2 * (|X f| * expLaw μ (fun f => |X f|))
            + (expLaw μ (fun f => |X f|)) ^ 2 := by ring
      rw [hopen, habs] at hexp
      ring_nf at hexp ⊢
      linarith
    have hmono := expLaw_mono μ hμ (g := fun f => |X f|)
      (h := fun f => (X f ^ 2 + expLaw μ (fun f => |X f|) ^ 2)
        / (2 * expLaw μ (fun f => |X f|))) ham
    have hsplit : expLaw μ (fun f =>
          (X f ^ 2 + (expLaw μ (fun f => |X f|)) ^ 2)
            / (2 * expLaw μ (fun f => |X f|)))
        = ((1 / (2 * expLaw μ (fun f => |X f|))) * expLaw μ (fun f => X f ^ 2)
          + (expLaw μ (fun f => |X f|)) ^ 2
            / (2 * expLaw μ (fun f => |X f|))) := by
      have hcong : expLaw μ (fun f =>
          (X f ^ 2 + (expLaw μ (fun f => |X f|)) ^ 2)
            / (2 * expLaw μ (fun f => |X f|)))
          = expLaw μ (fun f =>
            (1 / (2 * expLaw μ (fun f => |X f|))) * X f ^ 2
              + ((expLaw μ (fun f => |X f|)) ^ 2
                / (2 * expLaw μ (fun f => |X f|)))) :=
        expLaw_congr μ (fun f => by ring)
      have hlin := expLaw_linear μ (fun f => X f ^ 2)
        (fun _ : Fin T → Fin M => (expLaw μ (fun f => |X f|)) ^ 2
          / (2 * expLaw μ (fun f => |X f|)))
        (1 / (2 * expLaw μ (fun f => |X f|)))
      have hc := expLaw_const (T := T) μ hsum
        ((expLaw μ (fun f => |X f|)) ^ 2
          / (2 * expLaw μ (fun f => |X f|)))
      rw [hcong, hlin, hc]
    rw [hsplit] at hmono
    have h2E : ((2 : ℝ) * expLaw μ (fun f => |X f|)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ne_of_gt hEpos)
    have hkey : (expLaw μ (fun f => |X f|))
        * (2 * expLaw μ (fun f => |X f|))
        ≤ expLaw μ (fun f => X f ^ 2)
          + (expLaw μ (fun f => |X f|)) ^ 2 := by
      have hS : ((2 : ℝ) * expLaw μ (fun f => |X f|))
          * ((1 / (2 * expLaw μ (fun f => |X f|))) * expLaw μ (fun f => X f ^ 2)
            + (expLaw μ (fun f => |X f|)) ^ 2
              / (2 * expLaw μ (fun f => |X f|)))
          = expLaw μ (fun f => X f ^ 2)
            + (expLaw μ (fun f => |X f|)) ^ 2 := by
        field_simp
      have hmono2 : ((2 : ℝ) * expLaw μ (fun f => |X f|))
          * (expLaw μ (fun f => |X f|))
          ≤ ((2 : ℝ) * expLaw μ (fun f => |X f|))
            * ((1 / (2 * expLaw μ (fun f => |X f|))) * expLaw μ (fun f => X f ^ 2)
              + (expLaw μ (fun f => |X f|)) ^ 2
                / (2 * expLaw μ (fun f => |X f|))) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)
      rw [hS] at hmono2
      rw [mul_comm]
      exact hmono2
    nlinarith [hkey, hcon]

/-- 平方和引理：`(∑ a_i)² ≤ card · ∑ a_i²`（C-S 的 b=1 形式）。 -/
theorem sum_sq_le_card_sum_sq (a : Fin M → ℝ) :
    (∑ i : Fin M, a i) ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => (1 : ℝ))
  have h1 : ∑ i : Fin M, a i * 1 = ∑ i : Fin M, a i :=
    Finset.sum_congr rfl (fun i _ => mul_one _)
  rw [h1] at h
  norm_num at h
  exact h.trans_eq (by ring)

/-- **方向 2 · 定理 2.2（律普适 ℓ₁ 界）**：对一切显式非负律 μ，
`E[ℓ₁(p̂, μ)] ≤ √((M−1)/T)`——**均匀律是最坏律**：第三轮的均匀界
无需改写即对任意显式律普适。 -/
theorem exp_l1_le_law_universal (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    [NeZero M] [NeZero T] :
    expLaw μ (fun f : Fin T → Fin M =>
      ∑ i, |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)
      ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
  classical
  -- 每坐标：dev_i := p̂_i − μ_i；E|dev_i| 平方 ≤ μ_i(1−μ_i)/T
  set dev : (Fin T → Fin M) → Fin M → ℝ :=
    fun f i => ((countAt M T f i : ℝ) / (T : ℝ)) - μ i with hdev
  -- 1) 换序
  rw [show expLaw μ (fun f : Fin T → Fin M =>
        ∑ i, |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)
      = ∑ i, expLaw μ (fun f => |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|) from
    expLaw_sum μ (fun i f => |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)]
  -- 2) C-S：(∑ E|dev_i|)² ≤ M · ∑ (E|dev_i|)²
  have hCS := sum_sq_le_card_sum_sq (M := M)
    (fun i => expLaw μ (fun f : Fin T → Fin M =>
      |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|))
  -- 3) 每坐标 (E|dev_i|)² ≤ E[dev_i²] = μ_i(1−μ_i)/T
  have hper : ∀ i : Fin M,
      (expLaw μ (fun f : Fin T → Fin M =>
        |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2
      ≤ μ i * (1 - μ i) / (T : ℝ) := by
    intro i
    have h1 := exp_abs_sq_le (T := T) μ hμ hsum
      (fun f : Fin T → Fin M => ((countAt M T f i : ℝ) / (T : ℝ)) - μ i)
    have h2 := exp_sq_dev_gen (T := T) μ hsum i
    calc (expLaw μ (fun f : Fin T → Fin M =>
            |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2
        ≤ expLaw μ (fun f : Fin T → Fin M =>
            (((countAt M T f i : ℝ) / (T : ℝ)) - μ i) ^ 2) := h1
      _ = μ i * (1 - μ i) / (T : ℝ) := h2
  -- 4) 汇总：∑ μ_i(1−μ_i) = 1 − ∑μ²  且 ∑μ² ≥ 1/M
  have hsumu : ∑ i, μ i * (1 - μ i)
      = 1 - ∑ i, μ i ^ 2 := by
    have hpt : ∀ i : Fin M, μ i * (1 - μ i) = μ i - μ i ^ 2 :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i),
      Finset.sum_sub_distrib, hsum]
  have hmusq : (1 : ℝ) / M ≤ ∑ i, μ i ^ 2 := by
    have h2 := sum_sq_le_card_sum_sq (M := M) μ
    rw [hsum] at h2
    rw [mul_comm] at h2
    have hMpos : (0 : ℝ) < ((M : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    rw [div_le_iff₀ hMpos]
    linarith
  -- 5) 目标：LHS ≤ √((M−1)/T)；用平方两侧（LHS ≥ 0，RHS ≥ 0）
  have hL0 : (0 : ℝ) ≤ ∑ i, expLaw μ (fun f : Fin T → Fin M =>
      |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|) :=
    Finset.sum_nonneg (fun i _ => by
      unfold expLaw
      exact Finset.sum_nonneg (fun f _ =>
        mul_nonneg (lawProd_nonneg μ hμ f) (abs_nonneg _)))
  have hchain : (∑ i, expLaw μ (fun f : Fin T → Fin M =>
      |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2
      ≤ ((M - 1 : ℕ) : ℝ) / (T : ℝ) := by
    have hTpos : (0 : ℝ) < ((T : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
    have hMpos : (0 : ℝ) < ((M : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    have hs0 : ∑ i : Fin M, (expLaw μ (fun f : Fin T → Fin M =>
          |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2
        ≤ ∑ i : Fin M, μ i * (1 - μ i) / (T : ℝ) :=
      Finset.sum_le_sum (fun i _ => hper i)
    have hsd : ∑ i : Fin M, μ i * (1 - μ i) / (T : ℝ)
        = (1 - ∑ i, μ i ^ 2) / (T : ℝ) := by
      have hd : ∀ i : Fin M, μ i * (1 - μ i) / (T : ℝ)
          = (μ i - μ i ^ 2) / (T : ℝ) := fun i => by congr 1; ring
      rw [Finset.sum_congr rfl (fun i _ => hd i), ← Finset.sum_div,
        Finset.sum_sub_distrib, hsum]
    have hs1 : (∑ i : Fin M, (expLaw μ (fun f : Fin T → Fin M =>
          |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2) * (T : ℝ)
        ≤ 1 - ∑ i, μ i ^ 2 := by
      rw [← le_div_iff₀ hTpos, ← hsd]
      exact hs0
    have h1Q : (1 : ℝ) - ∑ i, μ i ^ 2
        ≤ ((M - 1 : ℕ) : ℝ) / ((M : ℕ) : ℝ) := by
      have hMc : ((M - 1 : ℕ) : ℝ) = ((M : ℕ) : ℝ) - 1 := by
        have hMn : (1 : ℕ) ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
        have h0 : (((M - 1 : ℕ) : ℝ)) = (((M : ℕ) : ℝ)) - ((1 : ℕ) : ℝ) :=
          Nat.cast_sub hMn
        norm_num at h0
        exact h0
      rw [hMc, sub_div, div_self (ne_of_gt hMpos)]
      linarith
    have hMST : ((M : ℕ) : ℝ) * (∑ i : Fin M, (expLaw μ (fun f : Fin T → Fin M =>
          |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2)
        ≤ ((M - 1 : ℕ) : ℝ) / (T : ℝ) := by
      rw [le_div_iff₀ hTpos]
      have hc : ((M : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) / ((M : ℕ) : ℝ))
          = ((M - 1 : ℕ) : ℝ) :=
        mul_div_cancel₀ _ (ne_of_gt hMpos)
      have hstep1 : ((M : ℕ) : ℝ) * ((∑ i : Fin M, (expLaw μ (fun f : Fin T → Fin M =>
          |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2) * (T : ℝ))
          ≤ ((M : ℕ) : ℝ) * (1 - ∑ i, μ i ^ 2) :=
        mul_le_mul_of_nonneg_left hs1 (le_of_lt hMpos)
      have hstep2 : ((M : ℕ) : ℝ) * (1 - ∑ i, μ i ^ 2)
          ≤ ((M - 1 : ℕ) : ℝ) := by
        refine (mul_le_mul_of_nonneg_left h1Q (le_of_lt hMpos)).trans ?_
        rw [hc]
      calc ((M : ℕ) : ℝ) * (∑ i : Fin M, (expLaw μ (fun f : Fin T → Fin M =>
            |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2) * (T : ℝ)
          = ((M : ℕ) : ℝ) * ((∑ i : Fin M, (expLaw μ (fun f : Fin T → Fin M =>
            |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2) * (T : ℝ)) := by ring
        _ ≤ ((M : ℕ) : ℝ) * (1 - ∑ i, μ i ^ 2) := hstep1
        _ ≤ ((M - 1 : ℕ) : ℝ) := hstep2
    exact hCS.trans hMST
  have hRnn : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) / (T : ℝ) := by
    have hMpos : (0 : ℝ) < ((M : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    have hTpos : (0 : ℝ) < ((T : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
    have hc : ((M - 1 : ℕ) : ℝ) = (((M : ℕ) : ℝ)) - (((1 : ℕ) : ℝ)) :=
      Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne M))
    apply div_nonneg
    · rw [hc]; linarith
    · linarith
  by_contra hcon
  push_neg at hcon
  have hlt2 : ((Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)))) ^ 2
      < (∑ i, expLaw μ (fun f : Fin T → Fin M =>
        |((countAt M T f i : ℝ) / (T : ℝ)) - μ i|)) ^ 2 := by
    have hsnn : (0 : ℝ) ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) :=
      Real.sqrt_nonneg _
    nlinarith [hcon, hsnn, hL0]
  rw [Real.sq_sqrt hRnn] at hlt2
  linarith


/-- **方向 1 · 引理 1B（参与率界）**：块直径 Δ 下样本均值的方差上界
`E[(mean − E mean)²] ≤ Δ²·(1 − Σ q²)/(2T)`。以参与率 PR := 1/Σq² 读出即
`(Δ²/2T)·(1 − 1/PR)`：聚合块越深（Σq² 越小、参与率越高），读出噪声上界越大——
与引理 1A 的方差传播一起构成「方差–参与稀释」权衡的方差侧。
证明：配对恒等式 `2·(A − B²) = Σ_{r,s} q_r q_s (w_r − w_s)²` + 逐点直径界
+ 非对角质量 `Σ_{r≠s} q_r q_s = 1 − Σ q²`。 -/
theorem var_sample_mean_le_diam (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1)
    [NeZero T] (w : Fin M → ℝ) (Δ : ℝ)
    (hΔ : ∀ r s : Fin M, |w r - w s| ≤ Δ) :
    expLaw μ (fun f : Fin T → Fin M =>
      ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2)
      ≤ Δ ^ 2 * (1 - ∑ x, μ x ^ 2) / (2 * (T : ℝ)) := by
  have hTpos : (0 : ℝ) < ((T : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
  have h1A := var_sample_mean (T := T) μ hsum w
  rw [h1A]
  -- 配对恒等式
  have hpair : 2 * ((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2)
      = ∑ r, ∑ s, μ r * μ s * (w r - w s) ^ 2 := by
    have h1 : ∀ r s : Fin M, μ r * μ s * (w r - w s) ^ 2
        = (μ r * w r ^ 2) * μ s - 2 * ((μ r * w r) * (μ s * w s))
          + μ r * (μ s * w s ^ 2) := by
      intro r s; ring
    have hsplit : ∑ r, ∑ s, μ r * μ s * (w r - w s) ^ 2
        = ∑ r, ∑ s, (μ r * w r ^ 2) * μ s
          - ∑ r, ∑ s, 2 * ((μ r * w r) * (μ s * w s))
          + ∑ r, ∑ s, μ r * (μ s * w s ^ 2) := by
      rw [Finset.sum_congr rfl (fun r _ =>
          Finset.sum_congr rfl (fun s _ => h1 r s))]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have d1 : ∑ r, ∑ s, (μ r * w r ^ 2) * μ s
        = (∑ x, μ x * w x ^ 2) * (∑ x, μ x) :=
      (Fintype.sum_mul_sum (fun r : Fin M => μ r * w r ^ 2)
        (fun s : Fin M => μ s)).symm
    have d2 : ∑ r, ∑ s, 2 * ((μ r * w r) * (μ s * w s))
        = 2 * ((∑ x, μ x * w x) * (∑ x, μ x * w x)) := by
      have e1 : ∀ r : Fin M, ∑ s, 2 * ((μ r * w r) * (μ s * w s))
          = 2 * ∑ s, (μ r * w r) * (μ s * w s) :=
        fun r => (Finset.mul_sum Finset.univ
          (fun s => (μ r * w r) * (μ s * w s)) 2).symm
      have e2 : ∑ r, 2 * ∑ s, (μ r * w r) * (μ s * w s)
          = 2 * ∑ r, ∑ s, (μ r * w r) * (μ s * w s) :=
        (Finset.mul_sum Finset.univ
          (fun r => ∑ s, (μ r * w r) * (μ s * w s)) 2).symm
      have e3 : ∑ r, ∑ s, (μ r * w r) * (μ s * w s)
          = (∑ x, μ x * w x) * (∑ x, μ x * w x) :=
        (Fintype.sum_mul_sum (fun r : Fin M => μ r * w r)
          (fun s : Fin M => μ s * w s)).symm
      rw [Finset.sum_congr rfl (fun r _ => e1 r), e2, e3]
    have d3 : ∑ r, ∑ s, μ r * (μ s * w s ^ 2)
        = (∑ x, μ x) * (∑ x, μ x * w x ^ 2) :=
      (Fintype.sum_mul_sum (fun r : Fin M => μ r)
        (fun s : Fin M => μ s * w s ^ 2)).symm
    rw [hsplit, d1, d2, d3, hsum]
    ring
  -- 对角项为零：非对角和 = 全和
  have hoffeq : ∑ r, ∑ s ∈ Finset.univ.erase r, μ r * μ s * (w r - w s) ^ 2
      = ∑ r, ∑ s, μ r * μ s * (w r - w s) ^ 2 := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    exact Finset.sum_erase _ (by simp)
  -- 逐点直径界
  have hpt : ∀ r s : Fin M,
      μ r * μ s * (w r - w s) ^ 2 ≤ Δ ^ 2 * (μ r * μ s) := by
    intro r s
    have hΔp : (0 : ℝ) ≤ Δ := le_trans (abs_nonneg _) (hΔ r s)
    have hdnn : (0 : ℝ) ≤ |w r - w s| := abs_nonneg _
    have hst1 : |w r - w s| * |w r - w s| ≤ Δ * |w r - w s| :=
      mul_le_mul_of_nonneg_right (hΔ r s) hdnn
    have hst2 : Δ * |w r - w s| ≤ Δ * Δ :=
      mul_le_mul_of_nonneg_left (hΔ r s) hΔp
    have h2 : (w r - w s) ^ 2 ≤ Δ ^ 2 := by
      have hΔp : (0 : ℝ) ≤ Δ := le_trans (abs_nonneg _) (hΔ r s)
      have hdnn : (0 : ℝ) ≤ |w r - w s| := abs_nonneg _
      rw [← sq_abs (w r - w s), pow_two]
      nlinarith [hΔ r s, hΔp, hdnn]
    have hcomm : (w r - w s) ^ 2 * (μ r * μ s)
        = μ r * μ s * (w r - w s) ^ 2 := by ring
    exact hcomm ▸ (mul_le_mul_of_nonneg_right h2
      (mul_nonneg (hμ r) (hμ s)))
  have hSoff : ∑ r, ∑ s ∈ Finset.univ.erase r, μ r * μ s * (w r - w s) ^ 2
      ≤ ∑ r, ∑ s ∈ Finset.univ.erase r, Δ ^ 2 * (μ r * μ s) :=
    Finset.sum_le_sum (fun r _ =>
      Finset.sum_le_sum (fun s _ => hpt r s))
  have hfac : ∑ r, ∑ s ∈ Finset.univ.erase r, Δ ^ 2 * (μ r * μ s)
      = Δ ^ 2 * ∑ r, ∑ s ∈ Finset.univ.erase r, μ r * μ s := by
    have ein : ∀ r : Fin M, ∑ s ∈ Finset.univ.erase r, Δ ^ 2 * (μ r * μ s)
        = Δ ^ 2 * ∑ s ∈ Finset.univ.erase r, μ r * μ s :=
      fun r => (Finset.mul_sum (Finset.univ.erase r)
        (fun s => μ r * μ s) (Δ ^ 2 : ℝ)).symm
    have eout : ∑ r : Fin M, Δ ^ 2 * ∑ s ∈ Finset.univ.erase r, μ r * μ s
        = Δ ^ 2 * ∑ r : Fin M, ∑ s ∈ Finset.univ.erase r, μ r * μ s :=
      (Finset.mul_sum Finset.univ
        (fun r => ∑ s ∈ Finset.univ.erase r, μ r * μ s) (Δ ^ 2 : ℝ)).symm
    rw [Finset.sum_congr rfl (fun r _ => ein r), eout]
  -- 非对角质量 = 1 − Σμ²
  have hmass : ∑ r, ∑ s ∈ Finset.univ.erase r, μ r * μ s
      = 1 - ∑ x, μ x ^ 2 := by
    have hin : ∀ r : Fin M, ∑ s ∈ Finset.univ.erase r, μ s = 1 - μ r := by
      intro r
      have he := Finset.add_sum_erase
        (Finset.univ : Finset (Fin M)) μ (Finset.mem_univ r)
      rw [hsum] at he
      linarith
    have hinner : ∀ r : Fin M,
        ∑ s ∈ Finset.univ.erase r, μ r * μ s
          = μ r * (1 - μ r) := by
      intro r
      rw [← Finset.mul_sum, hin r]
    have hpt2 : ∀ r : Fin M, μ r * (1 - μ r) = μ r - μ r * μ r := fun r => by ring
    have hnorm : ∑ x, μ x * μ x = ∑ x, μ x ^ 2 :=
      Finset.sum_congr rfl (fun x _ => by rw [pow_two])
    rw [Finset.sum_congr rfl (fun r _ => hinner r),
      Finset.sum_congr rfl (fun r _ => hpt2 r),
      Finset.sum_sub_distrib, hsum, hnorm]
  -- 汇总
  have hS : ∑ r, ∑ s, μ r * μ s * (w r - w s) ^ 2
      ≤ Δ ^ 2 * (1 - ∑ x, μ x ^ 2) := by
    rw [← hoffeq]
    exact (hSoff.trans (le_of_eq hfac)).trans (by rw [hmass])
  have hkey : 2 * ((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2)
      ≤ Δ ^ 2 * (1 - ∑ x, μ x ^ 2) := by
    rw [hpair]
    exact hS
  -- 收尾：除法两侧同除数
  have h2T : (0 : ℝ) < 2 * (T : ℝ) := by linarith
  rw [div_le_div_iff₀ hTpos h2T]
  have hmul := mul_le_mul_of_nonneg_right hkey (le_of_lt hTpos)
  have hL2 : ((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2) * (2 * (T : ℝ))
      = 2 * ((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2) * (T : ℝ) := by ring
  rw [hL2]
  exact hmul


/-- **方向 1 · 引理 1C（信号稀释）**：任意两律 q、p 下期望读出差
`|Σ q w − Σ p w| ≤ Δ · Σ|q − p|`。取 p := u（块内均匀律）时右端为
`2Δ · TV(q, u)`（TV := ½Σ|q−u|）：Born 权重越偏离块均匀，期望读出
相对均匀块均值的信号偏置越大（稀释项由总变差控制）。
证明：以 E_p[w] 为中心化常数（Σ(q−p) = 0 不改变差值），且
`|w_r − E_p w| = |Σ_s p_s (w_r − w_s)| ≤ Σ_s p_s · Δ = Δ`。 -/
theorem readout_dilution (q : Fin M → ℝ) (_hq : ∀ x, 0 ≤ q x)
    (hqsum : ∑ x, q x = 1) (p : Fin M → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hpsum : ∑ x, p x = 1) (w : Fin M → ℝ) (Δ : ℝ)
    (hΔ : ∀ r s : Fin M, |w r - w s| ≤ Δ) :
    |∑ x, q x * w x - ∑ x, p x * w x| ≤ Δ * ∑ x, |q x - p x| := by
  set c : ℝ := ∑ x, p x * w x with hcdef
  have hsplit : ∑ x, q x * w x - ∑ x, p x * w x
      = ∑ x, (q x - p x) * w x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hzero : ∑ x, (q x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, hqsum, hpsum]
    ring
  have hcent : ∑ x, (q x - p x) * w x
      = ∑ x, (q x - p x) * (w x - c) := by
    have hsub : ∀ x : Fin M, (q x - p x) * w x
        = (q x - p x) * (w x - c) + (q x - p x) * c := fun x => by ring
    have h1 : ∑ x, (q x - p x) * w x
        = ∑ x, ((q x - p x) * (w x - c) + (q x - p x) * c) :=
      Finset.sum_congr rfl (fun x _ => hsub x)
    have h2 : ∑ x, ((q x - p x) * (w x - c) + (q x - p x) * c)
        = ∑ x, (q x - p x) * (w x - c) + ∑ x, (q x - p x) * c :=
      Finset.sum_add_distrib
    have h3 : ∑ x, (q x - p x) * c = (∑ x, (q x - p x)) * c :=
      (Finset.sum_mul Finset.univ (fun x => q x - p x) c).symm
    rw [h1, h2, h3, hzero]
    ring
  have hcenter : ∀ r : Fin M, |w r - c| ≤ Δ := by
    intro r
    have hwc : w r - c = ∑ s, p s * (w r - w s) := by
      have hps : ∑ s, p s * (w r - w s)
          = ∑ s, (p s * w r - p s * w s) :=
        Finset.sum_congr rfl (fun s _ => by ring)
      have hA : ∑ s, p s * w r = (∑ s, p s) * w r :=
        (Finset.sum_mul Finset.univ (fun s => p s) (w r)).symm
      rw [hps, Finset.sum_sub_distrib, hA, hpsum, hcdef]
      ring
    rw [hwc]
    calc |∑ s, p s * (w r - w s)| ≤ ∑ s, |p s * (w r - w s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, p s * Δ :=
          Finset.sum_le_sum (fun s _ => by
            rw [abs_mul, abs_of_nonneg (hp s)]
            exact mul_le_mul_of_nonneg_left (hΔ r s) (hp s))
      _ = (∑ s, p s) * Δ :=
          (Finset.sum_mul Finset.univ (fun s => p s) Δ).symm
      _ = Δ := by rw [hpsum]; ring
  rw [hsplit, hcent]
  calc |∑ x, (q x - p x) * (w x - c)|
      ≤ ∑ x, |(q x - p x) * (w x - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |q x - p x| * Δ :=
        Finset.sum_le_sum (fun x _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hcenter x) (abs_nonneg _))
    _ = (∑ x, |q x - p x|) * Δ :=
        (Finset.sum_mul Finset.univ (fun x => |q x - p x|) Δ).symm
    _ = Δ * ∑ x, |q x - p x| := by ring

/-- 期望的加法拆分（私有辅助：`expLaw_linear` 的 r=1 平直形式）。 -/
private theorem expLaw_add (q : Fin M → ℝ) (X Y : (Fin T → Fin M) → ℝ) :
    expLaw q (fun f => X f + Y f) = expLaw q X + expLaw q Y := by
  have hc : expLaw q (fun f : Fin T → Fin M => X f + Y f)
      = expLaw q (fun f : Fin T → Fin M => 1 * X f + Y f) :=
    expLaw_congr (T := T) q (fun f => by rw [one_mul])
  rw [hc, expLaw_linear (T := T) q X Y 1]
  ring

/-- **方向 1 · 定理 1D 前置（精确分解）**：读出对任意目标均值的均方
误差精确分解为「方差 + 偏置平方」：
`E[(ŵ − ū)²] = Var_q(ŵ) + (Σq w − Σu w)²`——样本均值无偏
（`E[ŵ] = Σq w`，由 `exp_sum_g`）使交叉项消失，方差项由 1A 精确给出。
把 1D 的 (a+b)² 路线 2× 常数同时降到 1× 的关键。 -/
theorem readout_error_decomposition (q : Fin M → ℝ) (_hq : ∀ x, 0 ≤ q x)
    (hqsum : ∑ x, q x = 1) [NeZero T] (w : Fin M → ℝ)
    (u : Fin M → ℝ) (_hu : ∀ x, 0 ≤ u x) (_husum : ∑ x, u x = 1) :
    expLaw q (fun f : Fin T → Fin M =>
      ((∑ t, w (f t)) / (T : ℝ) - ∑ x, u x * w x) ^ 2)
      = ((∑ x, q x * w x ^ 2) - (∑ x, q x * w x) ^ 2) / (T : ℝ)
        + (∑ x, q x * w x - ∑ x, u x * w x) ^ 2 := by
  classical
  have hT0 : ((T : ℝ)) ≠ 0 := by exact_mod_cast (NeZero.ne T)
  -- 无偏性 E[ŵ] = Σq w
  have hEw : expLaw q (fun f : Fin T → Fin M => (∑ t, w (f t)) / (T : ℝ))
      = ∑ x, q x * w x := by
    have hc : expLaw q (fun f : Fin T → Fin M => (∑ t, w (f t)) / (T : ℝ))
        = expLaw q (fun f : Fin T → Fin M =>
            (T : ℝ)⁻¹ * ∑ t, w (f t) + (0 : ℝ)) :=
      expLaw_congr (T := T) q (fun f => by rw [div_eq_inv_mul]; ring)
    rw [hc, expLaw_linear (T := T) q
      (fun f : Fin T → Fin M => ∑ t, w (f t))
      (fun _ : Fin T → Fin M => (0 : ℝ)) ((T : ℝ)⁻¹),
      expLaw_const (T := T) q hqsum (0 : ℝ),
      exp_sum_g (T := T) q w hqsum]
    rw [← mul_assoc, inv_mul_cancel₀ hT0, one_mul, add_zero]
  -- 中心化偏差的期望为零
  have hEdev : expLaw q (fun f : Fin T → Fin M =>
      (∑ t, w (f t)) / (T : ℝ) - ∑ x, q x * w x) = 0 := by
    have hc : expLaw q (fun f : Fin T → Fin M =>
          (∑ t, w (f t)) / (T : ℝ) - ∑ x, q x * w x)
        = expLaw q (fun f : Fin T → Fin M =>
            1 * ((∑ t, w (f t)) / (T : ℝ)) + (-(∑ x, q x * w x) : ℝ)) :=
      expLaw_congr (T := T) q (fun f => by
        rw [one_mul, sub_eq_add_neg])
    rw [hc, expLaw_linear (T := T) q
      (fun f : Fin T → Fin M => (∑ t, w (f t)) / (T : ℝ))
      (fun _ : Fin T → Fin M => (-(∑ x, q x * w x) : ℝ)) 1,
      hEw, expLaw_const (T := T) q hqsum _]
    ring
  -- 逐点展开（交叉项并入第二括号）
  have hpt : ∀ f : Fin T → Fin M,
      ((∑ t, w (f t)) / (T : ℝ) - ∑ x, u x * w x) ^ 2
        = ((∑ t, w (f t)) / (T : ℝ) - ∑ x, q x * w x) ^ 2
          + (2 * (∑ x, q x * w x - ∑ x, u x * w x)
              * ((∑ t, w (f t)) / (T : ℝ) - ∑ x, q x * w x)
            + (∑ x, q x * w x - ∑ x, u x * w x) ^ 2) := fun f => by ring
  rw [expLaw_congr (T := T) q hpt, expLaw_add (T := T) q]
  -- 第二项 = 偏置平方（交叉项期望为零）
  have hsecond : expLaw q (fun f : Fin T → Fin M =>
      2 * (∑ x, q x * w x - ∑ x, u x * w x)
        * ((∑ t, w (f t)) / (T : ℝ) - ∑ x, q x * w x)
      + (∑ x, q x * w x - ∑ x, u x * w x) ^ 2)
      = (∑ x, q x * w x - ∑ x, u x * w x) ^ 2 := by
    rw [expLaw_linear (T := T) q
      (fun f : Fin T → Fin M => (∑ t, w (f t)) / (T : ℝ) - ∑ x, q x * w x)
      (fun _ : Fin T → Fin M => (∑ x, q x * w x - ∑ x, u x * w x) ^ 2)
      (2 * (∑ x, q x * w x - ∑ x, u x * w x)),
      expLaw_const (T := T) q hqsum _, hEdev, mul_zero, zero_add]
  rw [hsecond, var_sample_mean (T := T) q hqsum w]

/-- **方向 1 · 定理 1D（读出误差预算：权衡不等式，锐化常数）**：Born
读出对块均匀目标的均方误差被「shot 噪声 + 信号稀释」两项预算控制：
`E[(ŵ̂ − ū)²] ≤ Δ²(1 − Σq²)/(2T) + Δ² · (Σ|q − u|)²`。
第一项是引理 1B 的参与率侧噪声（原样，无放大），第二项是引理 1C 的
稀释侧偏置平方（1×，原 2×）。锐化来自精确分解
`readout_error_decomposition`（无偏性使交叉项消失），替代旧
`(a+b)² ≤ 2a² + 2b²` 路线——两项常数同时从 2× 降到 1×。 -/
theorem readout_error_budget (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hqsum : ∑ x, q x = 1) [NeZero M] [NeZero T] (w : Fin M → ℝ) (Δ : ℝ) (hΔ : ∀ r s : Fin M, |w r - w s| ≤ Δ)
    (u : Fin M → ℝ) (hu : ∀ x, 0 ≤ u x) (husum : ∑ x, u x = 1) :
    expLaw q (fun f : Fin T → Fin M =>
      ((∑ t, w (f t)) / (T : ℝ) - ∑ x, u x * w x) ^ 2)
      ≤ Δ ^ 2 * (1 - ∑ x, q x ^ 2) / (2 * (T : ℝ))
        + Δ ^ 2 * (∑ x, |q x - u x|) ^ 2 := by
  have hdec := readout_error_decomposition (T := T) q hq hqsum w u hu husum
  have h1B := var_sample_mean_le_diam (T := T) q hq hqsum w Δ hΔ
  rw [var_sample_mean (T := T) q hqsum w] at h1B
  have hdil := readout_dilution q hq hqsum u hu husum w Δ hΔ
  have hΔp : (0 : ℝ) ≤ Δ :=
    le_trans (abs_nonneg (w 0 - w 0)) (hΔ 0 0)
  have hSnn : (0 : ℝ) ≤ ∑ x, |q x - u x| :=
    Finset.sum_nonneg (fun x _ => abs_nonneg _)
  have hcsq : (∑ x, q x * w x - ∑ x, u x * w x) ^ 2
      ≤ Δ ^ 2 * (∑ x, |q x - u x|) ^ 2 := by
    have h0 : (∑ x, q x * w x - ∑ x, u x * w x) ^ 2
        ≤ (Δ * ∑ x, |q x - u x|) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (mul_nonneg hΔp hSnn)]
      exact hdil
    rw [mul_pow] at h0
    exact h0
  rw [hdec]
  exact add_le_add h1B hcsq

end LawUniversal





section Tradeoff

/-- **离散介值（交叉点存在）**：步降函数 f 与步升函数 g，若在 0 处
`g 0 ≤ f 0`、在 n 处 `f n ≤ g n`，则存在交叉深度 mc ≤ n：
交叉前 g ≤ f、交叉后 f ≤ g。 -/
theorem exists_crossing (f g : ℕ → ℝ)
    (hf : ∀ k, f (k + 1) ≤ f k) (hg : ∀ k, g k ≤ g (k + 1))
    {n : ℕ} (h0 : g 0 ≤ f 0) (hn : f n ≤ g n) :
    ∃ mc ≤ n, g mc ≤ f mc ∧ f (mc + 1) ≤ g (mc + 1) := by
  classical
  have hSn : ((Finset.range (n + 1)).filter (fun m => g m ≤ f m)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨by simp, h0⟩⟩
  obtain ⟨mc, hmemc, hmax⟩ := ((Finset.range (n + 1)).filter
    (fun m => g m ≤ f m)).exists_max_image id hSn
  have hgmf : g mc ≤ f mc := (Finset.mem_filter.mp hmemc).2
  have hmcn : mc ≤ n :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmemc).1)
  refine ⟨mc, hmcn, hgmf, ?_⟩
  rcases Nat.eq_or_lt_of_le hmcn with heq | hlt
  · -- mc = n：由 hn 与 hgmf 得 f n = g n，链式推出 f (n+1) ≤ g (n+1)
    have hgmfn : g n ≤ f n := by rw [← heq]; exact hgmf
    have hfn : f n = g n := le_antisymm hn hgmfn
    have h1 : f (n + 1) ≤ f n := hf n
    have h2 : g n ≤ g (n + 1) := hg n
    calc f (mc + 1) = f (n + 1) := by rw [heq]
      _ ≤ f n := h1
      _ = g n := hfn
      _ ≤ g (n + 1) := h2
      _ = g (mc + 1) := by rw [heq]
  · -- mc < n：若 g (mc+1) ≤ f (mc+1) 则与 mc 的最大性矛盾
    have hmem : mc + 1 ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.succ_lt_succ hlt)
    have hnot : ¬ (g (mc + 1) ≤ f (mc + 1)) := by
      intro hcon
      have hmem' : mc + 1 ∈ (Finset.range (n + 1)).filter (fun m => g m ≤ f m) :=
        Finset.mem_filter.mpr ⟨hmem, hcon⟩
      have hle : mc + 1 ≤ mc := hmax (mc + 1) hmem'
      exact Nat.not_succ_le_self mc hle
    exact (not_le.mp hnot).le


/-- **甜点定理（最优聚合深度存在）**：f（噪声预算）步降、g（稀释预算）步升，
两端交叉（`g 0 ≤ f 0`、`f n ≤ g n`）时，总预算 `E = f + g` 在 `[0, n]` 上
取得最小——最优深度 mo 存在——且被夹逼：地板 `g 0 + f n ≤ E mo`
（两预算的极端值恒下界一切深度的 E），上界 `E mo ≤ f mc + g (mc+1)`
（交叉深度 mc 处的桥和）。这是「方差下降 vs 参与稀释」权衡的甜点形式化。 -/
theorem exists_sweet_spot (f g : ℕ → ℝ)
    (hf : ∀ k, f (k + 1) ≤ f k) (hg : ∀ k, g k ≤ g (k + 1))
    {n : ℕ} (h0 : g 0 ≤ f 0) (hn : f n ≤ g n) :
    ∃ mc mo : ℕ, mc ≤ n ∧ mo ≤ n
      ∧ g mc ≤ f mc ∧ f (mc + 1) ≤ g (mc + 1)
      ∧ (∀ k ≤ n, f mo + g mo ≤ f k + g k)
      ∧ g 0 + f n ≤ f mo + g mo
      ∧ f mo + g mo ≤ f mc + g (mc + 1) := by
  classical
  obtain ⟨mc, hmcn, hcross1, hcross2⟩ := exists_crossing f g hf hg h0 hn
  have hf' : ∀ k m, k ≤ m → f m ≤ f k := by
    intro k m hkm
    induction m with
    | zero => rw [Nat.le_zero.mp hkm]
    | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · exact le_trans (hf m) (ih (Nat.le_of_lt_succ hlt))
      · rw [Nat.le_antisymm hkm hge]
  have hg' : ∀ k m, k ≤ m → g k ≤ g m := by
    intro k m hkm
    induction m with
    | zero => rw [Nat.le_zero.mp hkm]
    | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (hg m)
      · rw [Nat.le_antisymm hkm hge]
  have hnb : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨mo, hmoin, hmo⟩ := (Finset.range (n + 1)).exists_min_image
    (fun k => f k + g k) hnb
  have hmon : mo ≤ n :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hmoin)
  refine ⟨mc, mo, hmcn, hmon, hcross1, hcross2,
    fun k hk => hmo k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), ?_, ?_⟩
  · have h1 : f n ≤ f mo := hf' mo n hmon
    have h2 : g 0 ≤ g mo := hg' 0 mo (Nat.zero_le mo)
    linarith
  · have hminmc : f mo + g mo ≤ f mc + g mc :=
      hmo mc (Finset.mem_range.mpr (Nat.lt_succ_of_le hmcn))
    have hgg : g mc ≤ g (mc + 1) := hg mc
    linarith

/-- **方向 1 · 定理 1E（读出甜点：固定每块 shots 的深度族，锐化常数）**：
把定理 1D 的两项预算按深度参数化——`noise k := Δ²(1−Σq_k²)/(2T)`
（步降假设：更深块的参与稀释主导噪声）、`dil k := Δ²(Σ|q_k−u_k|)²`
（步升假设：块均匀随深度变平）——在两端交叉假设下存在预算最优深度 mo：
部署在该深度上的**实际均方误差** `E[ŵ̂−ū]²` 不超过**每个**深度的预算
`noise k + dil k`，且预算被地板/桥和夹逼。单调性与交叉是族 `(q_k, u_k)`
的建模假设（诚实边界：由 Born 结构与实验曲线 motivating，不作为定理
导出）。预算常数随 1D 锐化（噪声 1× 1B 原样、稀释 1×）。 -/
theorem readout_sweet_spot
    (q u w : ℕ → Fin M → ℝ)
    (hq : ∀ m x, 0 ≤ q m x) (hqsum : ∀ m, ∑ x, q m x = 1)
    (hu : ∀ m x, 0 ≤ u m x) (husum : ∀ m, ∑ x, u m x = 1)
    {Δ : ℝ} (hΔ : ∀ m r s, |w m r - w m s| ≤ Δ)
    [NeZero T] [NeZero M]
    {n : ℕ}
    (hnoise : ∀ k, Δ ^ 2 * (1 - ∑ x, q (k + 1) x ^ 2) / (2 * (T : ℝ))
      ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * (T : ℝ)))
    (hdil : ∀ k, (∑ x, |q k x - u k x|) ^ 2
      ≤ (∑ x, |q (k + 1) x - u (k + 1) x|) ^ 2)
    (h0 : Δ ^ 2 * (∑ x, |q 0 x - u 0 x|) ^ 2
      ≤ Δ ^ 2 * (1 - ∑ x, q 0 x ^ 2) / (2 * (T : ℝ)))
    (hn : Δ ^ 2 * (1 - ∑ x, q n x ^ 2) / (2 * (T : ℝ))
      ≤ Δ ^ 2 * (∑ x, |q n x - u n x|) ^ 2) :
    ∃ mc mo : ℕ, mc ≤ n ∧ mo ≤ n
      ∧ (∀ k ≤ n, expLaw (q mo) (fun f : Fin T → Fin M =>
          ((∑ t, w mo (f t)) / (T : ℝ) - ∑ x, u mo x * w mo x) ^ 2)
        ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * (T : ℝ))
          + Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2) := by
  classical
  have hbudget : ∀ k, expLaw (q k) (fun f : Fin T → Fin M =>
      ((∑ t, w k (f t)) / (T : ℝ) - ∑ x, u k x * w k x) ^ 2)
      ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * (T : ℝ))
        + Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2 := by
    intro k
    exact readout_error_budget (T := T) (M := M) (q k) (hq k) (hqsum k)
      (w k) Δ (hΔ k) (u k) (hu k) (husum k)
  have hdil' : ∀ k, Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2
      ≤ Δ ^ 2 * (∑ x, |q (k + 1) x - u (k + 1) x|) ^ 2 :=
    fun k => mul_le_mul_of_nonneg_left (hdil k) (by positivity)
  obtain ⟨mc, mo, hmcn, hmon, _, _, hmin, _, _⟩ := exists_sweet_spot
    (fun k => Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * (T : ℝ)))
    (fun k => Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2)
    hnoise hdil' h0 hn
  refine ⟨mc, mo, hmcn, hmon, ?_⟩
  intro k hk
  have hmoBudget := hbudget mo
  have hchain := hmin k hk
  calc expLaw (q mo) (fun f : Fin T → Fin M =>
        ((∑ t, w mo (f t)) / (T : ℝ) - ∑ x, u mo x * w mo x) ^ 2)
      ≤ Δ ^ 2 * (1 - ∑ x, q mo x ^ 2) / (2 * (T : ℝ))
        + Δ ^ 2 * (∑ x, |q mo x - u mo x|) ^ 2 := hmoBudget
    _ ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * (T : ℝ))
        + Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2 := hchain

/-- **律的二阶质量界**：非负归一律满足 `∑ q x² ≤ 1`（单点质量
`q x ≤ ∑ q = 1` ⟹ `q x² ≤ q x` 求和）。变化 shots 定理中
`1 − ∑ q²` 的非负性来源。 -/
theorem law_sum_sq_le_one (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x = 1) : ∑ x, q x ^ 2 ≤ 1 := by
  have hqx : ∀ x : Fin M, q x ≤ 1 := by
    intro x
    refine (Finset.single_le_sum (fun x _ => hq x)
      (Finset.mem_univ x)).trans ?_
    rw [hsum]
  calc ∑ x, q x ^ 2 ≤ ∑ x, q x :=
      Finset.sum_le_sum (fun x _ => by
        have h1 : 0 ≤ q x := hq x
        have h2 : q x ≤ 1 := hqx x
        have h3 : q x * (1 - q x) ≥ 0 := mul_nonneg h1 (by linarith)
        nlinarith [h3])
    _ = 1 := hsum

/-- **变化 shots 的噪声预算单调性（私有推导）**：参与集中
（`Σ q²` 非降，与 1E 预算单调同向）× 分配放大（shots 非降）⟹
噪声预算非增——两个非负因子的反向变化经交叉相乘组合。 -/
private theorem varying_noise_mono {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (A : ℕ → ℝ) (hA : ∀ k, A k ≤ A (k + 1)) (hAnn : ∀ k, 0 ≤ 1 - A k)
    (t : ℕ → ℝ) (htpos : ∀ k, 0 < t k) (htmono : ∀ k, t k ≤ t (k + 1)) :
    ∀ k, Δ ^ 2 * (1 - A (k + 1)) / (2 * t (k + 1))
      ≤ Δ ^ 2 * (1 - A k) / (2 * t k) := by
  intro k
  have hX0 : 1 - A (k + 1) ≤ 1 - A k := by linarith [hA k]
  have hX : Δ ^ 2 * (1 - A (k + 1)) ≤ Δ ^ 2 * (1 - A k) :=
    mul_le_mul_of_nonneg_left hX0 (pow_nonneg hΔ0 2)
  have hinv1 : (1 : ℝ) / (2 * t (k + 1)) ≤ 1 / (2 * t k) :=
    (one_div_le_one_div (by linarith [htpos (k + 1)])
      (by linarith [htpos k])).mpr (by linarith [htmono k])
  have hinv : (2 * t (k + 1))⁻¹ ≤ (2 * t k)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact hinv1
  have hnn1 : (0 : ℝ) ≤ Δ ^ 2 * (1 - A (k + 1)) :=
    mul_nonneg (pow_nonneg hΔ0 2) (hAnn (k + 1))
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul hinv hX hnn1 (inv_nonneg.mpr (by linarith [htpos k]))

/-- **方向 1 · 定理 1E′（变化 shots 的读出甜点）**：每深度 shots 数由
非降正分配 `Tn` 给出（物理模型 `T(m)=T_tot·m/R` 的抽象化；线性实例
的深度 0 零 shots 需移位索引或另设下界，见研究稿）。噪声预算的单调性
由两个物理因子**推导**（参与集中 `Σq²` 非降 × 分配 shots 非降，
`varying_noise_mono`），不再整块假设；分离侧与两端交叉沿用 1E 体裁。
预算按各深度自身的 `Tn k` 参数化；结论中的实现误差取自部署深度 mo
的记录空间（长度 `Tn mo`）。 -/
theorem readout_sweet_spot_varying
    (q u w : ℕ → Fin M → ℝ) (Tn : ℕ → ℕ)
    (hq : ∀ m x, 0 ≤ q m x) (hqsum : ∀ m, ∑ x, q m x = 1)
    (hu : ∀ m x, 0 ≤ u m x) (husum : ∀ m, ∑ x, u m x = 1)
    {Δ : ℝ} (hΔ : ∀ m r s, |w m r - w m s| ≤ Δ)
    [NeZero M] {n : ℕ}
    (hTpos : ∀ k, 0 < Tn k) (hTmono : ∀ k, Tn k ≤ Tn (k + 1))
    (hqmono : ∀ k, ∑ x, q k x ^ 2 ≤ ∑ x, q (k + 1) x ^ 2)
    (hdil : ∀ k, (∑ x, |q k x - u k x|) ^ 2
      ≤ (∑ x, |q (k + 1) x - u (k + 1) x|) ^ 2)
    (h0 : Δ ^ 2 * (∑ x, |q 0 x - u 0 x|) ^ 2
      ≤ Δ ^ 2 * (1 - ∑ x, q 0 x ^ 2) / (2 * ((Tn 0 : ℕ) : ℝ)))
    (hn : Δ ^ 2 * (1 - ∑ x, q n x ^ 2) / (2 * ((Tn n : ℕ) : ℝ))
      ≤ Δ ^ 2 * (∑ x, |q n x - u n x|) ^ 2) :
    ∃ mc mo : ℕ, mc ≤ n ∧ mo ≤ n
      ∧ (∀ k ≤ n, expLaw (T := Tn mo) (q mo)
          (fun f : Fin (Tn mo) → Fin M =>
            ((∑ t, w mo (f t)) / ((Tn mo : ℕ) : ℝ)
              - ∑ x, u mo x * w mo x) ^ 2)
        ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * ((Tn k : ℕ) : ℝ))
          + Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2) := by
  classical
  have hΔ0 : (0 : ℝ) ≤ Δ :=
    le_trans (abs_nonneg (w 0 0 - w 0 0)) (hΔ 0 0 0)
  -- 参与因子的非负补（1 − Σq² ≥ 0）
  have hAnn : ∀ k : ℕ, 0 ≤ 1 - ∑ x, q k x ^ 2 := by
    intro k
    have hle := law_sum_sq_le_one (q k) (hq k) (hqsum k)
    linarith
  -- 噪声预算单调（由两个物理因子推导）
  have hnoise : ∀ k : ℕ, Δ ^ 2 * (1 - ∑ x, q (k + 1) x ^ 2)
      / (2 * ((Tn (k + 1) : ℕ) : ℝ))
    ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * ((Tn k : ℕ) : ℝ)) :=
    varying_noise_mono hΔ0 (fun k => ∑ x, q k x ^ 2) hqmono hAnn
      (fun k => ((Tn k : ℕ) : ℝ))
      (fun k => Nat.cast_pos.mpr (hTpos k))
      (fun k => Nat.cast_le.mpr (hTmono k))
  -- 分离预算单调
  have hdil' : ∀ k : ℕ, Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2
      ≤ Δ ^ 2 * (∑ x, |q (k + 1) x - u (k + 1) x|) ^ 2 :=
    fun k => mul_le_mul_of_nonneg_left (hdil k) (by positivity)
  -- 每深度预算（readout_error_budget 在各深度自身的 Tn k 上）
  have hbudget : ∀ k ≤ n, expLaw (T := Tn k) (q k)
      (fun f : Fin (Tn k) → Fin M =>
        ((∑ t, w k (f t)) / ((Tn k : ℕ) : ℝ) - ∑ x, u k x * w k x) ^ 2)
      ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * ((Tn k : ℕ) : ℝ))
        + Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2 := by
    intro k _
    haveI : NeZero (Tn k) := ⟨(hTpos k).ne'⟩
    exact readout_error_budget (T := Tn k) (M := M) (q k) (hq k) (hqsum k)
      (w k) Δ (hΔ k) (u k) (hu k) (husum k)
  -- 甜点存在性
  obtain ⟨mc, mo, hmcn, hmon, _, _, hmin, _, _⟩ := exists_sweet_spot
    (fun k => Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * ((Tn k : ℕ) : ℝ)))
    (fun k => Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2)
    hnoise hdil' h0 hn
  refine ⟨mc, mo, hmcn, hmon, ?_⟩
  intro k hk
  have hmoBudget := hbudget mo hmon
  have hchain := hmin k hk
  calc expLaw (T := Tn mo) (q mo) (fun f : Fin (Tn mo) → Fin M =>
        ((∑ t, w mo (f t)) / ((Tn mo : ℕ) : ℝ)
          - ∑ x, u mo x * w mo x) ^ 2)
      ≤ Δ ^ 2 * (1 - ∑ x, q mo x ^ 2) / (2 * ((Tn mo : ℕ) : ℝ))
        + Δ ^ 2 * (∑ x, |q mo x - u mo x|) ^ 2 := hmoBudget
    _ ≤ Δ ^ 2 * (1 - ∑ x, q k x ^ 2) / (2 * ((Tn k : ℕ) : ℝ))
        + Δ ^ 2 * (∑ x, |q k x - u k x|) ^ 2 := hchain

end Tradeoff

section Compression

/-! 接口审计（研究稿 J 节）：读出压缩。

任意显式律 μ 的码本统计内容可由至多 `d + 1` 个原子的显式律 ν 精确复现
（Carathéodory）。研究稿 Lemma `lem:compress`（C1）：
sup-统计轴上源的全部任务内容压缩为 `∑ μ x • w x ∈ (Fin d → ℝ)`。 -/

variable {d : ℕ}

/-- **读出压缩引理（C1）**：对非负归一律 μ 与任意码本 `w : Fin M → (Fin d → ℝ)`，
存在非负归一律 ν，支撑含于某个基数 ≤ `d + 1` 的有限集，且期望读出整体相等：
`∑ ν x • w x = ∑ μ x • w x`。 -/
theorem exists_readout_compression (μ : Fin M → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) (w : Fin M → Fin d → ℝ) :
    ∃ (ν : Fin M → ℝ) (s : Finset (Fin M)),
      (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧ s.card ≤ d + 1 ∧
      (∀ x, ν x ≠ 0 → x ∈ s) ∧
      ∑ x, ν x • w x = ∑ x, μ x • w x := by
  classical
  -- 读出向量在码本行象集的凸包内
  have hmem : (∑ x, μ x • w x) ∈ convexHull ℝ (Set.range w) := by
    have hcm : (Finset.univ : Finset (Fin M)).centerMass μ w = ∑ x, μ x • w x := by
      simp only [Finset.centerMass]
      rw [hsum, inv_one, one_smul]
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun x _ => hμ x)
      (by rw [hsum]; norm_num) (fun x _ => Set.mem_range_self x)
  -- Carathéodory：小支撑正权重组合
  obtain ⟨ι, hft, z, ρ, hzr, haff, hpos, hsumρ, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  -- 基数 ≤ d + 1
  have hcard : Fintype.card ι ≤ d + 1 := by
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z))
        ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at h2
    omega
  -- z 的取值都在码本行中
  have hzmem : ∀ i : ι, ∃ x : Fin M, w x = z i := fun i => hzr ⟨i, rfl⟩
  choose r hr using hzmem
  -- 内层求和：推前权重的边际
  have inner : ∀ i : ι, ∑ x : Fin M, (if r i = x then ρ i else 0) = ρ i := by
    intro i
    rw [Finset.sum_eq_single (r i) (fun b _ hb => if_neg (Ne.symm hb))
      (by simp)]
    simp
  refine ⟨fun x => ∑ i, if r i = x then ρ i else 0, Finset.image r Finset.univ,
    fun x => Finset.sum_nonneg fun i _ => by
      by_cases h : r i = x <;> simp [h, (hpos i).le], ?_, ?_, ?_, ?_⟩
  · calc ∑ x : Fin M, ∑ i : ι, (if r i = x then ρ i else 0)
        = ∑ i : ι, ∑ x : Fin M, (if r i = x then ρ i else 0) := Finset.sum_comm
      _ = ∑ i : ι, ρ i := Finset.sum_congr rfl (fun i _ => inner i)
      _ = 1 := hsumρ
  · calc (Finset.image r Finset.univ).card ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ
      _ ≤ d + 1 := hcard
  · intro x hx
    by_contra hxs
    have hno : ∀ i : ι, r i ≠ x := fun i hi =>
      hxs (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    exact hx (Finset.sum_eq_zero fun i _ => if_neg (hno i))
  · funext j
    have happly : ∀ F : Fin M → (Fin d → ℝ), (∑ x, F x) j = ∑ x, F x j :=
      fun F => Finset.sum_apply _ _ _
    rw [happly, happly]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsplit : ∀ x : Fin M,
        (∑ i : ι, if r i = x then ρ i else 0) * w x j
          = ∑ i : ι, if r i = x then ρ i * w x j else 0 := by
      intro x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : r i = x <;> simp [h]
    have inner_mul : ∀ i : ι, ∑ x : Fin M, (if r i = x then ρ i * w x j else 0)
        = ρ i * w (r i) j := by
      intro i
      rw [Finset.sum_eq_single (r i) (fun b _ hb => if_neg (Ne.symm hb))
        (by simp)]
      simp
    have hzj : (∑ i : ι, ρ i • z i) j = ∑ i : ι, ρ i * z i j := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hμj : (∑ x : Fin M, μ x • w x) j = ∑ x : Fin M, μ x * w x j := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc (∑ x : Fin M, (∑ i : ι, if r i = x then ρ i else 0) * w x j)
        = ∑ x : Fin M, ∑ i : ι, (if r i = x then ρ i * w x j else 0) :=
          Finset.sum_congr rfl (fun x _ => hsplit x)
      _ = ∑ i : ι, ∑ x : Fin M, (if r i = x then ρ i * w x j else 0) := Finset.sum_comm
      _ = ∑ i : ι, ρ i * w (r i) j := Finset.sum_congr rfl (fun i _ => inner_mul i)
      _ = ∑ i : ι, ρ i * z i j := Finset.sum_congr rfl (fun i _ => by rw [hr i])
      _ = (∑ x : Fin M, μ x * w x j) := by
          rw [← hzj, ← hμj, congrFun heq j]

/-- **压缩口径边界：读出压缩不是源律压缩**。均匀律的任意 W-统计都
可由 ≤ d+1 原子律精确复现（`exists_readout_compression`），但均匀律
与任何缺失一个原子的律的 L1 距离 ≥ 2/M（d+1 ≤ M−1 的小支撑律必缺
原子）——统计层面的压缩与源律层面的不可压缩并存：「不能把量子名词
当压缩收益」的定量形式（研究稿 K 节口径）。 -/
theorem uniform_no_small_support_compression [NeZero M]
    (ν : Fin M → ℝ) (_hν : ∀ x, 0 ≤ ν x) (hsumν : ∑ x, ν x = 1)
    (hmiss : ∃ i : Fin M, ν i = 0) :
    (2 / (M : ℝ)) ≤ ∑ x, |(M : ℝ)⁻¹ - ν x| := by
  classical
  obtain ⟨i, hi⟩ := hmiss
  have hM0 : ((M : ℝ)) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  -- 均匀律全和 = 1
  have hu : ∑ x : Fin M, (M : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hM0]
  -- 拆掉缺失原子
  have hsplit : ∑ x : Fin M, |(M : ℝ)⁻¹ - ν x|
      = |(M : ℝ)⁻¹ - ν i| + ∑ x ∈ Finset.univ.erase i, |(M : ℝ)⁻¹ - ν x| :=
    (Finset.add_sum_erase Finset.univ (fun x => |(M : ℝ)⁻¹ - ν x|)
      (Finset.mem_univ i)).symm
  -- 缺失原子项 = 1/M
  have hatom : |(M : ℝ)⁻¹ - ν i| = (M : ℝ)⁻¹ := by
    rw [hi, sub_zero, abs_of_nonneg (by positivity)]
  -- 两个部分和
  have huE : ∑ x ∈ Finset.univ.erase i, (M : ℝ)⁻¹ = 1 - (M : ℝ)⁻¹ := by
    have h2 := Finset.add_sum_erase Finset.univ (fun _ => (M : ℝ)⁻¹)
      (Finset.mem_univ i)
    rw [hu] at h2
    linarith
  have hvE : ∑ x ∈ Finset.univ.erase i, ν x = 1 - ν i := by
    have h3 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i)
    rw [hsumν] at h3
    linarith
  -- 其余项 ≥ 1/M（部分和的绝对值 ≤ 绝对值之和）
  have hrest : (M : ℝ)⁻¹
      ≤ ∑ x ∈ Finset.univ.erase i, |(M : ℝ)⁻¹ - ν x| := by
    have hsum' : ∑ x ∈ Finset.univ.erase i, ((M : ℝ)⁻¹ - ν x)
        = -(M : ℝ)⁻¹ := by
      rw [Finset.sum_sub_distrib, huE, hvE, hi]
      ring
    calc (M : ℝ)⁻¹ = |(-(M : ℝ)⁻¹ : ℝ)| := by
          rw [abs_neg, abs_of_nonneg (by positivity)]
      _ = |∑ x ∈ Finset.univ.erase i, ((M : ℝ)⁻¹ - ν x)| := by rw [hsum']
      _ ≤ ∑ x ∈ Finset.univ.erase i, |(M : ℝ)⁻¹ - ν x| :=
          Finset.abs_sum_le_sum_abs _ _
  have h2inv : (2 : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ + (M : ℝ)⁻¹ := by
    rw [div_eq_inv_mul, mul_comm, two_mul]
  rw [hsplit, hatom, h2inv]
  linarith

end Compression

section Visibility

/-! 接口审计（研究稿 J 节）：可见性二分 (a) 侧的可形式化半边——替换定理。

若候选替换读出 z 与源律 μ 的期望读出之差被 ε 控制，则任意凸
Lipschitz 任务损失下，z-管道不劣于 μ-管道的期望损失 + λ·ε
（Jensen + Lipschitz 链）。「存在显式律实现该 ε-接近」是复杂度侧
假设，不在本定理范围。研究稿 Theorem thm:visibility (a)。 -/

/-- **替换定理（C2a 可形式化半边，点形式）**：凸 Lipschitz 损失 ℓ 下，
任意与期望读出差 ≤ ε 的点 z 满足 `ℓ z ≤ E_μ[ℓ(ŵ)] + λ·ε`，
其中 ŵ 是 T shots 的样本均值读出。 -/
theorem readout_replaceability {d : ℕ} (μ : Fin M → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) [NeZero T]
    (w : Fin M → Fin d → ℝ)
    (ℓ : (Fin d → ℝ) → ℝ) (hconv : ConvexOn ℝ Set.univ ℓ)
    {lam : NNReal} (hlip : LipschitzWith lam ℓ) {ε : ℝ}
    (z : Fin d → ℝ) (hz : ‖z - ∑ x, μ x • w x‖ ≤ ε) :
    ℓ z ≤ expLaw μ (fun f : Fin T → Fin M =>
        ℓ ((T : ℝ)⁻¹ • ∑ t, w (f t))) + (lam : ℝ) * ε := by
  classical
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne T)
  -- 向量边际化：∑_f lawProd • (∑_t w(f t)) = T • (∑_x μ • w)
  have hvecsum : ∑ f : Fin T → Fin M, lawProd μ f • (∑ t, w (f t))
      = (T : ℝ) • ∑ x, μ x • w x := by
    funext j
    have hexp : expLaw μ (fun f : Fin T → Fin M => ∑ t, w (f t) j)
        = (T : ℝ) * ∑ x, μ x * w x j := exp_sum_g μ (fun x => w x j) hsum
    have h1 : (∑ f : Fin T → Fin M, lawProd μ f • (∑ t, w (f t))) j
        = expLaw μ (fun f : Fin T → Fin M => ∑ t, w (f t) j) := by
      unfold expLaw
      simp [Finset.sum_apply, Pi.smul_apply]
    have h2 : ((T : ℝ) • ∑ x, μ x • w x) j = (T : ℝ) * ∑ x, μ x * w x j := by
      simp [Pi.smul_apply, Finset.sum_apply]
    rw [h1, h2, hexp]
  -- 均值恒等式：∑_f lawProd • ((T⁻¹) • ∑_t w) = ∑_x μ • w
  have hmean : ∑ f : Fin T → Fin M, lawProd μ f • ((T : ℝ)⁻¹ • ∑ t, w (f t))
      = ∑ x, μ x • w x := by
    have hterm : ∀ f : Fin T → Fin M,
        lawProd μ f • ((T : ℝ)⁻¹ • ∑ t, w (f t))
          = (T : ℝ)⁻¹ • (lawProd μ f • ∑ t, w (f t)) := fun f => by
      rw [smul_smul, smul_smul, mul_comm]
    rw [Finset.sum_congr rfl (fun f _ => hterm f), ← Finset.smul_sum, hvecsum,
      smul_smul, inv_mul_cancel₀ hT, one_smul]
  -- Jensen：ℓ(期望读出) ≤ E[ℓ(ŵ)]
  have hjensen : ℓ (∑ f : Fin T → Fin M,
        lawProd μ f • ((T : ℝ)⁻¹ • ∑ t, w (f t)))
      ≤ ∑ f : Fin T → Fin M, lawProd μ f * ℓ ((T : ℝ)⁻¹ • ∑ t, w (f t)) :=
    hconv.map_sum_le (fun f _ => lawProd_nonneg μ hμ f)
      (sum_lawProd_eq_one μ hsum) (fun f _ => Set.mem_univ _)
  -- Lipschitz：ℓ z ≤ ℓ(期望读出) + λ·ε
  have hlipstep : ℓ z ≤ ℓ (∑ x, μ x • w x) + (lam : ℝ) * ε := by
    have hd := hlip.dist_le_mul z (∑ x, μ x • w x)
    simp only [dist_eq_norm] at hd
    have hlam : (0 : ℝ) ≤ (lam : ℝ) := NNReal.coe_nonneg lam
    have h2 : (lam : ℝ) * ‖z - ∑ x, μ x • w x‖ ≤ (lam : ℝ) * ε :=
      mul_le_mul_of_nonneg_left hz hlam
    have h3 : ℓ z - ℓ (∑ x, μ x • w x) ≤ ‖ℓ z - ℓ (∑ x, μ x • w x)‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    linarith
  calc ℓ z ≤ ℓ (∑ x, μ x • w x) + (lam : ℝ) * ε := hlipstep
    _ = ℓ (∑ f : Fin T → Fin M,
          lawProd μ f • ((T : ℝ)⁻¹ • ∑ t, w (f t))) + (lam : ℝ) * ε := by
          rw [hmean]
    _ ≤ ∑ f : Fin T → Fin M, lawProd μ f * ℓ ((T : ℝ)⁻¹ • ∑ t, w (f t))
          + (lam : ℝ) * ε := add_le_add hjensen (le_refl _)
    _ = expLaw μ (fun f : Fin T → Fin M =>
          ℓ ((T : ℝ)⁻¹ • ∑ t, w (f t))) + (lam : ℝ) * ε := rfl

/-- **替换定理（律形式）**：显式律 ν 的读出与 μ-读出差 ≤ ε ⟹
ν-管道损失 ≤ μ-管道期望损失 + λ·ε。 -/
theorem readout_replaceability_law {d : ℕ} (μ ν : Fin M → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) [NeZero T]
    (w : Fin M → Fin d → ℝ)
    (ℓ : (Fin d → ℝ) → ℝ) (hconv : ConvexOn ℝ Set.univ ℓ)
    {lam : NNReal} (hlip : LipschitzWith lam ℓ) {ε : ℝ}
    (hsep : ‖∑ x, (ν x - μ x) • w x‖ ≤ ε) :
    ℓ (∑ x, ν x • w x)
      ≤ expLaw μ (fun f : Fin T → Fin M =>
          ℓ ((T : ℝ)⁻¹ • ∑ t, w (f t))) + (lam : ℝ) * ε := by
  have hz : ‖∑ x, ν x • w x - ∑ x, μ x • w x‖ ≤ ε := by
    have hsub : ∑ x, ν x • w x - ∑ x, μ x • w x
        = ∑ x, (ν x - μ x) • w x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => (sub_smul (ν x) (μ x) (w x)).symm
    rw [hsub]
    exact hsep
  exact readout_replaceability μ hμ hsum w ℓ hconv hlip _ hz

/-- **律-μ Markov 不等式**（记录空间）：非负统计量 X 超过 ε 的概率
（示性期望）≤ E_μ[X]/ε。 -/
theorem markov_law (μ : Fin M → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    {X : (Fin T → Fin M) → ℝ} (hX : ∀ f, 0 ≤ X f) {ε : ℝ} (hε : 0 < ε) :
    expLaw μ (fun f : Fin T → Fin M => if ε < X f then (1 : ℝ) else 0)
      ≤ expLaw μ X / ε := by
  classical
  have hptwise : ∀ f : Fin T → Fin M,
      lawProd μ f * (if ε < X f then (1 : ℝ) else 0)
        ≤ lawProd μ f * X f / ε := by
    intro f
    by_cases hf : ε < X f
    · simp only [if_pos hf, mul_one]
      rw [le_div_iff₀ hε]
      exact mul_le_mul_of_nonneg_left (le_of_lt hf) (lawProd_nonneg μ hμ f)
    · simp only [if_neg hf, mul_zero]
      exact div_nonneg (mul_nonneg (lawProd_nonneg μ hμ f) (hX f)) (le_of_lt hε)
  calc expLaw μ (fun f : Fin T → Fin M => if ε < X f then (1 : ℝ) else 0)
      = ∑ f : Fin T → Fin M, lawProd μ f * (if ε < X f then (1 : ℝ) else 0) :=
          rfl
    _ ≤ ∑ f : Fin T → Fin M, lawProd μ f * X f / ε :=
          Finset.sum_le_sum (fun f _ => hptwise f)
    _ = (∑ f : Fin T → Fin M, lawProd μ f * X f) / ε := by rw [Finset.sum_div]
    _ = expLaw μ X / ε := rfl

/-- **可见性二分 (b) 侧核心：读出 Chebyshev 界**（研究稿
Theorem thm:visibility (b) 的 Chebyshev 半边）：律 μ 下样本均值读出
偏离期望超过 δ 的概率 ≤ Var_μ(w)/(T·δ²)，方差由引理 1A 的
`var_sample_mean` 精确给出。 -/
theorem readout_chebyshev (μ : Fin M → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) [NeZero T] (w : Fin M → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    expLaw μ (fun f : Fin T → Fin M =>
      if δ < |(∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x| then (1 : ℝ) else 0)
      ≤ ((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2) / ((T : ℝ) * δ ^ 2) := by
  classical
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  -- 事件等价：δ < |d| ↔ δ² < d²
  have hiff : ∀ f : Fin T → Fin M,
      (δ < |(∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x|
        ↔ δ ^ 2 < ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2) := by
    intro f
    have h := sq_lt_sq (a := δ)
      (b := (∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x)
    rw [abs_of_pos hδ] at h
    exact h.symm
  -- Markov 用于 X = (偏离)²，ε = δ²
  have hmark := markov_law μ hμ
    (X := fun f : Fin T → Fin M =>
      ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2)
    (fun f => sq_nonneg _) hδ2
  calc expLaw μ (fun f : Fin T → Fin M =>
        if δ < |(∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x| then (1 : ℝ) else 0)
      = expLaw μ (fun f : Fin T → Fin M =>
          if δ ^ 2 < ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2
            then (1 : ℝ) else 0) :=
          expLaw_congr μ (fun f => by
            by_cases hf : δ < |(∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x|
            · have h2 := (hiff f).mp hf
              rw [if_pos hf, if_pos h2]
            · have h2 : ¬(δ ^ 2
                  < ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2) :=
                fun hc => hf ((hiff f).mpr hc)
              rw [if_neg hf, if_neg h2])
    _ ≤ expLaw μ (fun f : Fin T → Fin M =>
          ((∑ t, w (f t)) / (T : ℝ) - ∑ x, μ x * w x) ^ 2) / δ ^ 2 := hmark
    _ = (((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2) / (T : ℝ)) / δ ^ 2 := by
          rw [var_sample_mean μ hsum w]
    _ = ((∑ x, μ x * w x ^ 2) - (∑ x, μ x * w x) ^ 2) / ((T : ℝ) * δ ^ 2) := by
          rw [div_div]

end Visibility

section Bisection

/-! 引理 1B′（二分界）的形式化：H2 审计结论 B 的 Lean 半边。

`sup_{range ≤ Δ} Var_q(w) = Δ² · max_P q(P)(1−q(P))`——读出方差天花板
由二分不平衡（而非平坦度）控制（研究稿 G 节引理 1B′；实验
`experiments/h2_bisection_audit.py`，70 断言全 PASS）。

证明结构：方差是码本的凸函数（极化恒等式 + 方差非负）；箱
[0,1]^M 是二进码本集合的凸包（`convexHull_pi` + `segment_eq_Icc`）；
凸函数在凸包点处的值 ≤ 顶点集 sup'
（`ConvexOn.le_sup_of_mem_convexHull`）；二进码本的方差恰为
q(P)(1−q(P))。一般形式经仿射规范化归约。 -/

/-- 显式律 q 下码本 z 的方差（二阶中心矩形式）。 -/
noncomputable def varLaw (q z : Fin M → ℝ) : ℝ :=
  ∑ x, q x * (z x - ∑ y, q y * z y) ^ 2

/-- 方差的二阶原点矩形式。 -/
theorem varLaw_eq (q : Fin M → ℝ) (hsum : ∑ x, q x = 1) (z : Fin M → ℝ) :
    varLaw q z = ∑ x, q x * z x ^ 2 - (∑ x, q x * z x) ^ 2 := by
  classical
  have hpt : ∀ x : Fin M, q x * (z x - ∑ y, q y * z y) ^ 2
      = q x * z x ^ 2
        - (2 * (∑ y, q y * z y) * (q x * z x) - (∑ y, q y * z y) ^ 2 * q x) :=
    fun x => by ring
  unfold varLaw
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  ring

/-- 方差非负（中心矩形式直接给出）。 -/
theorem varLaw_nonneg (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x) (z : Fin M → ℝ) : 0 ≤ varLaw q z := by
  unfold varLaw
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hq x) (sq_nonneg _)

/-- 方差的仿射变换：`varLaw q (fun i => c + k * u i) = k² * varLaw q u`。 -/
theorem varLaw_affine (q : Fin M → ℝ) (hsum : ∑ x, q x = 1) (c k : ℝ) (u : Fin M → ℝ) :
    varLaw q (fun i => c + k * u i) = k ^ 2 * varLaw q u := by
  classical
  rw [varLaw_eq q hsum, varLaw_eq q hsum]
  have h2 : ∑ x, q x * ((fun i => c + k * u i) x) ^ 2
      = k ^ 2 * (∑ x, q x * u x ^ 2) + 2 * c * k * (∑ x, q x * u x)
        + c ^ 2 * (∑ x, q x) := by
    have hpt : ∀ x : Fin M, q x * ((fun i => c + k * u i) x) ^ 2
        = k ^ 2 * (q x * u x ^ 2) + 2 * c * k * (q x * u x) + c ^ 2 * q x := by
      intro x; beta_reduce; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ x, q x * ((fun i => c + k * u i) x)
      = c * (∑ x, q x) + k * (∑ x, q x * u x) := by
    have hpt : ∀ x : Fin M, q x * ((fun i => c + k * u i) x)
        = c * q x + k * (q x * u x) := by
      intro x; beta_reduce; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h2, h1, hsum]
  ring

/-- 极化恒等式：`varLaw q (t•x + (1−t)•y) + t(1−t)·varLaw q (x−y)
= t·varLaw q x + (1−t)·varLaw q y`（凸性的核心恒等式）。 -/
theorem varLaw_polar (q : Fin M → ℝ) (hsum : ∑ x, q x = 1) (x y : Fin M → ℝ) (t : ℝ) :
    varLaw q (t • x + (1 - t) • y) + t * (1 - t) * varLaw q (x - y)
      = t * varLaw q x + (1 - t) * varLaw q y := by
  classical
  rw [varLaw_eq q hsum, varLaw_eq q hsum, varLaw_eq q hsum, varLaw_eq q hsum]
  have hsmul : ∀ z : Fin M, (t • x + (1 - t) • y) z = t * x z + (1 - t) * y z :=
    fun z => by simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hsub : ∀ z : Fin M, (x - y) z = x z - y z := fun z => by simp [Pi.sub_apply]
  have h2a : ∑ z, q z * ((t • x + (1 - t) • y) z) ^ 2
      = t ^ 2 * (∑ z, q z * x z ^ 2) + (1 - t) ^ 2 * (∑ z, q z * y z ^ 2)
        + 2 * t * (1 - t) * (∑ z, q z * (x z * y z)) := by
    have hpt : ∀ z : Fin M, q z * ((t • x + (1 - t) • y) z) ^ 2
        = t ^ 2 * (q z * x z ^ 2) + (1 - t) ^ 2 * (q z * y z ^ 2)
          + 2 * t * (1 - t) * (q z * (x z * y z)) := by
      intro z; rw [hsmul z]; ring
    rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1a : ∑ z, q z * ((t • x + (1 - t) • y) z)
      = t * (∑ z, q z * x z) + (1 - t) * (∑ z, q z * y z) := by
    have hpt : ∀ z : Fin M, q z * ((t • x + (1 - t) • y) z)
        = t * (q z * x z) + (1 - t) * (q z * y z) := by
      intro z; rw [hsmul z]; ring
    rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have h2b : ∑ z, q z * ((x - y) z) ^ 2
      = (∑ z, q z * x z ^ 2) + (∑ z, q z * y z ^ 2)
        - 2 * (∑ z, q z * (x z * y z)) := by
    have hpt : ∀ z : Fin M, q z * ((x - y) z) ^ 2
        = (q z * x z ^ 2) + (q z * y z ^ 2) - 2 * (q z * (x z * y z)) := by
      intro z; rw [hsub z]; ring
    rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1b : ∑ z, q z * ((x - y) z) = (∑ z, q z * x z) - (∑ z, q z * y z) := by
    have hpt : ∀ z : Fin M, q z * ((x - y) z) = (q z * x z) - (q z * y z) := by
      intro z; rw [hsub z]; ring
    rw [Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_sub_distrib]
  rw [h2a, h1a, h2b, h1b]
  ring

/-- 方差作为码本的函数是凸的（极化 + 方差非负）。 -/
theorem varLaw_convexOn (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x) (hsum : ∑ x, q x = 1) :
    ConvexOn ℝ Set.univ (varLaw q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  rw [hb']
  have hp := varLaw_polar q hsum x y a
  have hsm : a • varLaw q x + (1 - a) • varLaw q y
      = a * varLaw q x + (1 - a) * varLaw q y := by
    rw [smul_eq_mul, smul_eq_mul]
  rw [hsm, ← hp]
  have hnn : 0 ≤ a * (1 - a) * varLaw q (x - y) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (varLaw_nonneg q hq (x - y))
  linarith

/-- 二进码本（子集指示函数）的方差恰为 `q(P)(1−q(P))`。 -/
theorem varLaw_indicator (q : Fin M → ℝ) (_hq : ∀ x, 0 ≤ q x) (hsum : ∑ x, q x = 1)
    (s : Finset (Fin M)) :
    varLaw q (fun i => if i ∈ s then (1 : ℝ) else 0)
      = (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x) := by
  classical
  have hkey : ∑ x : Fin M, (if x ∈ s then q x else 0) = ∑ x ∈ s, q x := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun x _ hxs => by simp [hxs])]
    exact Finset.sum_congr rfl (fun x hx => by simp [hx])
  rw [varLaw_eq q hsum]
  have hsq : ∑ x, q x * ((fun i => if i ∈ s then (1 : ℝ) else 0) x) ^ 2
      = ∑ x ∈ s, q x := by
    have hpt : ∀ x : Fin M, q x * ((fun i => if i ∈ s then (1 : ℝ) else 0) x) ^ 2
        = if x ∈ s then q x else 0 := by
      intro x; by_cases hx : x ∈ s <;> simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), hkey]
  have hsum' : ∑ x, q x * ((fun i => if i ∈ s then (1 : ℝ) else 0) x)
      = ∑ x ∈ s, q x := by
    have hpt : ∀ x : Fin M, q x * ((fun i => if i ∈ s then (1 : ℝ) else 0) x)
        = if x ∈ s then q x else 0 := by
      intro x; by_cases hx : x ∈ s <;> simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), hkey]
  rw [hsq, hsum']
  ring

/-- **引理 1B′（规范化形式）**：箱 [0,1]^M 内的码本满足
`varLaw q u ≤ max_{P ⊆ [M]} q(P)(1−q(P))`（右侧对全部子集取 sup'）。 -/
theorem varLaw_le_bisection_of_mem_box (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x = 1) (u : Fin M → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    varLaw q u ≤ (Finset.univ : Finset (Finset (Fin M))).sup'
      (Finset.univ_nonempty)
      (fun s => (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) := by
  classical
  have hseg : convexHull ℝ ({0, 1} : Set ℝ) = Set.Icc (0 : ℝ) 1 := by
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
  have hpi : u ∈ convexHull ℝ
      (Set.pi Set.univ (fun _ => ({0, 1} : Set ℝ))) :=
    mem_convexHull_pi (fun i _ => by rw [hseg]; exact hu i)
  have hset : (↑(Finset.univ.image
        (fun s : Finset (Fin M) => fun i => if i ∈ s then (1 : ℝ) else 0) :
        Set (Fin M → ℝ)))
      = Set.pi Set.univ (fun _ => ({0, 1} : Set ℝ)) := by
    ext g
    constructor
    · intro hg
      rw [Finset.mem_coe, Finset.mem_image] at hg
      obtain ⟨s, -, rfl⟩ := hg
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    · intro hg
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨Finset.univ.filter (fun i => g i = 1), Finset.mem_univ _, ?_⟩)
      funext i
      by_cases h1 : g i = 1
      · have himem : i ∈ Finset.univ.filter (fun i => g i = 1) := by simp [h1]
        simp [himem, h1]
      · have h0 : g i = 0 := by
          have hmem : g i = 0 ∨ g i = 1 := by simpa using hg i (Set.mem_univ i)
          rcases hmem with h | h
          · exact h
          · exact absurd h h1
        have hino : i ∉ Finset.univ.filter (fun i => g i = 1) := by
          intro hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact h1 hmem
        simp [hino, h0]
  rw [← hset] at hpi
  have hsup := (varLaw_convexOn q hq hsum).le_sup_of_mem_convexHull
    (fun g _ => Set.mem_univ g) hpi
  refine le_trans hsup (Finset.sup'_le _ (varLaw q) ?_)
  intro b hb
  rw [Finset.mem_image] at hb
  obtain ⟨s, -, rfl⟩ := hb
  rw [varLaw_indicator q hq hsum s]
  exact (Finset.le_sup'_iff _).mpr ⟨s, Finset.mem_univ s, le_rfl⟩

/-- **引理 1B′（带范围假设的形式）**：码本 w 被夹在 [A, B] 内时
`varLaw q w ≤ (B−A)² · max_P q(P)(1−q(P))`（仿射规范化到箱内）。 -/
theorem varLaw_le_bisection_of_range (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x = 1) [NeZero M] (w : Fin M → ℝ) (A B : ℝ)
    (hAB : ∀ i, A ≤ w i ∧ w i ≤ B) :
    varLaw q w ≤ (B - A) ^ 2 * (Finset.univ : Finset (Finset (Fin M))).sup'
      (Finset.univ_nonempty)
      (fun s => (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) := by
  classical
  have hδge : 0 ≤ B - A := by
    obtain ⟨h1, h2⟩ := hAB 0
    linarith
  obtain ⟨u, hu, hw⟩ : ∃ u : Fin M → ℝ, (∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
      ∧ w = fun i => A + (B - A) * u i := by
    rcases eq_or_lt_of_le hδge with hδ0 | hδpos
    · refine ⟨fun _ => 0, fun i => by simp, ?_⟩
      funext i
      obtain ⟨h1, h2⟩ := hAB i
      have hBA : B = A := by linarith
      have hwi : w i = A := le_antisymm (h2.trans_eq hBA) h1
      simp [hwi]
    · refine ⟨fun i => (w i - A) / (B - A), ?_, ?_⟩
      · intro i
        obtain ⟨h1, h2⟩ := hAB i
        constructor
        · exact div_nonneg (sub_nonneg.mpr h1) hδge
        · rw [div_le_iff₀ hδpos]
          linarith
      · funext i
        have hne : B - A ≠ 0 := ne_of_gt hδpos
        show w i = A + (B - A) * ((w i - A) / (B - A))
        field_simp
        ring
  rw [hw, varLaw_affine q hsum A (B - A) u]
  exact mul_le_mul_of_nonneg_left (varLaw_le_bisection_of_mem_box q hq hsum u hu)
    (sq_nonneg (B - A))

/-- **引理 1B′（二分界）**：任意码本满足
`varLaw q w ≤ (sup w − inf w)² · max_{P ⊆ [M]} q(P)(1−q(P))`
（range = 顶点 sup' − inf'；研究稿 G 节引理 1B′，H2 审计结论 B）。 -/
theorem varLaw_le_bisection (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x = 1) [NeZero M] (w : Fin M → ℝ) :
    varLaw q w
      ≤ (Finset.univ.sup' (Finset.univ_nonempty) w
          - Finset.univ.inf' (Finset.univ_nonempty) w) ^ 2
        * (Finset.univ : Finset (Finset (Fin M))).sup'
            (Finset.univ_nonempty)
            (fun s => (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) := by
  classical
  have hAB : ∀ i : Fin M,
      (Finset.univ.inf' (Finset.univ_nonempty) w) ≤ w i
        ∧ w i ≤ (Finset.univ.sup' (Finset.univ_nonempty) w) := by
    intro i
    constructor
    · exact (Finset.inf'_le_iff _).mpr ⟨i, Finset.mem_univ i, le_rfl⟩
    · exact (Finset.le_sup'_iff _).mpr ⟨i, Finset.mem_univ i, le_rfl⟩
  exact varLaw_le_bisection_of_range q hq hsum w _ _ hAB

/-- **引理 1B′ 的取等侧**：二分码本 `m + Δ·1_P` 的方差恰为
`Δ²·q(P)(1−q(P))`（顶点取值；与 `varLaw_le_bisection` 合并即
sup_{range ≤ Δ} Var = Δ²·max_P q(P)(1−q(P))）。 -/
theorem varLaw_bisection_attained (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x = 1) (s : Finset (Fin M)) (m Δ : ℝ) :
    varLaw q (fun i => m + Δ * (if i ∈ s then (1 : ℝ) else 0))
      = Δ ^ 2 * ((∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) := by
  rw [varLaw_affine q hsum m Δ (fun i => if i ∈ s then (1 : ℝ) else 0),
    varLaw_indicator q hq hsum s]

end Bisection

section TrainedMapper

/-! 可训练 mapper 的匹配比较（round 6，研究稿 K 节）。

assess 2026-10-24 指定的下一项检验：带可训练 mapper、误差与同信息
经典资源的匹配结论。本节的形式化半边：

- `trained_mixture_dominance`（T2）：任意训练规则诱导的 θ-分布
  （建模为非负权重 τ）下，「训练后烘焙」（确定性均值读出）的
  加权损失 ≤ 「训练后仍 shot 评估」的加权损失——逐 θ 是替换定理
  的 ε=0 点形式（纯 Jensen，Lipschitz 假设仅为沿用 A3 而带入），
  加权求和即得。结论与训练规则无关：训练不改变接口统计下限。
- `trained_family_var_ceiling`（T3）：码本族一致直径 ≤ R 时，
  每个成员的方差 ≤ R²·max_P q(P)(1−q(P))——1B′ 的族一致形式，
  右端与 θ 无关，天花板对整个 mapper 族统一。

同信息二分（T1/T4）在研究稿以定义与既有定理引用陈述：
同记录消费 ⟹ 管道逐点相同（函数外延性层面）；经典侧自生成记录
⟹ 显式替换差 ≤ λ·读出均值位移（`readout_replaceability_law`），
分离侧归描述基数下界（`configs_lower_of_success_law`，非采样
时间下界）。量子内容仅存活于「谁能生成记录」。 -/

/-- **T2 训练混合 Jensen 支配**：对任意非负权重 τ（训练规则诱导的
θ-分布是其和为 1 的特例），烘焙管道的加权损失 ≤ shot 管道的加权
损失。逐 θ 用 `readout_replaceability` 的 ε=0 点形式（只用凸性）。 -/
theorem trained_mixture_dominance {d : ℕ} (μ : Fin M → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) [NeZero T]
    {Θ : Type*} [Fintype Θ] (w : Θ → Fin M → Fin d → ℝ)
    (ℓ : (Fin d → ℝ) → ℝ) (hconv : ConvexOn ℝ Set.univ ℓ)
    {lam : NNReal} (hlip : LipschitzWith lam ℓ)
    (τ : Θ → ℝ) (hτ : ∀ θ, 0 ≤ τ θ) :
    (∑ θ, τ θ * ℓ (∑ x, μ x • w θ x))
      ≤ ∑ θ, τ θ * expLaw μ (fun f : Fin T → Fin M =>
          ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))) := by
  have hper : ∀ θ : Θ, ℓ (∑ x, μ x • w θ x)
      ≤ expLaw μ (fun f : Fin T → Fin M =>
          ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))) := by
    intro θ
    have hz : ‖(∑ x, μ x • w θ x) - (∑ x, μ x • w θ x)‖ ≤ 0 := by
      rw [sub_self, norm_zero]
    have h := readout_replaceability (T := T) μ hμ hsum (w θ) ℓ hconv hlip
      (∑ x, μ x • w θ x) hz
    rw [mul_zero, add_zero] at h
    exact h
  exact Finset.sum_le_sum (fun θ _ => mul_le_mul_of_nonneg_left (hper θ) (hτ θ))

/-- **T3 族一致读出方差天花板**：码本族一致两两直径 ≤ R 时，每个
成员的方差 ≤ R²·max_P q(P)(1−q(P))——右端与 θ 无关，天花板对整个
mapper 族统一（1B′ 的族一致包装）。 -/
theorem trained_family_var_ceiling (q : Fin M → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hsum : ∑ x, q x = 1) [NeZero M] {Θ : Type*} [_fintypeΘ : Fintype Θ]
    (w : Θ → Fin M → ℝ) (R : ℝ)
    (hR : ∀ θ : Θ, ∀ i j : Fin M, |w θ i - w θ j| ≤ R) (θ : Θ) :
    varLaw q (w θ) ≤ R ^ 2 * (Finset.univ : Finset (Finset (Fin M))).sup'
      Finset.univ_nonempty
      (fun s => (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) := by
  classical
  have hR0 : 0 ≤ R := by
    have h0 := hR θ 0 0
    simp at h0
    exact h0
  -- 两两直径 ⟹ sup' ≤ inf' + R
  have hsuple : Finset.univ.sup' Finset.univ_nonempty (w θ)
      ≤ Finset.univ.inf' Finset.univ_nonempty (w θ) + R := by
    refine Finset.sup'_le Finset.univ_nonempty (w θ) (fun i _ => ?_)
    have hile : w θ i - R ≤ Finset.univ.inf' Finset.univ_nonempty (w θ) :=
      (Finset.le_inf'_iff Finset.univ_nonempty (w θ)).mpr (fun j _ => by
        obtain ⟨h1, h2⟩ := abs_le.mp (hR θ i j)
        linarith)
    linarith
  -- (sup' − inf')² ≤ R²
  have hsq : (Finset.univ.sup' Finset.univ_nonempty (w θ)
      - Finset.univ.inf' Finset.univ_nonempty (w θ)) ^ 2 ≤ R ^ 2 := by
    have hge : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (w θ)
        - Finset.univ.inf' Finset.univ_nonempty (w θ) :=
      sub_nonneg.mpr ((Finset.inf'_le_iff _).mpr ⟨0, Finset.mem_univ 0,
        (Finset.le_sup'_iff _).mpr ⟨0, Finset.mem_univ 0, le_rfl⟩⟩)
    have hd : Finset.univ.sup' Finset.univ_nonempty (w θ)
        - Finset.univ.inf' Finset.univ_nonempty (w θ) ≤ R := by linarith
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self hge hd
  -- 二分项 ≥ 0（取 P = ∅）
  have hmax0 : (0 : ℝ) ≤ (Finset.univ : Finset (Finset (Fin M))).sup'
      Finset.univ_nonempty
      (fun s => (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) :=
    (Finset.le_sup'_iff _).mpr ⟨∅, Finset.mem_univ ∅, by
      simp [Finset.sum_empty]⟩
  calc varLaw q (w θ)
      ≤ (Finset.univ.sup' Finset.univ_nonempty (w θ)
          - Finset.univ.inf' Finset.univ_nonempty (w θ)) ^ 2
        * (Finset.univ : Finset (Finset (Fin M))).sup'
            Finset.univ_nonempty
            (fun s => (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) :=
        varLaw_le_bisection q hq hsum (w θ)
    _ ≤ R ^ 2 * (Finset.univ : Finset (Finset (Fin M))).sup'
            Finset.univ_nonempty
            (fun s => (∑ x ∈ s, q x) * (1 - ∑ x ∈ s, q x)) :=
        mul_le_mul_of_nonneg_right hsq hmax0

/-- **T2′ 训练混合支配，积分形式（连续 Θ）**：把有限混合推广到任意
参数概率测度（训练规则诱导的连续分布）。可测码本族 + 一致有界下，
烘焙管道的积分损失 ≤ shot 管道的积分损失——连续 mapper 族上训练
同样不移动接口统计下限（有限版本 `trained_mixture_dominance` 的
测度论升级）。 -/
theorem trained_mixture_dominance_integral {d : ℕ} (μ : Fin M → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) [NeZero T]
    {Θ : Type*} [MeasurableSpace Θ] (τ : MeasureTheory.Measure Θ)
    [MeasureTheory.IsProbabilityMeasure τ]
    (w : Θ → Fin M → Fin d → ℝ)
    (hw : ∀ (x : Fin M) (j : Fin d), Measurable fun θ => w θ x j)
    (ℓ : (Fin d → ℝ) → ℝ) (hconv : ConvexOn ℝ Set.univ ℓ)
    {lam : NNReal} (hlip : LipschitzWith lam ℓ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ θ (x : Fin M) (j : Fin d), |w θ x j| ≤ B) :
    MeasureTheory.integral τ (fun θ : Θ => ℓ (∑ x, μ x • w θ x))
      ≤ MeasureTheory.integral τ (fun θ : Θ =>
          expLaw μ (fun f : Fin T → Fin M =>
            ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)))) := by
  classical
  -- 逐 θ 点态支配（ε=0 替换定理）
  have hper : ∀ θ : Θ, ℓ (∑ x, μ x • w θ x)
      ≤ expLaw μ (fun f : Fin T → Fin M =>
          ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))) := by
    intro θ
    have hz : ‖(∑ x, μ x • w θ x) - (∑ x, μ x • w θ x)‖ ≤ 0 := by
      rw [sub_self, norm_zero]
    have h := readout_replaceability (T := T) μ hμ hsum (w θ) ℓ hconv hlip
      (∑ x, μ x • w θ x) hz
    rw [mul_zero, add_zero] at h
    exact h
  -- 均值读出逐坐标一致有界
  have hEcoord : ∀ θ : Θ, ∀ j : Fin d, |(∑ x, μ x • w θ x) j| ≤ B := by
    intro θ j
    have happly : (∑ x, μ x • w θ x) j = ∑ x, μ x * w θ x j := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun x _ => rfl
    calc |(∑ x, μ x • w θ x) j|
        = |∑ x, μ x * w θ x j| := by rw [happly]
      _ ≤ ∑ x, |μ x * w θ x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, μ x * |w θ x j| := Finset.sum_congr rfl
          (fun x _ => by rw [abs_mul, abs_of_nonneg (hμ x)])
      _ ≤ ∑ x, μ x * B := Finset.sum_le_sum
          (fun x _ => mul_le_mul_of_nonneg_left (hB θ x j) (hμ x))
      _ = B := by rw [← Finset.sum_mul, hsum, one_mul]
  -- shot 读出逐坐标一致有界
  have hScoord : ∀ θ : Θ, ∀ f : Fin T → Fin M, ∀ j : Fin d,
      |((T : ℝ)⁻¹ • ∑ t, w θ (f t)) j| ≤ B := by
    intro θ f j
    have hpos : (0 : ℝ) < (T : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
    have happly : ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) j
        = (T : ℝ)⁻¹ * ∑ t, w θ (f t) j := by
      rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hinv0 : (0 : ℝ) ≤ (T : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hpos)
    calc |((T : ℝ)⁻¹ • ∑ t, w θ (f t)) j|
        = (T : ℝ)⁻¹ * |∑ t, w θ (f t) j| := by
          rw [happly, abs_mul, abs_of_nonneg hinv0]
      _ ≤ (T : ℝ)⁻¹ * ∑ t, |w θ (f t) j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv0
      _ ≤ (T : ℝ)⁻¹ * ((T : ℝ) * B) := by
          apply mul_le_mul_of_nonneg_left _ hinv0
          calc ∑ t, |w θ (f t) j| ≤ ∑ t, B := Finset.sum_le_sum
                (fun t _ => hB θ (f t) j)
            _ = (T : ℝ) * B := by simp
      _ = B := by
          have hTne : ((T : ℝ)) ≠ 0 := by exact_mod_cast (NeZero.ne T)
          rw [← mul_assoc, inv_mul_cancel₀ hTne, one_mul]
  -- Lipschitz ⟹ 两个被积函数一致有界
  have hEabs : ∀ θ : Θ, |ℓ (∑ x, μ x • w θ x)| ≤ (lam : ℝ) * B + |ℓ 0| := by
    intro θ
    have hnorm : ‖∑ x, μ x • w θ x‖ ≤ B := by
      rw [← dist_zero_right]
      exact (dist_pi_le_iff hB0).2 (fun j => by
        rw [Real.dist_eq, Pi.zero_apply, sub_zero]
        exact hEcoord θ j)
    have hd := hlip.dist_le_mul (∑ x, μ x • w θ x) 0
    rw [Real.dist_eq, dist_zero_right] at hd
    have h5 : |ℓ (∑ x, μ x • w θ x) - ℓ 0| ≤ (lam : ℝ) * B := by
      calc |ℓ (∑ x, μ x • w θ x) - ℓ 0| ≤ (lam : ℝ) * ‖∑ x, μ x • w θ x‖ := hd
        _ ≤ (lam : ℝ) * B := mul_le_mul_of_nonneg_left hnorm (NNReal.coe_nonneg lam)
    have hA : |ℓ (∑ x, μ x • w θ x)| - |ℓ 0|
        ≤ |ℓ (∑ x, μ x • w θ x) - ℓ 0| :=
      abs_sub_abs_le_abs_sub _ _
    linarith
  have hSabs : ∀ θ : Θ, ∀ f : Fin T → Fin M,
      |ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))| ≤ (lam : ℝ) * B + |ℓ 0| := by
    intro θ f
    have hnorm : ‖(T : ℝ)⁻¹ • ∑ t, w θ (f t)‖ ≤ B := by
      rw [← dist_zero_right]
      exact (dist_pi_le_iff hB0).2 (fun j => by
        rw [Real.dist_eq, Pi.zero_apply, sub_zero]
        exact hScoord θ f j)
    have hd := hlip.dist_le_mul ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) 0
    rw [Real.dist_eq, dist_zero_right] at hd
    have h5 : |ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) - ℓ 0|
        ≤ (lam : ℝ) * B := by
      calc |ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) - ℓ 0|
          ≤ (lam : ℝ) * ‖(T : ℝ)⁻¹ • ∑ t, w θ (f t)‖ := hd
        _ ≤ (lam : ℝ) * B := mul_le_mul_of_nonneg_left hnorm (NNReal.coe_nonneg lam)
    have hA : |ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))| - |ℓ 0|
        ≤ |ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) - ℓ 0| :=
      abs_sub_abs_le_abs_sub _ _
    linarith
  -- 左右被积函数的可测性
  have hEmeas : Measurable (fun θ : Θ => ∑ x, μ x • w θ x) := by
    rw [measurable_pi_iff]
    intro j
    have hfun : (fun θ : Θ => (∑ x, μ x • w θ x) j)
        = fun θ => ∑ x, μ x * w θ x j := by
      funext θ
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun x _ => rfl
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun x _ => measurable_const.mul (hw x j)
  have hLmeas : Measurable (fun θ : Θ => ℓ (∑ x, μ x • w θ x)) :=
    hlip.continuous.measurable.comp hEmeas
  have hSmeas : ∀ f : Fin T → Fin M,
      Measurable (fun θ : Θ => (T : ℝ)⁻¹ • ∑ t, w θ (f t)) := by
    intro f
    rw [measurable_pi_iff]
    intro j
    have hfun : (fun θ : Θ => ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) j)
        = fun θ => (T : ℝ)⁻¹ * ∑ t, w θ (f t) j := by
      funext θ
      rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [hfun]
    exact measurable_const.mul
      (Finset.measurable_sum Finset.univ fun t _ => hw (f t) j)
  have hRmeas : Measurable (fun θ : Θ =>
      expLaw μ (fun f : Fin T → Fin M =>
        ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)))) := by
    have hunf : (fun θ : Θ => expLaw μ (fun f : Fin T → Fin M =>
          ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)))
        ) = fun θ : Θ => ∑ f : Fin T → Fin M,
          lawProd μ f * ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) := rfl
    rw [hunf]
    exact Finset.measurable_sum Finset.univ fun f _ =>
      measurable_const.mul (hlip.continuous.measurable.comp (hSmeas f))
  -- 右侧被积函数的逐点绝对值界（lawProd 非负且和为 1）
  have hRabs : ∀ θ : Θ, |expLaw μ (fun f : Fin T → Fin M =>
      ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) )|
      ≤ (lam : ℝ) * B + |ℓ 0| := by
    intro θ
    have hunf : expLaw μ (fun f : Fin T → Fin M =>
        ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)))
        = ∑ f : Fin T → Fin M,
          lawProd μ f * ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)) := rfl
    rw [hunf]
    calc |∑ f : Fin T → Fin M, lawProd μ f * ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))|
        ≤ ∑ f : Fin T → Fin M, |lawProd μ f * ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : Fin T → Fin M, lawProd μ f * ((lam : ℝ) * B + |ℓ 0|) := by
          refine Finset.sum_le_sum fun f _ => ?_
          calc |lawProd μ f * ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))|
              = lawProd μ f * |ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t))| := by
                rw [abs_mul, abs_of_nonneg (lawProd_nonneg μ hμ f)]
            _ ≤ lawProd μ f * ((lam : ℝ) * B + |ℓ 0|) :=
                mul_le_mul_of_nonneg_left (hSabs θ f) (lawProd_nonneg μ hμ f)
      _ = (lam : ℝ) * B + |ℓ 0| := by
          rw [← Finset.sum_mul, sum_lawProd_eq_one μ hsum, one_mul]
  -- 可积性（概率测度有限 + 一致有界）
  have hLint : MeasureTheory.Integrable
      (fun θ : Θ => ℓ (∑ x, μ x • w θ x)) τ :=
    MeasureTheory.Integrable.of_bound hLmeas.aestronglyMeasurable _
      (Filter.Eventually.of_forall (fun θ => by
        rw [Real.norm_eq_abs]; exact hEabs θ))
  have hRint : MeasureTheory.Integrable
      (fun θ : Θ => expLaw μ (fun f : Fin T → Fin M =>
        ℓ ((T : ℝ)⁻¹ • ∑ t, w θ (f t)))) τ :=
    MeasureTheory.Integrable.of_bound hRmeas.aestronglyMeasurable _
      (Filter.Eventually.of_forall (fun θ => by
        rw [Real.norm_eq_abs]; exact hRabs θ))
  exact MeasureTheory.integral_mono hLint hRint (fun θ => hper θ)

end TrainedMapper

end Qatlib.QuantumParameterGeneration.ExplicitLaw
