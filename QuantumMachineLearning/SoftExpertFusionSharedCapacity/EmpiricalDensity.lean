module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.DensityBound
import Mathlib.Data.Fintype.Lattice
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical complexity of the actual bounded-order fused score class

One shared sign table indexes all input predictions in each fitted score.
After signing the training examples, summation commutes with the Walsh
expansion. The positive and negative sample sign words yield the half-range
in the deterministic density estimate.

-/

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- A real weighted Rademacher sum pays a Euclidean norm, uniformly over weight vectors. -/
public theorem weighted_sign_norm {n : ℕ} (w : Fin n → ℝ) :
    Real.sqrt (∑ i, (w i)^2) / 3 ≤ (𝔼 σ : Word n, |∑ i, fairSign (σ i) * w i|) ∧
    (𝔼 σ : Word n, |∑ i, fairSign (σ i) * w i|) ≤ Real.sqrt (∑ i, (w i)^2) := by
  classical
  let one : Fin n → Finset (Fin n) := fun i => {i}
  let edges := Finset.univ.image one
  let z := fun e : Finset (Fin n) => ∑ i ∈ e, w i
  have inj : Function.Injective one := fun i j h => Finset.singleton_inj.mp h
  have he (e : Finset (Fin n)) (h : e ∈ edges) : e.card ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    simp [one]
  have h := sparse_absolute_lower n 1 edges z he
  constructor
  · simpa [edges, Finset.sum_image inj.injOn, one, z, mul_comm] using h
  · have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
        (fun σ : Word n => |∑ i, fairSign (σ i) * w i|) (fun _ => (1:ℝ))
    have hsq := signed_sum_norm_second_moment w
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hsq
    simp only [mul_one, one_pow, Fintype.expect_one, sq_abs, hsq] at hcs
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Sign reversal on the training record. -/
private def signFlip (n : ℕ) : Word n ≃ Word n := Equiv.piCongrRight fun _ => Equiv.boolNot

/-- The maximal signed fit attained by a legal parameter vector. -/
private noncomputable def bestFit {d : ℕ} (f : Word d → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty f

/-- Every score in the table is bounded by its attained optimum. -/
private theorem le_bestFit {d : ℕ} (f : Word d → ℝ) (s : Word d) : f s ≤ bestFit f :=
  Finset.le_sup' f (Finset.mem_univ s)

/-- The maximum of a finite nonempty table is one of its values. -/
private theorem bestFit_attained {d : ℕ} (f : Word d → ℝ) : ∃ s, bestFit f = f s := by
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨s, le_antisymm (Finset.sup'_le _ _ hs) (le_bestFit f s)⟩

/-- Finite class of the true fused scores with an arbitrary common intercept. -/
@[expose] public noncomputable def parityScoreClass {X : Type*} {d : ℕ}
    (edges : Finset (Finset (Fin d))) (c : Finset (Fin d) → X → ℝ) (b : X → ℝ) :
    Set (X → ℝ) :=
  Set.range fun s : Word d => fun x => b x + multilinear edges id (fun e => c e x) (fun v => fairSign (s v))

/-- Each column norm is computed only after both experts' coefficients have been fused.
The lower estimate charges at most the square root of the density load at every record. -/
public theorem empirical_density {X : Type*} {d n k : ℕ} (hd : 0 < d) (hn : 0 < n)
    (edges : Finset (Finset (Fin d))) (a : ℕ)
    (degree : ∀ e ∈ edges, e.card ≤ k)
    (density : ∀ F : Finset {e // e ∈ edges}, F.card ≤ (F.biUnion fun e => e.val).card * a)
    (c : Finset (Fin d) → X → ℝ) (b : X → ℝ) (x : Fin n → X) :
    let H := (∑ e ∈ edges, Real.sqrt (∑ i, (c e (x i))^2)) / n
    let R := empiricalSignedComplexity (parityScoreClass edges c b) x
    R ≤ H ∧ H ≤ 3 * (2:ℝ)^k * (Real.sqrt a * 3^k) * (2*(k:ℝ)^2) * R := by
  classical
  let Z (σ : Word n) (e : Finset (Fin d)) := ∑ i, fairSign (σ i) * c e (x i)
  let P (σ : Word n) (s : Word d) := multilinear edges id (Z σ) (fun v => fairSign (s v))
  let A (σ : Word n) := ∑ i, fairSign (σ i) * b (x i)
  let hi (σ : Word n) := bestFit (P σ)
  let W (σ : Word n) := (hi σ + hi (signFlip n σ))/2
  let K := (2:ℝ)^k * (Real.sqrt a * 3^k) * (2*(k:ℝ)^2)
  have zflip (σ : Word n) (e : Finset (Fin d)) : Z (signFlip n σ) e = -Z σ e := by
    simp [Z, signFlip, Equiv.piCongrRight, Equiv.boolNot, fairSign_not, Finset.sum_neg_distrib]
  have pflip (σ : Word n) (s : Word d) : P (signFlip n σ) s = -P σ s := by
    simp [P, multilinear, zflip, Finset.sum_neg_distrib]
  have aflip (σ : Word n) : A (signFlip n σ) = -A σ := by
    simp [A, signFlip, Equiv.piCongrRight, Equiv.boolNot, fairSign_not, Finset.sum_neg_distrib]
  have ha := Fintype.expect_equiv (signFlip n) A (fun σ => - A σ) (by intro σ; rw [aflip,neg_neg])
  rw [Finset.expect_neg_distrib] at ha
  have ha0 : (𝔼 σ, A σ) = 0 := by linarith
  have hhi : (𝔼 σ, hi (signFlip n σ)) = 𝔼 σ, hi σ :=
    Fintype.expect_equiv (signFlip n) _ _ (fun _ => rfl)
  have hwmean : (𝔼 σ, W σ) = 𝔼 σ, hi σ := by
    simp only [W, ← Finset.expect_div, Finset.expect_add_distrib, hhi]
    ring
  have repr (σ : Word n) (s : Word d) :
      (∑ i, fairSign (σ i) * (b (x i) +
        multilinear edges id (fun e => c e (x i)) (fun v => fairSign (s v)))) = A σ + P σ s := by
    simp only [A,P,multilinear,Z,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have sup (σ : Word n) : sSup ((fun f => ∑ i, fairSign (σ i) * f (x i)) '' parityScoreClass edges c b) =
      A σ + hi σ := by
    obtain ⟨s,hs⟩ := bestFit_attained (P σ)
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨_, ⟨s,rfl⟩, ?_⟩
      exact (repr σ s).trans (congrArg (A σ + ·) hs.symm)
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact (repr σ t).le.trans (add_le_add le_rfl (le_bestFit _ t))
  have Rmean : empiricalSignedComplexity (parityScoreClass edges c b) x = (𝔼 σ, hi σ)/n := by
    simp only [empiricalSignedComplexity, sup, Finset.expect_add_distrib, ha0, zero_add]
  have hvertex (σ : Word n) (s : Word d) :
      -hi (signFlip n σ) ≤ P σ s ∧ P σ s ≤ hi σ := by
    have h := le_bestFit (P (signFlip n σ)) s
    change P (signFlip n σ) s ≤ hi (signFlip n σ) at h
    exact ⟨by rw [pflip] at h; linarith, le_bestFit _ s⟩
  have mass (σ : Word n) : ∑ e ∈ edges, |Z σ e| ≤ K * W σ := by
    let mid := (hi σ - hi (signFlip n σ))/2
    have hw : 0 ≤ W σ := by
      have p := hvertex σ (fun _ => true)
      dsimp only [W]
      linarith [p.1,p.2]
    have H := density_width hd edges (Z σ) a degree density mid (W σ) hw (by
      intro t ht
      let s (i : Fin d) := decide (t i = 1)
      have eq (i : Fin d) : fairSign (s i) = t i := by
        rcases ht i with h | h <;> norm_num [s, fairSign, h]
      have h := hvertex σ s
      change -hi (signFlip n σ) ≤ multilinear edges id (Z σ) (fun i => fairSign (s i)) ∧
        multilinear edges id (Z σ) (fun i => fairSign (s i)) ≤ hi σ at h
      simp_rw [eq] at h
      constructor <;> dsimp only [mid,W] <;> linarith [h.1,h.2])
    exact H.trans_eq (by dsimp [K]; ring)
  have one (σ : Word n) (s : Word d) : P σ s ≤ ∑ e ∈ edges, |Z σ e| := by
    unfold P multilinear
    apply Finset.sum_le_sum
    intro e _
    have h (i : Fin d) : |fairSign (s i)| = 1 := by cases s i <;> simp [fairSign]
    calc
      _ ≤ _ := le_abs_self _
      _ = _ := by simp [abs_mul, Finset.abs_prod, h]
  have upper (σ : Word n) : hi σ ≤ ∑ e ∈ edges, |Z σ e| := Finset.sup'_le _ _ fun s _ => one σ s
  have swap : (𝔼 σ : Word n, ∑ e ∈ edges, |Z σ e|) = ∑ e ∈ edges, 𝔼 σ, |Z σ e| := by
    simp only [Finset.expect, Finset.smul_sum]
    rw [Finset.sum_comm]
  have utl := Finset.expect_le_expect (s := Finset.univ) fun σ _ => upper σ
  have ltl := Finset.expect_le_expect (s := Finset.univ) fun σ _ => mass σ
  rw [swap] at utl ltl
  rw [← Finset.mul_expect, hwmean] at ltl
  have hu := utl.trans (Finset.sum_le_sum (s := edges) fun e _ => (weighted_sign_norm (fun i => c e (x i))).2)
  have hl : (∑ e ∈ edges, Real.sqrt (∑ i, c e (x i)^2)) ≤ 3*(K*(𝔼 σ, hi σ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ltl (by norm_num : (0:ℝ) ≤ 3))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have h := (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mp (weighted_sign_norm (fun i => c e (x i))).1
    simpa only [Z, mul_comm] using h
  dsimp only
  rw [Rmean]
  refine ⟨div_le_div_of_nonneg_right hu (by positivity), ?_⟩
  exact (div_le_div_of_nonneg_right hl (by positivity : (0:ℝ) ≤ n)).trans_eq (by dsimp [K]; ring)

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
