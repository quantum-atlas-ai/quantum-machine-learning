module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.NonlinearPhases
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Coefficient-weighted Fourier transfer for general scalar angle classes

A word of length k selects k signed occurrences from the same scalar class.
Both quantum coefficients and row choices may vary with the trained model.
The signed class is bounded on the actual fixed record. The final estimate
does not charge the number of independent rows, atoms, or wires.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

/-- A real part of a complex exponential in a signed list of selected angle functions. -/
public structure WordAtom (H : Type*) where
  amp : ℂ
  degree : ℕ
  rows : Fin degree → Bool × H

/-- One atom evaluated as the real part of its complex weighted phase. -/
@[expose] public noncomputable def atomScore {H X : Type*} (val : X → H → ℝ)
    (a : WordAtom H) (x : X) : ℝ :=
  let z := ∑ j, fairSign (a.rows j).1 * val x (a.rows j).2
  a.amp.re * Real.cos z - a.amp.im * Real.sin z

/-- The actual real score is the sum of its Fourier contributions. -/
@[expose] public noncomputable def wordScore {H X : Type*} (val : X → H → ℝ)
    (p : List (WordAtom H)) (x : X) : ℝ :=
  (p.map fun a => atomScore val a x).sum

/-- Geometric coefficient mass, with rho=exp(-t); repeated atoms are permitted. -/
@[expose] public noncomputable def wordMass {H : Type*} (ρ : ℝ) (p : List (WordAtom H)) : ℝ :=
  (p.map fun a => ‖a.amp‖/ρ^a.degree).sum

variable {X H : Type*} [Nonempty H]

/-- Each of sine and cosine is bounded by one on every input in the record. -/
private theorem trigBdd {P : Type*} {n : ℕ} (u : Fin n → P → ℝ)
    (h : ∀ i z, |u i z| ≤ 1) (σ : Fin n → Bool) :
    BddAbove (Set.range fun z => |∑ i, fairSign (σ i)*u i z|) := by
  refine ⟨∑ _ : Fin n, (1:ℝ),?_⟩
  rintro _ ⟨z,rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases he : σ i <;> simpa [he,fairSign] using h i z

/-- Supremum for a fixed sign word, as distinguished from its expectation. -/
private noncomputable def trigTop {n : ℕ} (k : ℕ) (v : Fin n → H → ℝ) (φ : ℝ → ℝ)
    (σ : Fin n → Bool) : ℝ :=
  signTop (fun w : Fin k → Bool × H => |∑ i, fairSign (σ i)*φ (degreePhase v i w)|)

omit [Nonempty H] in
/-- The one-word absolute sum is dominated by the true degree-k supremum. -/
private theorem trig_le_top {n k : ℕ} (v : Fin n → H → ℝ) (φ : ℝ → ℝ)
    (h : ∀ z, |φ z| ≤ 1) (σ : Fin n → Bool) (w : Fin k → Bool × H) :
    |∑ i, fairSign (σ i)*φ (degreePhase v i w)| ≤ trigTop k v φ σ :=
  le_csSup (trigBdd (fun i (w : Fin k → Bool × H) => φ (degreePhase v i w))
    (fun _ _ => h _) σ) ⟨w,rfl⟩

omit [Nonempty H] in
/-- A single complex coefficient is charged against both real phase envelopes. -/
private theorem atom_le {n : ℕ} (val : X → H → ℝ) (a : WordAtom H)
    (x : Fin n → X) (σ : Fin n → Bool) :
    (∑ i, fairSign (σ i)*atomScore val a (x i)) ≤ ‖a.amp‖*
      (trigTop a.degree (fun i => val (x i)) Real.cos σ +
        trigTop a.degree (fun i => val (x i)) Real.sin σ) := by
  let v := fun i => val (x i)
  let U := ∑ i, fairSign (σ i)*Real.cos (degreePhase v i a.rows)
  let V := ∑ i, fairSign (σ i)*Real.sin (degreePhase v i a.rows)
  have heq : (∑ i, fairSign (σ i)*atomScore val a (x i)) = a.amp.re*U - a.amp.im*V := by
    simp only [U,V,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold atomScore degreePhase
    dsimp [v]
    ring
  rw [heq,mul_add]
  have hc := trig_le_top v Real.cos Real.abs_cos_le_one σ a.rows
  have hs := trig_le_top v Real.sin Real.abs_sin_le_one σ a.rows
  have h₁ : a.amp.re*U ≤ ‖a.amp‖ * trigTop a.degree v Real.cos σ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) hc (abs_nonneg _) (norm_nonneg _)
  have h₂ : -(a.amp.im*V) ≤ ‖a.amp‖ * trigTop a.degree v Real.sin σ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_im_le_norm _) hs (abs_nonneg _) (norm_nonneg _)
  linarith

/-- The ordinary empirical signed complexity after a training-selected Fourier
expansion and general nonlinear angle substitution. No width or degree count
appears in the final bound. -/
public theorem empiricalSignedComplexity_word_le {n : ℕ} (hn : 0 < n) (D : ℕ)
    (ρ A : ℝ) (hρ : 0 < ρ) (hr : ρ < 1) (hA : 0 ≤ A)
    (val : X → H → ℝ) (x : Fin n → X) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i h, |val (x i) h| ≤ M) :
    empiricalSignedComplexity
      {f | ∃ p : List (WordAtom H), wordMass ρ p ≤ A ∧ (∀ a ∈ p, a.degree ≤ D) ∧ f = wordScore val p} x ≤
      A * ((1-ρ)⁻¹ * Real.sqrt n + (ρ/(1-ρ)^2)*(4*absoluteWidth (fun i => val (x i))))/n := by
  let v := fun i => val (x i)
  let T := fun k σ => trigTop k v Real.cos σ + trigTop k v Real.sin σ
  let env := fun σ => ∑ k ∈ Finset.range (D+1), ρ^k*T k σ
  have ht (k) (σ : Fin n → Bool) : 0 ≤ T k σ := by
    let w : Fin k → Bool × H := fun _ => (true,Classical.ofNonempty)
    have h₁ := (abs_nonneg _).trans (trig_le_top v Real.cos Real.abs_cos_le_one σ w)
    have h₂ := (abs_nonneg _).trans (trig_le_top v Real.sin Real.abs_sin_le_one σ w)
    exact add_nonneg h₁ h₂
  have each (k) (hk : k ≤ D) (σ : Fin n → Bool) : ρ^k*T k σ ≤ env σ :=
    Finset.single_le_sum (fun j _ => mul_nonneg (pow_nonneg hρ.le j) (ht j σ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have sumBound (p : List (WordAtom H)) (hp : ∀ a ∈ p, a.degree ≤ D) (σ : Fin n → Bool) :
      (∑ i, fairSign (σ i)*wordScore val p (x i)) ≤ wordMass ρ p * env σ := by
    induction p with
    | nil => simp [wordScore,wordMass]
    | cons a p ih =>
      have hadd (i : Fin n) : wordScore val (a::p) (x i) =
          atomScore val a (x i) + wordScore val p (x i) := rfl
      simp_rw [hadd,mul_add,Finset.sum_add_distrib]
      change _ ≤ (‖a.amp‖/ρ^a.degree + wordMass ρ p)*env σ
      rw [add_mul]
      apply add_le_add _ (ih fun b hb => hp b (List.mem_cons_of_mem _ hb))
      refine (atom_le val a x σ).trans ?_
      have h := mul_le_mul_of_nonneg_left (each a.degree (hp a (by simp)) σ)
        (div_nonneg (norm_nonneg a.amp) (pow_nonneg hρ.le a.degree))
      convert h using 1
      change ‖a.amp‖ * T a.degree σ = _
      field_simp
  have upper (σ : Fin n → Bool) : sSup ((fun f : X → ℝ => ∑ i, fairSign (σ i)*f (x i)) ''
      {f | ∃ p : List (WordAtom H), wordMass ρ p ≤ A ∧ (∀ a ∈ p, a.degree ≤ D) ∧ f = wordScore val p}) ≤ A*env σ := by
    have ne : ∃ f, ∃ p : List (WordAtom H), wordMass ρ p ≤ A ∧ (∀ a ∈ p, a.degree ≤ D) ∧ f = wordScore val p :=
      ⟨_, [], by simpa [wordMass] using hA, by simp, rfl⟩
    apply csSup_le (Set.Nonempty.image _ ne)
    rintro _ ⟨_,⟨p,hm,hp,rfl⟩,rfl⟩
    exact (sumBound p hp σ).trans (mul_le_mul_of_nonneg_right hm
      (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ.le _) (ht k σ)))
  have ctr (k : ℕ) : (𝔼 σ, T k σ) ≤ Real.sqrt n + 4*k*absoluteWidth v := by
    simp only [T,Finset.expect_add_distrib]
    exact degreeTrig_width (k := k) v hM hv
  have hmean : (𝔼 σ, env σ) ≤ ∑ k ∈ Finset.range (D+1), ρ^k*(Real.sqrt n + 4*k*absoluteWidth v) := by
    simp only [env,Finset.expect_sum_comm,← Finset.mul_expect]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ctr k) (pow_nonneg hρ.le _)
  have hw : 0 ≤ absoluteWidth v := by
    apply Finset.expect_nonneg
    intro σ _
    let h := Classical.ofNonempty (α := H)
    refine (abs_nonneg _).trans (le_csSup ?_ ⟨h,rfl⟩)
    refine ⟨∑ _ : Fin n, M,?_⟩
    rintro _ ⟨j,rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    cases he : σ i <;> simpa [he,fairSign] using hv i j
  have geom := hasSum_geometric_of_lt_one hρ.le hr
  have arith := hasSum_coe_mul_geometric_of_norm_lt_one (r := ρ) (by simpa [Real.norm_eq_abs,abs_of_pos hρ] using hr)
  have hg := (geom.summable.sum_le_tsum (Finset.range (D+1)) (fun i _ => pow_nonneg hρ.le i)).trans_eq geom.tsum_eq
  have ha := (arith.summable.sum_le_tsum (Finset.range (D+1)) (fun i _ => mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hρ.le i))).trans_eq arith.tsum_eq
  have total : (𝔼 σ, env σ) ≤ (1-ρ)⁻¹*Real.sqrt n + (ρ/(1-ρ)^2)*(4*absoluteWidth v) := by
    refine hmean.trans ?_
    have idn (k : ℕ) : ρ^k*(Real.sqrt n+4*k*absoluteWidth v) =
        ρ^k*Real.sqrt n + ((k:ℝ)*ρ^k)*(4*absoluteWidth v) := by ring
    simp_rw [idn,Finset.sum_add_distrib,← Finset.sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right ha (by positivity))
  unfold empiricalSignedComplexity
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hn).le
  refine (Finset.expect_le_expect (s := Finset.univ) (fun σ _ => upper σ)).trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left total hA

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
