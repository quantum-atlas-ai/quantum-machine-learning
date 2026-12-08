module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OccurrenceWords
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.LossContraction
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-!
# Nonlinear occurrence-angle readouts on a finite labeled population

The score is the measured integer-frequency polynomial in the actual
training-selected angle functions. A bound on the scalar encoder's signed
width on the record, rather than the number of rows, prices its contribution.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

/-- A single Fourier atom has uniformly bounded real output. -/
private theorem abs_atomScore {H X : Type*} (val : X → H → ℝ) (a : WordAtom H) (x : X) :
    |atomScore val a x| ≤ 2*‖a.amp‖ := by
  unfold atomScore
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  let z := ∑ j, fairSign (a.rows j).1 * val x (a.rows j).2
  change |a.amp.re| * |Real.cos z| + |a.amp.im| * |Real.sin z| ≤ 2*‖a.amp‖
  have h₁ := mul_le_mul (Complex.abs_re_le_norm a.amp) (Real.abs_cos_le_one z)
    (abs_nonneg _) (norm_nonneg a.amp)
  have h₂ := mul_le_mul (Complex.abs_im_le_norm a.amp) (Real.abs_sin_le_one z)
    (abs_nonneg _) (norm_nonneg a.amp)
  linarith

/-- A global bounded mass also bounds the real scores inside all sign
suprema. This uses only the geometric attenuation lying between zero and one. -/
public theorem abs_wordScore {H X : Type*} (val : X → H → ℝ) (p : List (WordAtom H))
    (x : X) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1) : |wordScore val p x| ≤ 2*wordMass ρ p := by
  induction p with
  | nil => simp [wordScore,wordMass]
  | cons a p ih =>
    change |atomScore val a x + wordScore val p x| ≤ 2*(‖a.amp‖/ρ^a.degree + wordMass ρ p)
    have h : ‖a.amp‖ ≤ ‖a.amp‖/ρ^a.degree :=
      (le_div_iff₀ (pow_pos hρ _)).mpr
        ((mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.le hr) (norm_nonneg _)).trans_eq (mul_one _))
    linarith [abs_add_le (atomScore val a x) (wordScore val p x), abs_atomScore val a x]

/-- Restricting the trained class on a deterministic record reduces its
empirical signed complexity when the larger class has bounded values. -/
private theorem complexity_mono {X : Type*} {n : ℕ} (s : Fin n → X)
    {F G : Set (X → ℝ)} (hne : F.Nonempty) (hsub : F ⊆ G) {B : ℝ}
    (hb : ∀ g ∈ G, ∀ i, |g (s i)| ≤ B) :
    empiricalSignedComplexity F s ≤ empiricalSignedComplexity G s := by
  unfold empiricalSignedComplexity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.expect_le_expect
  intro σ _
  let total := fun f : X → ℝ => ∑ i, fairSign (σ i)*f (s i)
  have bounded : BddAbove (total '' G) := by
    refine ⟨∑ _ : Fin n, B,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    apply Finset.sum_le_sum
    intro i _
    apply (le_abs_self _).trans
    cases he : σ i <;> simpa [he,fairSign] using hb g hg i
  exact csSup_le_csSup bounded (hne.image _) (Set.image_mono hsub)

/-- The empirical bound after substituting general scalar encoders into the
actual integer-frequency readout; all trainable choices share the same sample. -/
public theorem empirical_occurrence_nonlinear {X H Θ : Type} [Nonempty H] [Nonempty Θ]
    {n m D : ℕ} (hn : 0 < n) (x : Fin n → X) (val : X → H → ℝ)
    (row : Θ → Fin m → H) (p : Θ → OccurrenceAtoms m) {t A M : ℝ} (ht : 0<t)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hv : ∀ i h, |val (x i) h| ≤ M)
    (hMass : ∀ θ, occurrenceMass t (p θ) ≤ A)
    (hD : ∀ θ a, a ∈ p θ → occurrenceDegree a.2 ≤ D) :
    let ρ := Real.exp (-t)
    empiricalSignedComplexity
      (Set.range (fun θ z => occurrenceScore (p θ) (fun j => val z (row θ j)))) x ≤
      A * ((1-ρ)⁻¹ * Real.sqrt n + (ρ/(1-ρ)^2)*(4*absoluteWidth (fun i => val (x i))))/n := by
  intro ρ
  have hp : 0 < ρ := Real.exp_pos _
  have hr : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  refine le_trans (complexity_mono x (Set.range_nonempty _) ?_ (B := 2*A) ?_)
    (empiricalSignedComplexity_word_le hn D ρ A hp hr hA val x hM hv)
  · rintro _ ⟨θ,rfl⟩
    refine ⟨toWords (row θ) (p θ), ?_, ?_, ?_⟩
    · exact (wordMass_occurrence (row θ) (p θ) t).trans_le (hMass θ)
    · intro a ha
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
      have h := (wordRows_degree s.2 (row θ)).le.trans (hD θ s hs)
      exact_mod_cast h
    · funext z
      exact (wordScore_occurrence (row θ) (p θ) val z).symm
  · rintro _ ⟨atoms,hm,_,rfl⟩ i
    exact (abs_wordScore val atoms (x i) hp hr.le).trans (by linarith)

/-- Uniform loss risk on a finite iid population after jointly selecting
a nonlinearly encoded readout, with arbitrary parameter sharing and a
single prespecified bound on the encoder's record-wise absolute width. -/
public theorem nonlinear_population_risk {X H Θ : Type} [Fintype X] [DecidableEq X]
    [Nonempty H] [Nonempty Θ] {n m D : ℕ} (hn : 0<n) (law : FinDist X)
    (val : X → H → ℝ) (row : Θ → Fin m → H) (p : Θ → OccurrenceAtoms m)
    {t A M W : ℝ} (ht : 0<t) (hA : 0 ≤ A) (hM : 0 ≤ M) (hv : ∀ z h, |val z h| ≤ M)
    (hMass : ∀ θ, occurrenceMass t (p θ) ≤ A)
    (hD : ∀ θ a, a ∈ p θ → occurrenceDegree a.2 ≤ D)
    (hW : ∀ x : Fin n → X, absoluteWidth (fun i => val (x i)) ≤ W)
    (loss : X → ℝ → ℝ) (hl : ∀ z q, loss z q ∈ Set.Icc 0 1)
    (hc : ∀ z q q', |loss z q - loss z q'| ≤ |q-q'|) (u : ℝ) (hu : 0<u) :
    let ρ := Real.exp (-t)
    let K := A*((1-ρ)⁻¹*Real.sqrt n + (ρ/(1-ρ)^2)*(4*W))/n
    let score := fun θ z => occurrenceScore (p θ) (fun j => val z (row θ j))
    let observed := fun θ z => loss z (score θ z)
    law.probEvent (fun s : Fin n → X => ∃ θ, 2*K+u <
      law.expect (observed θ)-FinDist.avg (observed θ) s) ≤ Real.exp (-2*(n:ℝ)*u^2) := by
  intro ρ K score observed
  have hp : 0 < ρ := Real.exp_pos _
  have hr : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  apply finite_score_risk_tail hn law score observed (M := 2*A) _
    (fun θ z => hl z _) (fun z θ η => hc z _ _) _ u hu
  · intro θ z
    change |occurrenceScore _ _| ≤ _
    rw [← wordScore_occurrence (row θ) (p θ) val z]
    refine (abs_wordScore val _ z hp hr.le).trans ?_
    change 2*wordMass (Real.exp (-t)) _ ≤ _
    rw [wordMass_occurrence]
    linarith [hMass θ]
  · intro s
    refine (empirical_occurrence_nonlinear hn s val row p ht hA hM (fun i => hv (s i))
      hMass hD).trans ?_
    change A*((1-ρ)⁻¹*Real.sqrt n + (ρ/(1-ρ)^2)*(4*absoluteWidth _))/n ≤ K
    dsimp only [K]
    gcongr
    exact hW s

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
