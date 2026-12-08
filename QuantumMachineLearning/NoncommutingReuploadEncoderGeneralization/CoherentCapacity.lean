module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CoherentSpectrum

set_option autoImplicit false
set_option warningAsError true

/-!
# Statistical capacity of the actual weakly coupled coherent order difference

The tensor product is telescoped before taking the input-angle class. One
factor is replaced by its small order defect and all others are charged by
their finite full-factor envelopes. Uniform sums of the two physical ZZ
banks then bound the actual Born-score class on each recorded example.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped Classical

private theorem finite_products {I : Type} [DecidableEq I] {m : ℕ} {t : ℝ} (ht : 0≤t)
    (F G : I → (Fin m → ℝ) → ℂ) (a b : I → ℝ) (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i)
    (h : ∀ i, Expands t 2 (1+a i) (F i) ∧ Expands t 2 (1+a i) (G i) ∧
      Expands t 2 (b i) (fun z => F i z-G i z)) (s : Finset I) :
    let E := Real.exp (∑ i ∈ s, a i)
    Expands t (2*s.card) E (fun z => ∏ i ∈ s, F i z) ∧
    Expands t (2*s.card) E (fun z => ∏ i ∈ s, G i z) ∧
    Expands t (2*s.card) ((∑ i ∈ s, b i)*E) (fun z => (∏ i ∈ s, F i z)-(∏ i ∈ s, G i z)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using And.intro (expands_const m t 1) (And.intro (expands_const m t 1) (expands_const m t 0))
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      Real.exp_add]
    have si : 1+a i ≤ Real.exp (a i) := by linarith [Real.add_one_le_exp (a i)]
    have f := (h i).1.weaken si le_rfl
    have g := (h i).2.1.weaken si le_rfl
    have bs : b i ≤ b i*Real.exp (a i) :=
      (le_of_eq (mul_one _).symm).trans (mul_le_mul_of_nonneg_left (Real.one_le_exp (ha i)) (hb i))
    have d := (h i).2.2.weaken bs le_rfl
    have deg : 2+2*s.card=2*(s.card+1) := by omega
    refine ⟨by simpa only [deg] using f.mul ht ih.1,by simpa only [deg] using g.mul ht ih.2.1,?_⟩
    have sum := (f.mul ht ih.2.2).add (d.mul ht ih.2.1)
    rw [deg] at sum
    convert sum using 1
    · ring
    · funext z; ring

/-- Uniform exponential mass of the *physical paired readout*, at each
fixed choice of gates and before tying the two sets of occurrence rows. -/
public theorem coherent_paired_certificate {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}
    (b c : W → Fin m) (l μ : W → ℝ) (t : ℝ) (ht : 0≤t) (ε : ℝ)
    (hl : ∑ i, |l i| ≤ ε) (hμ : ∑ i, |μ i| ≤ ε) :
    let v := Real.exp t
    let K := 2*v+2*v^2
    ∃ p : OccurrenceAtoms m, (∀ z, occurrenceScore p z =
       targetY (coherentKet (z ∘ b) (z ∘ c) l μ)-targetY (movedKet (z ∘ b) (z ∘ c) l μ)) ∧
      occurrenceMass t p ≤ (1+2*K)*ε*Real.exp (2*K*ε) ∧
      ∀ a ∈ p, occurrenceDegree a.2 ≤ 2*Fintype.card W := by
  intro v K
  let F := fun i (z : Fin m → ℝ) => factor (z (b i)) (z (c i)) (l i) (μ i)
  let G := fun i (z : Fin m → ℝ) => movedFactor (z (b i)) (z (c i)) (l i) (μ i)
  let a := fun i => K*(|l i|+|μ i|)
  let B := fun i => (1+2*K)*|l i|
  have hk : 0≤K := by dsimp [K,v]; positivity
  have ha : ∀ i, 0≤a i := fun i => mul_nonneg hk (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hb : ∀ i, 0≤B i := fun i => mul_nonneg (by positivity) (abs_nonneg _)
  have prod := (finite_products ht F G a B ha hb (fun i => coherent_factor_budgets (b i) (c i)
    (l i) (μ i) t ht) Finset.univ).2.2
  have smallA : (∑ i, a i) ≤ 2*K*ε := by
    simp only [a,← Finset.mul_sum,Finset.sum_add_distrib]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hl hμ) hk]
  have smallB : (∑ i, B i) ≤ (1+2*K)*ε := by
    simpa [B,Finset.mul_sum] using mul_le_mul_of_nonneg_left hl (show 0≤1+2*K by positivity)
  have big := mul_le_mul smallB (Real.exp_le_exp.mpr smallA) (Real.exp_nonneg _) ((Finset.sum_nonneg fun i _ => hb i).trans smallB)
  obtain ⟨p,eq,mass,deg⟩ := (prod.weaken big le_rfl).scale (-Complex.I)
  refine ⟨p,?_,by simpa using mass,?_⟩
  · intro z
    have r := congrArg Complex.re (eq z)
    change (occEval p z).re = _
    simpa [F,G,movedFactor,coherent_target_score,moved_target_score,Function.comp_def,Complex.mul_re] using r
  · intro u hu; exact_mod_cast deg u hu

/-- Fixed-record complexity of the genuine paired Born scores after jointly
training all quantum angles and classical functions. The rate is O(ε/√n)
whenever the row class has O(√n) unnormalized absolute sign width. -/
public theorem coherent_paired_capacity {X H Θ W : Type} [Nonempty H] [Nonempty Θ]
    [Fintype W] [DecidableEq W] {n m : ℕ} (hn : 0<n) (s : Fin n → X)
    (val : X → H → ℝ) (row : Θ → Fin m → H) (b c : W → Fin m) (l μ : Θ → W → ℝ)
    {t ε M : ℝ} (ht : 0<t) (he : 0≤ε) (hM : 0≤M) (hv : ∀ i h, |val (s i) h|≤M)
    (hl : ∀ θ, ∑ i, |l θ i|≤ε) (hμ : ∀ θ, ∑ i, |μ θ i|≤ε) :
    let a := Real.exp (-t)
    let K := 2*Real.exp t+2*(Real.exp t)^2
    let z := fun θ x j => val x (row θ j)
    empiricalSignedComplexity (Set.range (fun θ x =>
      targetY (coherentKet (z θ x ∘ b) (z θ x ∘ c) (l θ) (μ θ))-
      targetY (movedKet (z θ x ∘ b) (z θ x ∘ c) (l θ) (μ θ)))) s ≤
    ((1+2*K)*ε*Real.exp (2*K*ε))*((1-a)⁻¹*Real.sqrt n+(a/(1-a)^2)*(4*absoluteWidth (fun i => val (s i))))/n := by
  intro a K z
  choose p eq mass deg using fun θ => coherent_paired_certificate b c (l θ) (μ θ) t ht.le ε (hl θ) (hμ θ)
  have h0 : 0 ≤ (1+2*K)*ε*Real.exp (2*K*ε) := by dsimp [K]; positivity
  have h := empirical_occurrence_nonlinear (D := 2*Fintype.card W) hn s val row p ht h0 hM hv mass (by simpa using deg)
  simpa only [eq,z,K,a] using h

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
