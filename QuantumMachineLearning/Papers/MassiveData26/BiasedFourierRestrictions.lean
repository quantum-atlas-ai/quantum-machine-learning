module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationRounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Random restrictions and biased Fourier coefficients

For arXiv:2008.07003v3, Claim 5.11. We use the paper's three-outcome
restriction at each coordinate and factor the signed probability of
each resulting bit string. This gives the same coefficient identity
directly from the finite product laws.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (toSign)

noncomputable section
@[expose] public section

/-- The source's free, positive-pin and negative-pin probabilities. -/
def forrelationRestrictionLaw (μ : ℝ) (hμ : |μ| ≤ 1) : FinDist (Option Bool) where
  prob b := match b with
    | none => (1 - μ ^ 2) / 2
    | some s => (1 + toSign s * μ) ^ 2 / 4
  nonneg b := by
    cases b with
    | none =>
      have h := pow_le_pow_left₀ (abs_nonneg μ) hμ 2
      rw [sq_abs, one_pow] at h
      exact div_nonneg (sub_nonneg.mpr h) (by norm_num)
    | some s => positivity
  sum_one := by
    simp [Fintype.sum_option, toSign]
    ring

/-- Fill the free coordinates of a restriction with the supplied signs. -/
def restrictForrelationInput {m : ℕ} (ρ : Fin m → Option Bool) (x : Fin m → Bool) : Fin m → Bool :=
  fun i => (ρ i).getD (x i)

/-- The normalized biased character factor at one coordinate. -/
def forrelationFourierFactor (μ : ℝ) (selected : Prop) [Decidable selected] (x : Bool) : ℝ :=
  if selected then (toSign x - μ) / Real.sqrt (1 - μ ^ 2) else 1

/-- The Fourier coefficient under independent signs indexed by a finite type. -/
def forrelationProductFourierCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (hμ : ∀ i, |μ i| < 1) (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  ∑ x : ι → Bool, (∏ i, (forrelationRoundSign (μ i) (hμ i).le).prob (x i)) *
    (f x * ∏ i, forrelationFourierFactor (μ i) (i ∈ S) (x i))

/-- The Fourier coefficient under the independent sign law of means μ. -/
def forrelationFourierCoefficient {m : ℕ} (μ : Fin m → ℝ) (hμ : ∀ i, |μ i| < 1)
    (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  forrelationProductFourierCoefficient μ hμ f S

/-- The uniform Fourier coefficient. A coordinate pinned by the restriction
can still be included in `S`, in which case the coefficient vanishes. -/
def forrelationUniformCoefficient {m : ℕ} (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  forrelationFourierCoefficient (fun _ => 0) (fun _ => by simp) f S

private theorem varianceRoot_pos {μ : ℝ} (hμ : |μ| < 1) : 0 < Real.sqrt (1 - μ ^ 2) := by
  have h := pow_lt_pow_left₀ hμ (abs_nonneg μ) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs, one_pow] at h
  exact Real.sqrt_pos.2 (sub_pos.mpr h)

private theorem signed_restriction_coordinate {μ : ℝ} (hμ : |μ| < 1)
    (selected z : Bool) :
    (∑ v : Option Bool × Bool,
      (forrelationRestrictionLaw μ hμ.le).prob v.1 *
        (forrelationRoundSign 0 (by simp)).prob v.2 *
        ((if v.1.getD v.2 = z then 1 else 0) * forrelationFourierFactor 0 (selected = true) v.2)) =
      (forrelationRoundSign μ hμ.le).prob z *
        ((if selected then Real.sqrt (1 - μ ^ 2) / 2 else 1) *
          forrelationFourierFactor μ (selected = true) z) := by
  have hpos := varianceRoot_pos hμ
  cases selected <;> cases z <;>
    simp [Fintype.sum_prod_type, Fintype.sum_option, forrelationRestrictionLaw,
      forrelationRoundSign, forrelationFourierFactor, toSign, hpos.ne'] <;>
    field_simp <;> ring

private def restrictionSamplePairs (m : ℕ) :
    (Fin m → Option Bool × Bool) ≃ (Fin m → Option Bool) × (Fin m → Bool) where
  toFun v := (fun i => (v i).1, fun i => (v i).2)
  invFun v i := (v.1 i, v.2 i)
  left_inv v := by funext i; exact Prod.eta _
  right_inv v := by cases v; rfl

/-- Claim 5.11 with a factor of `σᵢ/2` at every tested coordinate. -/
theorem forrelation_restriction_coefficient {m : ℕ} (μ : Fin m → ℝ) (hμ : ∀ i, |μ i| < 1)
    (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) :
    (independentSampleLaw (fun i => forrelationRestrictionLaw (μ i) (hμ i).le)).expect
      (fun ρ => forrelationUniformCoefficient (fun x => f (restrictForrelationInput ρ x)) S) =
      (∏ i, if i ∈ S then Real.sqrt (1 - μ i ^ 2) / 2 else 1) *
        forrelationFourierCoefficient μ hμ f S := by
  classical
  let p := independentSampleLaw (fun i => forrelationRestrictionLaw (μ i) (hμ i).le)
  let p₀ := independentSampleLaw (fun _ : Fin m => forrelationRoundSign 0 (by simp))
  let pμ := independentSampleLaw (fun i => forrelationRoundSign (μ i) (hμ i).le)
  let scale (i : Fin m) := if i ∈ S then Real.sqrt (1 - μ i ^ 2) / 2 else 1
  let χ (x : Fin m → Bool) := ∏ i, forrelationFourierFactor 0 (i ∈ S) (x i)
  let χμ (x : Fin m → Bool) := ∏ i, forrelationFourierFactor (μ i) (i ∈ S) (x i)
  let localWeight (z : Fin m → Bool) (i : Fin m) (v : Option Bool × Bool) :=
    (forrelationRestrictionLaw (μ i) (hμ i).le).prob v.1 *
      (forrelationRoundSign 0 (by simp)).prob v.2 *
      ((if v.1.getD v.2 = z i then 1 else 0) * forrelationFourierFactor 0 (i ∈ S) v.2)
  have hlocal (z : Fin m → Bool) (i : Fin m) :
      (∑ v, localWeight z i v) =
        (forrelationRoundSign (μ i) (hμ i).le).prob (z i) *
          (scale i * forrelationFourierFactor (μ i) (i ∈ S) (z i)) := by
    by_cases hi : i ∈ S
    · simpa [localWeight, scale, forrelationFourierFactor, hi] using
        signed_restriction_coordinate (hμ i) true (z i)
    · simpa [localWeight, scale, forrelationFourierFactor, hi] using
        signed_restriction_coordinate (hμ i) false (z i)
  have hkernel (z : Fin m → Bool) :
      (∑ ρ, ∑ x, p.prob ρ * p₀.prob x * (if restrictForrelationInput ρ x = z then 1 else 0) * χ x) =
        pμ.prob z * ((∏ i, scale i) * χμ z) := by
    have hmask (ρ : Fin m → Option Bool) (x : Fin m → Bool) :
        (∏ i, if (ρ i).getD (x i) = z i then (1 : ℝ) else 0) =
          if restrictForrelationInput ρ x = z then 1 else 0 := by
      by_cases h : restrictForrelationInput ρ x = z
      · rw [ite_eq_left h]
        apply Finset.prod_eq_one
        intro i _
        exact ite_eq_left (congrFun h i)
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ : ∃ i, (ρ i).getD (x i) ≠ z i := by
          by_contra! hc
          exact h (funext hc)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    calc
      _ = ∑ v : Fin m → Option Bool × Bool, ∏ i, localWeight z i (v i) := by
        rw [← Equiv.sum_comp (restrictionSamplePairs m).symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro ρ _
        apply Finset.sum_congr rfl
        intro x _
        simp only [restrictionSamplePairs, Equiv.coe_fn_symm_mk, localWeight, Finset.prod_mul_distrib, hmask]
        simp only [p, p₀, independentSampleLaw, χ]
        ring
      _ = ∏ i, ∑ v, localWeight z i v := (Fintype.prod_sum _).symm
      _ = _ := by
        simp only [hlocal, Finset.prod_mul_distrib, pμ, independentSampleLaw, χμ]
  change (∑ ρ, p.prob ρ * ∑ x, p₀.prob x * (f (restrictForrelationInput ρ x) * χ x)) =
    (∏ i, scale i) * ∑ z, pμ.prob z * (f z * χμ z)
  calc
    _ = ∑ ρ, ∑ x, ∑ z, f z *
        (p.prob ρ * p₀.prob x * (if restrictForrelationInput ρ x = z then 1 else 0) * χ x) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_ite]
      ring
    _ = ∑ z, f z * (∑ ρ, ∑ x, p.prob ρ * p₀.prob x *
        (if restrictForrelationInput ρ x = z then 1 else 0) * χ x) := by
      conv_lhs => enter [2, ρ]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp only [hkernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring

/-- The level-`l` Fourier weight under product signs of means `μ`. -/
def forrelationFourierWeight {m : ℕ} (μ : Fin m → ℝ) (hμ : ∀ i, |μ i| < 1)
    (f : (Fin m → Bool) → ℝ) (l : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = l),
    |forrelationFourierCoefficient μ hμ f S|

/-- Theorem 3.4: a uniform level-weight bound on every restriction yields
a biased bound of `4^l` times that weight for means in `[-1/2,1/2]`. -/
theorem forrelation_biased_fourier_weight_le {m l : ℕ} (μ : Fin m → ℝ)
    (hμ : ∀ i, |μ i| ≤ 1 / 2) (f : (Fin m → Bool) → ℝ) (w : ℝ)
    (hrest : ∀ ρ : Fin m → Option Bool, forrelationFourierWeight (fun _ => 0)
      (fun _ => by simp) (fun x => f (restrictForrelationInput ρ x)) l ≤ w) :
    forrelationFourierWeight μ (fun i => (hμ i).trans_lt (by norm_num)) f l ≤ 4 ^ l * w := by
  let hm (i : Fin m) : |μ i| < 1 := (hμ i).trans_lt (by norm_num)
  let law := independentSampleLaw (fun i => forrelationRestrictionLaw (μ i) (hm i).le)
  let coeff (ρ : Fin m → Option Bool) (S : Finset (Fin m)) :=
    forrelationUniformCoefficient (fun x => f (restrictForrelationInput ρ x)) S
  let tilt := forrelationFourierCoefficient μ hm f
  let level := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = l)
  have hsqrt (i : Fin m) : (1 : ℝ) / 4 ≤ Real.sqrt (1 - μ i ^ 2) / 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hμ i) 2
    rw [sq_abs] at hsq
    have hbound : (1 : ℝ) / 2 ≤ Real.sqrt (1 - μ i ^ 2) := by
      apply (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 1 - μ i ^ 2)).mpr
      linarith
    linarith
  have hpoint (S : Finset (Fin m)) (hS : S ∈ level) :
      |tilt S| ≤ (4 : ℝ) ^ l * law.expect (fun ρ => |coeff ρ S|) := by
    let a := ∏ i : Fin m, if i ∈ S then Real.sqrt (1 - μ i ^ 2) / 2 else 1
    have hcard : S.card = l := (Finset.mem_filter.mp hS).2
    have ha : ((1 : ℝ) / 4) ^ l ≤ a := by
      change ((1 : ℝ) / 4) ^ l ≤ ∏ i : Fin m, if i ∈ S then Real.sqrt (1 - μ i ^ 2) / 2 else 1
      rw [← hcard, ← Finset.prod_const, Finset.prod_ite_mem_eq]
      exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hsqrt i)
    have hap : 0 ≤ a := (by positivity : 0 ≤ ((1 : ℝ) / 4) ^ l).trans ha
    have hid : law.expect (fun ρ => coeff ρ S) = a * tilt S :=
      forrelation_restriction_coefficient μ hm f S
    have htri : |law.expect (fun ρ => coeff ρ S)| ≤ law.expect (fun ρ => |coeff ρ S|) := by
      unfold FinDist.expect
      simpa only [abs_mul, abs_of_nonneg (law.nonneg _)] using
        (Finset.abs_sum_le_sum_abs (fun ρ => law.prob ρ * coeff ρ S) Finset.univ)
    rw [hid, abs_mul, abs_of_nonneg hap] at htri
    calc
      _ = (4 : ℝ) ^ l * (((1 : ℝ) / 4) ^ l * |tilt S|) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans htri) (by positivity)
  change (∑ S ∈ level, |tilt S|) ≤ _
  calc
    _ ≤ ∑ S ∈ level, (4 : ℝ) ^ l * law.expect (fun ρ => |coeff ρ S|) :=
      Finset.sum_le_sum hpoint
    _ = (4 : ℝ) ^ l * law.expect (fun ρ => ∑ S ∈ level, |coeff ρ S|) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold FinDist.expect
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold FinDist.expect
      calc
        _ ≤ ∑ ρ, law.prob ρ * w :=
          Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hrest ρ) (law.nonneg ρ)
        _ = _ := by rw [← Finset.sum_mul, law.sum_one, one_mul]

end
end
end QuantumMachineLearning.Papers.MassiveData26
