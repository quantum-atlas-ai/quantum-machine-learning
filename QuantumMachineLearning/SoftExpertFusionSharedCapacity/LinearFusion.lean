module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.EmpiricalDensity
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.FairSignTail
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.AffineGap
import Mathlib.Logic.Equiv.Bool

/-!
# Sharp fixed-record bounds for signed linear experts

The two experts share one parameter word, and inputs can have arbitrary
overlapping signed address responses. Fusion precedes column measurement.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Signed linear expert with a common, input-dependent intercept. -/
@[expose] public noncomputable def linearExpert {X : Type} {d : ℕ} (b : X → ℝ) (c : Fin d → X → ℝ)
    (θ : Fin d → Bool) (x : X) : ℝ := b x+∑ j, c j x*fairSign (θ j)

/-- Fusing the actual experts gives the signed sum of their shared responses on each row. -/
public theorem linear_fused {X : Type} {d : ℕ} (w p q : X → ℝ) (A B : Fin d → X → ℝ) :
    fused w (linearExpert p A) (linearExpert q B) = linearExpert
      (fun x => w x*p x+(1-w x)*q x) (fun j x => w x*A j x+(1-w x)*B j x) := by
  funext θ x
  simp only [fused,linearExpert,mul_add,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
  ring

/-- Independence of the selectable shared bits attains the sum of the absolute signed
column sums, with the same intercept and the same record on both sides. -/
public theorem linear_signed_width {X : Type} {d n : ℕ} (b : X → ℝ) (c : Fin d → X → ℝ) (xs : Fin n → X) :
    empiricalSignedComplexity (Set.range (linearExpert b c)) xs =
      (∑ j, 𝔼 σ : Fin n → Bool, |∑ i, fairSign (σ i)*c j (xs i)|)/(n:ℝ) := by
  classical
  let Z := fun (σ : Fin n → Bool) (j : Fin d) => ∑ i, fairSign (σ i)*c j (xs i)
  let C := fun (σ : Fin n → Bool) => ∑ i, fairSign (σ i)*b (xs i)
  have row (σ : Fin n → Bool) (θ : Fin d → Bool) :
      (∑ i, fairSign (σ i)*(linearExpert b c θ (xs i))) = C σ+∑ j, Z σ j*fairSign (θ j) := by
    unfold linearExpert C Z
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    congr 1
    exact Finset.sum_comm
  have sup (σ : Fin n → Bool) : sSup ((fun h : X → ℝ => ∑ i, fairSign (σ i)*h (xs i)) ''
      Set.range (linearExpert b c)) = C σ+∑ j, |Z σ j| := by
    let θ := fun j => decide (0 ≤ Z σ j)
    have best (j) : Z σ j*fairSign (θ j) = |Z σ j| := by
      by_cases h : 0 ≤ Z σ j
      · simp [θ,fairSign,h,abs_of_nonneg h]
      · simp [θ,fairSign,h,abs_of_neg (lt_of_not_ge h)]
    apply le_antisymm
    · apply csSup_le ((Set.range_nonempty _).image _)
      rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      change (∑ i, fairSign (σ i)*linearExpert b c t (xs i)) ≤ _
      rw [row]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j _
      cases t j <;> simp only [fairSign,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_neg_one] <;>
        first | exact le_abs_self _ | exact neg_le_abs _
    · have H := le_csSup (((Set.finite_range (linearExpert b c)).image (fun h : X → ℝ => ∑ i, fairSign (σ i)*h (xs i))).bddAbove)
        (show (∑ i, fairSign (σ i)*linearExpert b c θ (xs i)) ∈ _ from ⟨_,⟨θ,rfl⟩,rfl⟩)
      simpa only [row,best] using H
  have avg : (𝔼 σ : Fin n → Bool, C σ) = 0 := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrRight fun _ => Equiv.boolNot
    have flip (σ) : C (e σ) = -C σ := by simp [e,C,Equiv.piCongrRight,Equiv.boolNot,fairSign_not,Finset.sum_neg_distrib]
    have h := Fintype.expect_equiv e C (fun σ => -C σ) (by intro σ; rw [flip,neg_neg])
    rw [Finset.expect_neg_distrib] at h
    linarith
  unfold empiricalSignedComplexity
  simp_rw [sup]
  rw [Finset.expect_add_distrib,avg,zero_add,Finset.expect_sum_comm]

/-- Deterministic shared columns characterize the empirical complexity with constants
one and one over sqrt(3), including privately supported and cancelling coefficients. -/
public theorem linear_fusion_bounds {X : Type} {d n : ℕ} (w p q : X → ℝ) (A B : Fin d → X → ℝ)
    (xs : Fin n → X) :
    let c := fun j x => w x*A j x+(1-w x)*B j x
    let H := (∑ j, Real.sqrt (∑ i, (c j (xs i))^2))/(n:ℝ)
    let R := empiricalSignedComplexity (Set.range (fused w (linearExpert p A) (linearExpert q B))) xs
    H/Real.sqrt 3 ≤ R ∧ R ≤ H := by
  let c := fun j x => w x*A j x+(1-w x)*B j x
  have low (j) : Real.sqrt (∑ i, (c j (xs i))^2)/Real.sqrt 3 ≤
      𝔼 σ : Fin n → Bool, |∑ i, fairSign (σ i)*c j (xs i)| := by
    have h₂ := signed_sum_norm_second_moment (fun i => c j (xs i))
    simp only [smul_eq_mul,Real.norm_eq_abs,sq_abs] at h₂
    apply absolute_moment_lower _ (V:=∑ i, (c j (xs i))^2) (C:=Real.sqrt 3)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity) h₂
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact weighted_sign_fourth _
  have high (j) := (weighted_sign_norm (fun i => c j (xs i))).2
  dsimp only
  rw [linear_fused,linear_signed_width]
  change ((∑ j, Real.sqrt (∑ i, (c j (xs i))^2))/n)/Real.sqrt 3 ≤ _ ∧ _ ≤ _
  rw [div_right_comm,Finset.sum_div]
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => low j) (by positivity),
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => high j) (by positivity)⟩

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
