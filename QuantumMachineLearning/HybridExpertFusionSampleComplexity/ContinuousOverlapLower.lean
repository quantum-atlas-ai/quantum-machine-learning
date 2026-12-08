module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.ContinuousAddressReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Continuous shared experts and the finite-law risk lower bound

Parameters belong to real unit cubes. The finite inputs carry a region
and a coordinate/bit address. The same physical one-qubit score is used
at every occurrence of an address.

-/

open scoped BigOperators Matrix Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity

open IndependentCount

/-- One scalar parameter in the unit interval per trainable coordinate. -/
public abbrev ContinuousBlockParameter {G : Type} (d : G → ℕ) :=
  (g : G) → Fin (d g) → Set.Icc (0 : ℝ) 1

/-- The tagged address selects a coordinate and a bit of its shared score. -/
@[expose] public noncomputable def continuousBlockScore {G : Type} (d : G → ℕ) (b : ℕ)
    (h : ContinuousBlockParameter d) (x : (g : G) × Fin (d g * b)) : ℝ :=
  let k := finProdFinEquiv.symm x.2
  addressRotationZ (continuousBitAngle k.2 (h x.1 k.1).val)

/-- The actual addressed loss varies by at most the loss modulus times the
variation of the unique coordinate it uses. -/
public theorem continuousBlockLoss_abs_sub_le {G : Type} (d : G → ℕ) {b : ℕ} (hb : 0 < b)
    {a : ℝ} (ha : 0 ≤ a) (h h' : ContinuousBlockParameter d)
    (x : (g : G) × Fin (d g * b)) (y : Bool) :
    |signLoss (a * continuousBlockScore d b h x) y -
      signLoss (a * continuousBlockScore d b h' x) y| ≤
      (a / 2) * (Real.pi * wordGridScale b) *
        |(h x.1 (finProdFinEquiv.symm x.2).1).val -
          (h' x.1 (finProdFinEquiv.symm x.2).1).val| := by
  let k := finProdFinEquiv.symm x.2
  let u := (h x.1 k.1).val
  let v := (h' x.1 k.1).val
  let f := fun t => addressRotationZ (continuousBitAngle k.2 t)
  change |signLoss (a * f u) y - signLoss (a * f v) y| ≤
    (a / 2) * (Real.pi * wordGridScale b) * |u - v|
  have hdiff : signLoss (a * f u) y - signLoss (a * f v) y =
      (-(signValue y)) * (a / 2) * (f u - f v) := by
    unfold signLoss
    ring
  have hsign : |-(signValue y)| = 1 := by cases y <;> norm_num [signValue]
  rw [hdiff, abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (by positivity : 0 ≤ a / 2),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (continuousBitReadout_abs_sub_le hb k.2 u v) (by positivity)

/-- Scaling by a nonnegative amplitude at most one gives a loss in the unit interval. -/
public theorem continuousBlockLoss_mem_unitInterval {G : Type} (d : G → ℕ) (b : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (h : ContinuousBlockParameter d)
    (x : (g : G) × Fin (d g * b)) (y : Bool) :
    signLoss (a * continuousBlockScore d b h x) y ∈ Set.Icc (0 : ℝ) 1 := by
  have hscore : |continuousBlockScore d b h x| ≤ 1 := by
    simpa only [continuousBlockScore, addressRotationZ_eq_cos] using Real.abs_cos_le_one
      (continuousBitAngle (finProdFinEquiv.symm x.2).2 (h x.1 (finProdFinEquiv.symm x.2).1).val)
  have hsign : |signValue y| = 1 := by cases y <;> norm_num [signValue]
  have hproduct : |signValue y * (a * continuousBlockScore d b h x)| ≤ 1 := by
    rw [abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg ha]
    simpa using mul_le_mul ha₁ hscore (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hbounds := abs_le.mp hproduct
  unfold signLoss
  exact ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩

/-- A setting in the continuous parameter cube can match any shared sign table. -/
public theorem continuousBlockScore_realizes {G : Type} (d : G → ℕ) {b : ℕ} (hb : 0 < b)
    (h : ((g : G) × Fin (d g * b)) → Bool) :
    ∃ θ : ContinuousBlockParameter d, ∀ x, continuousBlockScore d b θ x = signValue (h x) := by
  let word (g : G) (i : Fin (d g)) : Fin b → Bool :=
    fun k => h ⟨g, finProdFinEquiv (i, k)⟩
  refine ⟨fun g i => ⟨wordKnot (word g i), wordKnot_mem_unitInterval hb (word g i)⟩, ?_⟩
  rintro ⟨g, c⟩
  let k := finProdFinEquiv.symm c
  change addressRotationZ (continuousBitAngle k.2 (wordKnot (word g k.1))) = signValue (h ⟨g, c⟩)
  rw [continuousBitReadout_at_knot hb]
  have hk : finProdFinEquiv (k.1, k.2) = c := by
    change finProdFinEquiv k = c
    exact finProdFinEquiv.apply_symm_apply c
  simp only [word, hk]

/-- Scaling a prediction scales deviations around the fair-label loss of one half. -/
private theorem signLoss_scaled (a t : ℝ) (y : Bool) :
    signLoss (a * t) y = (1 - a) / 2 + a * signLoss t y := by
  unfold signLoss
  ring

/-- Consequently the population minus empirical loss difference scales exactly. -/
private theorem signGap_scaled {X : Type} [Fintype X] {n : ℕ} (hn : 0 < n)
    (p : FinDist (X × Bool)) (s : Fin n → X × Bool) (f : X → ℝ) (a : ℝ) :
    p.expect (fun z => signLoss (a * f z.1) z.2) -
        (∑ i, signLoss (a * f (s i).1) (s i).2) / (n : ℝ) =
      a * (p.expect (fun z => signLoss (f z.1) z.2) -
        (∑ i, signLoss (f (s i).1) (s i).2) / (n : ℝ)) := by
  let c := (1 - a) / 2
  have hp : p.expect (fun z => signLoss (a * f z.1) z.2) =
      c + a * p.expect (fun z => signLoss (f z.1) z.2) := by
    unfold FinDist.expect
    simp_rw [signLoss_scaled, c, mul_add, mul_left_comm (p.prob _) a,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, p.sum_one, one_mul]
  have he : (∑ i, signLoss (a * f (s i).1) (s i).2) =
      (n : ℝ) * c + a * ∑ i, signLoss (f (s i).1) (s i).2 := by
    simp [signLoss_scaled, c, Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]
  rw [hp, he]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- The same input law witnesses the continuous quantum lower bound at every positive
sample size. The dimension in the capacity is multiplied by bits per real coordinate. -/
public theorem exists_continuous_overlap_sharp_law {J G : Type} [Fintype J] [Fintype G]
    (p : FinDist J) (incident : J → G → Prop) (d : G → ℕ) (hd : ∀ g, 0 < d g)
    {b : ℕ} (hb : 0 < b) (hne : ∀ j, ∃ g, incident j g) {a : ℝ} (ha : 0 ≤ a) :
    ∃ w : SupportedAllocation p incident,
      (∀ j, addressMass (allocatedInputLaw w (fun g => d g * b) (fun g => Nat.mul_pos (hd g) hb))
        Prod.fst j = p.prob j) ∧
      ∀ (n : ℕ), 0 < n → ∀ v : SupportedAllocation p incident,
        let q := fairLabelLaw (allocatedInputLaw w (fun g => d g * b) (fun g => Nat.mul_pos (hd g) hb))
        (1 : ℝ) / 20 ≤ q.probEvent
          (fun s : Fin n → (J × ((g : G) × Fin (d g * b))) × Bool =>
            ∃ θ : ContinuousBlockParameter d,
              a * (overlapAllocationValue (fun g => ((d g * b : ℕ) : ℝ) / n) v / 8) ≤
                q.expect (fun z => signLoss (a * continuousBlockScore d b θ z.1.2) z.2) -
                (∑ i, signLoss (a * continuousBlockScore d b θ (s i).1.2) (s i).2) / (n : ℝ)) := by
  let k := fun g => d g * b
  have hk (g : G) : 0 < k g := Nat.mul_pos (hd g) hb
  obtain ⟨w, hmargin, hlower⟩ := exists_overlap_qubit_sharp_law p incident k hk hne
  refine ⟨w, hmargin, fun n hn v => (hlower n hn v).trans ?_⟩
  let q := fairLabelLaw (allocatedInputLaw w k hk)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨θ, hθ⟩ := continuousBlockScore_realizes d hb h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, θ, ?_⟩
    have heq (x : J × ((g : G) × Fin (d g * b))) :
        continuousBlockScore d b θ x.2 =
          quantumSignPredict Prod.snd (fun _ => true) h x := by
      rw [hθ, quantumSignPredict_eq_predict, predict]
      simp [signValue]
    simp_rw [heq]
    rw [signGap_scaled hn]
    exact mul_le_mul_of_nonneg_left hh ha
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => q.nonneg (s i)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity
