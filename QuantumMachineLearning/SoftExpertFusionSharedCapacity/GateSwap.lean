module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.AffineGap
public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.SaturationLower
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Swapping two strict soft weights on fixed addressed experts

The anchor and the union of rare addresses each have probability one half.
Both experiments use the same two experts, input law, label word and shared
parameter settings. The empirical optimizer is a single sign choice at
each address.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The anchor has probability one half, and the d addresses share the other half. -/
@[expose] public noncomputable def swapLaw (d : ℕ) (hd : 0 < d) : FinDist (Option (Fin d)) where
  prob x := match x with | none => 1/2 | some _ => 1/(2*d)
  nonneg x := by cases x <;> positivity
  sum_one := by
    rw [Fintype.sum_option]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hx : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring

/-- The first argument is used on the disagreement region. -/
@[expose] public def swappedGate {d : ℕ} (onA onB : ℝ) : Option (Fin d) → ℝ
  | none => onB
  | some _ => onA

/-- Swapping the gates preserves every population test function of the gate alone. -/
public theorem gate_law_eq {d : ℕ} (hd : 0 < d) (u v : ℝ) (φ : ℝ → ℝ) :
    (swapLaw d hd).expect (fun x => φ (swappedGate u v x)) =
    (swapLaw d hd).expect (fun x => φ (swappedGate v u x)) := by
  unfold FinDist.expect
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [swappedGate, swapLaw, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- One shared sign per address, read directly by the first expert. -/
@[expose] public def addressedFirst {d : ℕ} (s : Option (Fin d) → Bool) (x : Option (Fin d)) : ℝ :=
  signValue (s x)

/-- The same global parameter settings, read with opposite orientation at the rare addresses. -/
@[expose] public def addressedSecond {d : ℕ} (s : Option (Fin d) → Bool) : Option (Fin d) → ℝ
  | none => signValue (s none)
  | some j => -signValue (s (some j))

/-- The fused score on the disagreement region has amplitude 2w-1, while the anchor stays at one. -/
public theorem addressed_fusion {d : ℕ} (u v : ℝ) (s : Option (Fin d) → Bool) (x : Option (Fin d)) :
    fused (swappedGate u v) addressedFirst addressedSecond s x =
      (match x with | none => 1 | some _ => 2*u-1) * signValue (s x) := by
  cases x <;> simp [fused,swappedGate,addressedFirst,addressedSecond] <;> ring

/-- A signed count at each address uses all the labels on exactly that address. -/
@[expose] public noncomputable def cellCount {A : Type} [DecidableEq A] {n : ℕ}
    (s : Fin n → A × Bool) (a : A) : ℝ :=
  signedCount id (fun _ => true) (fun i => (s i).1) (fun i => (s i).2) a

/-- Real population risk minus empirical affine loss is the sum of the signed cell gains. -/
private theorem weighted_gain {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (hn : 0 < n)
    (a : A → ℝ) (s : Fin n → A × Bool) (t : A → Bool) :
    1/2 - (∑ i, signLoss (a (s i).1 * signValue (t (s i).1)) (s i).2) / (n:ℝ) =
     (∑ j, signValue (t j) * (a j * cellCount s j)) / (2*n) := by
  have regroup : (∑ i, signValue (s i).2 * (a (s i).1 * signValue (t (s i).1))) =
      ∑ j, signValue (t j) * (a j * cellCount s j) := by
    simp only [cellCount, signedCount, id_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq]
    cases t (s i).1 <;> cases (s i).2 <;> simp [signValue]
  simp only [signLoss, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,regroup]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- The true worst gap over all joint sign settings is the addressed occupancy formula. -/
public theorem weighted_gain_attained {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (hn : 0 < n)
    (a : A → ℝ) (ha : ∀ j, 0 ≤ a j) (s : Fin n → A × Bool) :
    sSup (Set.range fun t : A → Bool =>
       1/2 - (∑ i, signLoss (a (s i).1 * signValue (t (s i).1)) (s i).2)/(n:ℝ)) =
      (∑ j, a j * |cellCount s j|)/(2*n) := by
  classical
  let count j := a j * cellCount s j
  have h (j : A) : |count j| = a j * |cellCount s j| := by
    simp [count,abs_mul,abs_of_nonneg (ha j)]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨empiricalOptimizer count, ?_⟩
    change 1/2 - (∑ i, signLoss (a (s i).1 * signValue (empiricalOptimizer count (s i).1)) (s i).2) / (n:ℝ) = _
    rw [weighted_gain hn a s (empiricalOptimizer count)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (optimizer_mul_eq_abs count j).trans (h j)
  · rintro _ ⟨t,rfl⟩
    change 1/2 - (∑ i, signLoss (a (s i).1 * signValue (t (s i).1)) (s i).2) / (n:ℝ) ≤ _
    rw [weighted_gain hn a s t]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun j _ => (signValue_mul_le_abs (t j) (count j)).trans_eq (h j)

/-- The actual two-expert soft construction realizes the occupancy formula on each training record. -/
public theorem swapped_empirical_gap {d n : ℕ} (hn : 0 < n) (u v : ℝ) (hu : 0 ≤ 2*u-1)
    (s : Fin n → Option (Fin d) × Bool) :
    sSup (Set.range fun t : Option (Fin d) → Bool =>
      1/2 - (∑ i, signLoss
        (fused (swappedGate u v) addressedFirst addressedSecond t (s i).1) (s i).2)/(n:ℝ)) =
      (|cellCount s none| + (2*u-1)*∑ j : Fin d, |cellCount s (some j)|)/(2*n) := by
  let amp : Option (Fin d) → ℝ := fun x => match x with | none => 1 | some _ => 2*u-1
  have h (t : Option (Fin d) → Bool) (x : Option (Fin d)) :
      fused (swappedGate u v) addressedFirst addressedSecond t x = amp x * signValue (t x) :=
    addressed_fusion u v t x
  simp_rw [h]
  rw [weighted_gain_attained hn amp (by intro j; cases j <;> simp [amp,hu]),
    Fintype.sum_option, Finset.mul_sum]
  simp [amp]

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
