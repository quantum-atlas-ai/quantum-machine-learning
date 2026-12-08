module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwap
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.FiniteAffineLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saturation of the actual signed occupancy on each soft-fusion address

The sparse upper bound uses integrality of the count, and the dense upper
bound uses its exact second moment. The addressed fair-label lower bound is
taken from the hard-routing parent on the same probability space.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- An integer signed count has magnitude at most its own square. -/
private theorem cell_abs_le_sq {A : Type} [DecidableEq A] {n : ℕ}
    (s : Fin n → A × Bool) (a : A) : |cellCount s a| ≤ (cellCount s a)^2 := by
  let m : ℤ := ∑ i, if (s i).1 = a then (if (s i).2 then (1:ℤ) else -1) else 0
  have h : (m : ℝ) = cellCount s a := by
    simp only [m, cellCount, signedCount, id_eq, signValue, ite_true, mul_one, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (s i).1 = a <;> by_cases hy : (s i).2 = true <;> simp [hi,hy]
  rw [← h]
  by_cases hz : m = 0
  · simp [hz]
  · have hm : 1 ≤ m ∨ m ≤ -1 := by omega
    rcases hm with hm | hm
    · have hr : (1:ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0:ℝ) ≤ m by linarith)]
    · have hr : (m:ℝ) ≤ -1 := by exact_mod_cast hm
      rw [abs_of_nonpos (by linarith : (m:ℝ) ≤ 0)]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ -m-1 by linarith) (show (0:ℝ) ≤ -m by linarith)]

/-- Both ranges of the expected absolute signed count use the same finite input law. -/
public theorem cell_mean_profile {A : Type} [Fintype A] [DecidableEq A] (p : FinDist A)
    (a : A) (n : ℕ) :
    let μ := (n:ℝ)*p.prob a
    let m := recordMean (fairLabelLaw p) (fun s : Fin n → A × Bool => |cellCount s a|)
    min μ (Real.sqrt μ)/2 ≤ m ∧ m ≤ min μ (Real.sqrt μ) := by
  classical
  let q := fairLabelLaw p
  let Z (s : Fin n → A × Bool) := cellCount s a
  have ha : addressMass p id a = p.prob a := by simp [addressMass]
  have hm := (signedCount_second_and_fourth p id (fun _ => true) a n).1
  rw [ha] at hm
  change recordMean q (fun s => (Z s)^2) = (n:ℝ)*p.prob a at hm
  refine ⟨?_, le_min ?_ ?_⟩
  · simpa only [ha,cellCount] using signedCount_absMean_lower p id (fun _ => true) a n
  · exact (record_mono q fun s => cell_abs_le_sq s a).trans_eq hm
  · have hcs : (recordMean q fun s => |Z s|)^2 ≤ recordMean q fun s => (Z s)^2 := by
      unfold recordMean
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := (Finset.univ : Finset (Fin n → A × Bool)))
        (f := fun s => q.probOf s) (g := fun s => q.probOf s * (Z s)^2)
        (r := fun s => q.probOf s * |Z s|)
      have hp (s : Fin n → A × Bool) : 0 ≤ q.probOf s := Finset.prod_nonneg fun j _ => q.nonneg _
      have h' := h (fun s _ => hp s) (fun s _ => mul_nonneg (hp s) (sq_nonneg _))
        (fun s _ => by rw [mul_pow,sq_abs]; ring_nf; exact le_rfl)
      simpa only [q.sum_probOf, one_mul] using h'
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (p.nonneg _))]
    exact hcs.trans_eq hm

/-- The exact attainable empirical gap for the fixed soft gate on each labelled record. -/
@[expose] public noncomputable def swapGap {d n : ℕ} (u v : ℝ) (s : Fin n → Option (Fin d) × Bool) : ℝ :=
  sSup (Set.range fun t : Option (Fin d) → Bool =>
    1/2 - (∑ i, signLoss (fused (swappedGate u v) addressedFirst addressedSecond t (s i).1) (s i).2)/(n:ℝ))

/-- A single closed profile covers rare and common addresses at the same input law and same N. -/
public theorem swap_expected_profile {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (u v : ℝ) (hu : 0 ≤ 2*u-1) :
    let h (p : ℝ) := min ((n:ℝ)*p) (Real.sqrt ((n:ℝ)*p))
    let T := (h (1/2) + (2*u-1)*d*h (1/(2*d))) / (2*n)
    let D := recordMean (fairLabelLaw (swapLaw d hd)) (swapGap (n:=n) u v)
    T/2 ≤ D ∧ D ≤ T := by
  classical
  let q := fairLabelLaw (swapLaw d hd)
  let M (j : Option (Fin d)) := recordMean q (fun s : Fin n → Option (Fin d) × Bool => |cellCount s j|)
  let h (p : ℝ) := min ((n:ℝ)*p) (Real.sqrt ((n:ℝ)*p))
  have H (j : Option (Fin d)) : h ((swapLaw d hd).prob j)/2 ≤ M j ∧ M j ≤ h ((swapLaw d hd).prob j) :=
    cell_mean_profile (swapLaw d hd) j n
  have hb : h (1/2)/2 ≤ M none ∧ M none ≤ h (1/2) := H none
  have ha (j : Fin d) : h (1/(2*d))/2 ≤ M (some j) ∧ M (some j) ≤ h (1/(2*d)) := H (some j)
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun j _ => (ha j).1
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun j _ => (ha j).2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlo hhi
  have hmean : recordMean q (swapGap (n:=n) u v) =
      (M none + (2*u-1)*(∑ j : Fin d, M (some j)))/(2*n) := by
    have hrow (s : Fin n → Option (Fin d) × Bool) := swapped_empirical_gap hn u v hu s
    have funEq : swapGap (n:=n) u v = fun s =>
        (|cellCount s none| + (2*u-1)*∑ j : Fin d, |cellCount s (some j)|)/(2*n) :=
      funext hrow
    rw [funEq]
    unfold recordMean
    simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    congr 1
    congr 1
    unfold M recordMean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    ring
  dsimp only
  change _ ≤ recordMean q (swapGap (n:=n) u v) ∧ recordMean q (swapGap (n:=n) u v) ≤ _
  rw [hmean]
  change (h (1/2) + _ * _ * h _)/(2*n)/2 ≤ _ ∧ _ ≤ (h (1/2) + _ * _ * h _)/(2*n)
  have hl := mul_le_mul_of_nonneg_left hlo hu
  have hh := mul_le_mul_of_nonneg_left hhi hu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hl,hb.1]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hh,hb.2]

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
