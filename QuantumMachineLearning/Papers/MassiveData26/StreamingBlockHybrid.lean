module

public import QuantumMachineLearning.Papers.MassiveData26.StreamingBlockRestrictions
public import Mathlib.Algebra.Order.Floor.Div

/-!

# Independent blocks with a common hidden label

Change one block at a time in an independent product. After fixing the exterior
blocks and the random tape, the change in acceptance is bounded by the actual
same-width, single-block program. Summing the changes gives E.36 for the
prefix of a stream of repeated blocks.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist independentSampleLaw)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace StreamingBranchingProgram

variable {X : Type} [Fintype X] {τ M S : ℕ}

private theorem expect_sub_finite {Y : Type} [Fintype Y] (p : FinDist Y) (f g : Y → ℝ) :
    p.expect (fun y => f y - g y) = p.expect f - p.expect g := by
  simp only [FinDist.expect, mul_sub, Finset.sum_sub_distrib]

private theorem expect_mono_finite {Y : Type} [Fintype Y] (p : FinDist Y) (f g : Y → ℝ)
    (h : ∀ y, f y ≤ g y) : p.expect f ≤ p.expect g :=
  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (p.nonneg y))

private theorem expect_comm_finite {Y Z : Type} [Fintype Y] [Fintype Z]
    (p : FinDist Y) (q : FinDist Z) (f : Y → Z → ℝ) :
    p.expect (fun y => q.expect (f y)) = q.expect (fun z => p.expect (fun y => f y z)) := by
  simp only [FinDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ac_rfl))

/-- Condition an independent product expectation on all coordinates except the selected one. -/
theorem independent_expect_insertNth {Z : Type} [Fintype Z] [DecidableEq Z] {n : ℕ}
    (marginal : Fin (n + 1) → FinDist Z) (i : Fin (n + 1)) (f : (Fin (n + 1) → Z) → ℝ) :
    (independentSampleLaw marginal).expect f =
      (independentSampleLaw (fun j => marginal (i.succAbove j))).expect (fun exterior =>
        (marginal i).expect (fun block => f (Fin.insertNth (α := fun _ => Z) i block exterior))) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => Z) i
  unfold FinDist.expect
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro exterior _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro block _
  change ((∏ j, (marginal j).prob (Fin.insertNth (α := fun _ => Z) i block exterior j)) * f (Fin.insertNth (α := fun _ => Z) i block exterior)) =
    (∏ j, (marginal (i.succAbove j)).prob (exterior j)) *
      ((marginal i).prob block * f (Fin.insertNth (α := fun _ => Z) i block exterior))
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ac_rfl

/-- The accuracy on a single block whose hidden class is sampled uniformly. -/
def balancedBlockAccuracy (p : Bool → FinDist (Fin τ → X)) (learner : StreamingBranchingProgram X τ S) : ℝ :=
  ((p false).expect (fun z => if learner.predict z = false then 1 else 0) +
   (p true).expect (fun z => if learner.predict z = true then 1 else 0)) / 2

/-- A single block bounds every deterministic branching program of width `S`. -/
def BlockHardness (p : Bool → FinDist (Fin τ → X)) (S : ℕ) (δ : ℝ) : Prop :=
  ∀ learner : StreamingBranchingProgram X τ S, balancedBlockAccuracy p learner ≤ 1 / 2 + δ

/-- Acceptance probability under an arbitrary finite input law. -/
def acceptance {Y : Type} [Fintype Y] (p : FinDist Y) (predict : Y → Bool) : ℝ :=
  p.expect (fun z => if predict z = true then 1 else 0)

private theorem accept_false {Y : Type} [Fintype Y] (p : FinDist Y) (predict : Y → Bool) :
    p.expect (fun z => if predict z = false then 1 else 0) = 1 - acceptance p predict := by
  have hpoint (z : Y) : (if predict z = false then (1 : ℝ) else 0) =
      1 - (if predict z = true then 1 else 0) := by
    cases predict z <;> norm_num
  simp only [hpoint, expect_sub_finite, FinDist.expect_const, acceptance]

private theorem blockAcceptanceGap_le (p : Bool → FinDist (Fin τ → X)) (δ : ℝ)
    (hard : BlockHardness p S δ) (learner : StreamingBranchingProgram X τ S) :
    acceptance (p true) learner.predict - acceptance (p false) learner.predict ≤ 2 * δ := by
  have h := hard learner
  simp only [balancedBlockAccuracy, accept_false] at h
  change (1 - acceptance (p false) learner.predict + acceptance (p true) learner.predict) / 2 ≤
    1 / 2 + δ at h
  linarith only [h]

/-- The first `k` blocks come from the true class and the rest from the false class. -/
def hybridBlocks (p : Bool → FinDist (Fin τ → X)) (r k : ℕ) : FinDist (Fin r → Fin τ → X) :=
  independentSampleLaw (fun i : Fin r => p (decide (i.val < k)))

/-- One hybrid step is the average gap of bona fide width-preserving restrictions. -/
theorem hybrid_adjacent_le {r k : ℕ} (p : Bool → FinDist (Fin τ → X)) (δ : ℝ)
    (hard : BlockHardness p S δ) (learner : StreamingBranchingProgram X (r * τ) S) (hk : k < r) :
    acceptance (hybridBlocks p r (k + 1)) (fun z => learner.predict (concatenateBlocks z)) -
    acceptance (hybridBlocks p r k) (fun z => learner.predict (concatenateBlocks z)) ≤ 2 * δ := by
  cases r with
  | zero => omega
  | succ n =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    let f (z : Fin (n + 1) → Fin τ → X) := if learner.predict (concatenateBlocks z) = true then (1 : ℝ) else 0
    let q : FinDist (Fin n → Fin τ → X) :=
      independentSampleLaw fun j => p (decide ((i.succAbove j).val < k))
    have hrest (j : Fin n) : p (decide ((i.succAbove j).val < k + 1)) =
        p (decide ((i.succAbove j).val < k)) := by
      apply congrArg p
      rw [decide_eq_decide]
      have hn : (i.succAbove j).val ≠ k := fun h => (Fin.succAbove_ne i j) (Fin.ext h)
      omega
    have hprev : (hybridBlocks p (n + 1) k).expect f = q.expect (fun z =>
        acceptance (p false) (learner.restrictBlock i z).predict) := by
      rw [hybridBlocks, independent_expect_insertNth _ i f]
      simp only [i, lt_self_iff_false, decide_false]
      apply congrArg q.expect
      funext z
      unfold acceptance
      apply congrArg (p false).expect
      funext block
      unfold f
      rw [restrictBlock_predict]
    have hnext : (hybridBlocks p (n + 1) (k + 1)).expect f = q.expect (fun z =>
        acceptance (p true) (learner.restrictBlock i z).predict) := by
      rw [hybridBlocks, independent_expect_insertNth _ i f]
      simp only [hrest, Nat.lt_succ_self, i, decide_true]
      apply congrArg q.expect
      funext z
      unfold acceptance
      apply congrArg (p true).expect
      funext block
      unfold f
      rw [restrictBlock_predict]
    change (hybridBlocks p (n + 1) (k + 1)).expect f - (hybridBlocks p (n + 1) k).expect f ≤ _
    rw [hprev, hnext, ← expect_sub_finite, ← FinDist.expect_const q (2 * δ)]
    apply expect_mono_finite
    intro rest
    exact blockAcceptanceGap_le p δ hard (learner.restrictBlock i rest)

/-- Telescope the successive same-width comparisons across all blocks. -/
theorem hybrid_total_le {r : ℕ} (p : Bool → FinDist (Fin τ → X)) (δ : ℝ)
    (hard : BlockHardness p S δ) (learner : StreamingBranchingProgram X (r * τ) S) :
    acceptance (hybridBlocks p r r) (fun z => learner.predict (concatenateBlocks z)) -
    acceptance (hybridBlocks p r 0) (fun z => learner.predict (concatenateBlocks z)) ≤ 2 * δ * r := by
  let a (k : ℕ) := acceptance (hybridBlocks p r k) (fun z => learner.predict (concatenateBlocks z))
  have h (k : ℕ) (hk : k ≤ r) : a k - a 0 ≤ 2 * δ * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : a (k + 1) - a k ≤ 2 * δ :=
        hybrid_adjacent_le p δ hard learner (by omega)
      push_cast
      linarith only [ih (by omega), hstep]
  exact h r le_rfl

/-- The number of independent blocks needed to cover the requested sample count. -/
def blockCount (M τ : ℕ) : ℕ := M ⌈/⌉ τ

/-- The complete blocks cover the requested prefix. -/
theorem le_blockCount_mul (M : ℕ) (hτ : 0 < τ) : M ≤ blockCount M τ * τ := by
  rw [mul_comm]
  exact (ceilDiv_le_iff_le_mul hτ).mp le_rfl

/-- Draw a fair hidden class once, sample independent blocks from that class,
concatenate them, and return the requested prefix together with its class. -/
def iidBlockPrefixLaw (p : Bool → FinDist (Fin τ → X)) (M : ℕ) (hτ : 0 < τ) :
    FinDist (Bool × (Fin M → X)) :=
  let r := blockCount M τ
  observe (conditionalPairLaw (uniformLaw Bool) (fun γ =>
    independentSampleLaw (fun _ : Fin r => p γ))) (fun z =>
      (z.1, fun i => concatenateBlocks z.2 (Fin.castLE (le_blockCount_mul M hτ) i)))

private theorem uniform_bool_expect (f : Bool → ℝ) :
    (uniformLaw Bool).expect f = (f false + f true) / 2 := by
  simp [FinDist.expect, uniformLaw]
  ring

/-- The full hybrid bound for a learner reading any prefix and using an
independent finite random tape. -/
theorem iidBlockPrefix_success_le {Seed : Type} [Fintype Seed]
    (p : Bool → FinDist (Fin τ → X)) (hτ : 0 < τ) (δ : ℝ) (hard : BlockHardness p S δ)
    (learner : RandomizedStreamingProgram X M S Seed) :
    learner.success (iidBlockPrefixLaw p M hτ) ≤ 1 / 2 + (blockCount M τ : ℝ) * δ := by
  let r := blockCount M τ
  simp only [RandomizedStreamingProgram.success, iidBlockPrefixLaw, observe_expect]
  rw [expect_comm_finite]
  rw [← FinDist.expect_const learner.seedLaw (1 / 2 + (r : ℝ) * δ)]
  apply expect_mono_finite
  intro seed
  rw [conditionalPairLaw_expect, uniform_bool_expect]
  let padded := (learner.program seed).ignoreTail (le_blockCount_mul M hτ)
  let predict (z : Fin r → Fin τ → X) := padded.predict (concatenateBlocks z)
  have hf : hybridBlocks p r 0 = independentSampleLaw (fun _ : Fin r => p false) := by
    simp [hybridBlocks]
  have ht : hybridBlocks p r r = independentSampleLaw (fun _ : Fin r => p true) := by
    simp [hybridBlocks]
  have htotal := hybrid_total_le p δ hard padded
  change acceptance (hybridBlocks p r r) predict - acceptance (hybridBlocks p r 0) predict ≤
    2 * δ * r at htotal
  rw [hf, ht] at htotal
  have hacc :
      ((independentSampleLaw (fun _ : Fin r => p false)).expect
          (fun z => if predict z = false then 1 else 0) +
       (independentSampleLaw (fun _ : Fin r => p true)).expect
          (fun z => if predict z = true then 1 else 0)) / 2 ≤ 1 / 2 + (r : ℝ) * δ := by
    rw [accept_false]
    change (1 - acceptance (independentSampleLaw (fun _ : Fin r => p false)) predict +
      acceptance (independentSampleLaw (fun _ : Fin r => p true)) predict) / 2 ≤ 1 / 2 + (r : ℝ) * δ
    linarith only [htotal]
  simpa only [predict, padded, ignoreTail_predict] using! hacc

/-- E.36. Success of at least two thirds on a stream prefix forces the sample
count to exceed the explicit one-block-advantage threshold. -/
theorem lemmaE36 {Seed : Type} [Fintype Seed]
    (p : Bool → FinDist (Fin τ → X)) (hτ : 0 < τ) (δ : ℝ) (hδ : 0 < δ)
    (hard : BlockHardness p S δ) (learner : RandomizedStreamingProgram X M S Seed)
    (hgood : 2 / 3 ≤ learner.success (iidBlockPrefixLaw p M hτ)) :
    (1 / (6 * δ) - 1) * (τ : ℝ) ≤ (M : ℝ) := by
  have hbound := hgood.trans (iidBlockPrefix_success_le p hτ δ hard learner)
  have hcount : 1 / (6 * δ) ≤ (blockCount M τ : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 6 * δ)).mpr
    linarith only [hbound]
  have hcount_le : blockCount M τ ≤ M / τ + 1 := by
    apply (ceilDiv_le_iff_le_mul hτ).mpr
    have hmod : M % τ < τ := Nat.mod_lt M hτ
    have heq := Nat.div_add_mod M τ
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcount_le' : (blockCount M τ : ℝ) ≤ (M : ℝ) / τ + 1 := by
    have hfloor : (↑(M / τ) : ℝ) ≤ (M : ℝ) / τ := by
      apply (le_div_iff₀ (by exact_mod_cast hτ)).2
      exact_mod_cast Nat.div_mul_le_self M τ
    have hcast : (blockCount M τ : ℝ) ≤ (↑(M / τ) : ℝ) + 1 := by exact_mod_cast hcount_le
    linarith only [hcast, hfloor]
  apply (le_div_iff₀ (by exact_mod_cast hτ)).mp
  linarith only [hcount, hcount_le']

end StreamingBranchingProgram
end
end
end QuantumMachineLearning.Papers.MassiveData26
