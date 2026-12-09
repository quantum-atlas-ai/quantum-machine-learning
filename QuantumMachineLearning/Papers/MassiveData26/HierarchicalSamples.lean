module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationBoundedTrees
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Finite blocks of hierarchical samples

Section C.1 of arXiv:2604.07639v2 draws a fresh situation at each parent
node and uses independently sampled child blocks under that situation.
The product of the time scales is the refresh length. This module derives
the common marginal, same-observable covariance positivity, and the
covariance row sum from that recursive sampling law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open Qatlib.Papers.QRegression21.MainResults (independentSampleLaw_expect_coord_mul)
open scoped BigOperators Classical

/-- A recursive situation law indexed by the list of numbers of children.
The law at a leaf may include its complete ancestral labels in the observed sample. -/
public inductive HierarchicalSamples (A Z : Type) [Fintype A] [Fintype Z] : List ℕ → Type
  | leaf (p : FinDist Z) : HierarchicalSamples A Z []
  | level {d : ℕ} {scales : List ℕ} (p : FinDist A) (child : A → HierarchicalSamples A Z scales) :
      HierarchicalSamples A Z (d :: scales)

noncomputable section
@[expose] public section

namespace HierarchicalSamples

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- The law of one entire refresh block, with each family of children read in order. -/
def blockLaw {scales : List ℕ} : HierarchicalSamples A Z scales → FinDist (Fin scales.prod → Z)
  | .leaf p => observe p (fun z _ => z)
  | @level _ _ _ _ d scales p child => finiteMixtureLaw p fun a =>
      observe (independentSampleLaw (fun _ : Fin d => (child a).blockLaw)) fun record i =>
        record (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- The law of a sample obtained by drawing one label from each level. -/
def marginal {scales : List ℕ} : HierarchicalSamples A Z scales → FinDist Z
  | .leaf p => p
  | .level p child => finiteMixtureLaw p (fun a => (child a).marginal)

/-- Generate a sample with its full situation labels. The schedule updates one register
position at each level. The leaf emits a value paired with the final label register. -/
def observedSituation {B : Type} [Fintype B] {r : ℕ}
    (kernel : Fin r → (Fin r → A) → FinDist A) (leafLaw : (Fin r → A) → FinDist B) :
    (schedule : List (Fin r × ℕ)) → (Fin r → A) →
      HierarchicalSamples A ((Fin r → A) × B) (schedule.map Prod.snd)
  | [], labels => .leaf (observe (leafLaw labels) (fun b => (labels, b)))
  | (slot, _) :: tail, labels => .level (kernel slot labels) fun a =>
      observedSituation kernel leafLaw tail (Function.update labels slot a)

/-- The expectation of a statistic on the chronological block is computed by
first drawing the parent situation, then independently producing the child blocks. -/
theorem block_expect_level {d : ℕ} {scales : List ℕ} (p : FinDist A)
    (child : A → HierarchicalSamples A Z scales) (f : (Fin ((d :: scales).prod) → Z) → ℝ) :
    (level p child : HierarchicalSamples A Z (d :: scales)).blockLaw.expect f =
      p.expect (fun a => (independentSampleLaw (fun _ : Fin d => (child a).blockLaw)).expect
        (fun record => f (fun i => record (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))) := by
  simp only [blockLaw, finiteMixtureLaw_expect, observe_expect]

/-- Every position of the actual recursive block has the declared marginal. -/
theorem block_expect_coord {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (i : Fin scales.prod) (f : Z → ℝ) :
    H.blockLaw.expect (fun w => f (w i)) = H.marginal.expect f := by
  induction H with
  | leaf p => rw [blockLaw, marginal, observe_expect]
  | @level d scales p child ih =>
    rw [block_expect_level, marginal, finiteMixtureLaw_expect]
    congr 1
    funext a
    let pos := (finProdFinEquiv (m := d) (n := scales.prod)).symm i
    change ((independentSampleLaw (fun _ : Fin d => (child a).blockLaw)).expect
      (fun record => f (record pos.1 pos.2))) = _
    exact (independentSampleLaw_expect_coord _ pos.1 (fun w : Fin scales.prod → Z => f (w pos.2))).trans (ih a pos.2)

/-- In a fixed situation, two leaf payoffs use the same child record when their child
indices agree, and otherwise factor through the two independent child marginals. -/
theorem block_expect_pair_level {d : ℕ} {scales : List ℕ} (p : FinDist A)
    (child : A → HierarchicalSamples A Z scales) (i j : Fin d × Fin scales.prod) (f g : Z → ℝ) :
    (level p child : HierarchicalSamples A Z (d :: scales)).blockLaw.expect
        (fun w => f (w (finProdFinEquiv i)) * g (w (finProdFinEquiv j))) =
      p.expect (fun a => if i.1 = j.1 then
        (child a).blockLaw.expect (fun w => f (w i.2) * g (w j.2))
        else (child a).marginal.expect f * (child a).marginal.expect g) := by
  rw [block_expect_level]
  congr 1
  funext a
  let e : Fin d × Fin scales.prod ≃ Fin ((d :: scales).prod) := finProdFinEquiv
  change (independentSampleLaw (fun _ : Fin d => (child a).blockLaw)).expect
    (fun record => f (record (e.symm (e i)).1 (e.symm (e i)).2) *
      g (record (e.symm (e j)).1 (e.symm (e j)).2)) = _
  simp only [e.symm_apply_apply]
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h, ← h]
    exact independentSampleLaw_expect_coord _ i.1 (fun w : Fin scales.prod → Z => f (w i.2) * g (w j.2))
  · rw [ite_eq_right h, ← block_expect_coord (child a) i.2 f, ← block_expect_coord (child a) j.2 g]
    exact independentSampleLaw_expect_coord_mul _ h (fun w : Fin scales.prod → Z => f (w i.2)) (fun w => g (w j.2))

/-- The covariance between two positions for one real statistic, using the common marginal. -/
def blockCovariance {scales : List ℕ} (H : HierarchicalSamples A Z scales) (f : Z → ℝ)
    (i j : Fin scales.prod) : ℝ :=
  H.blockLaw.expect (fun w => f (w i) * f (w j)) - (H.marginal.expect f) ^ 2

/-- In one situation law, the block covariance is the shared mean variance plus
the mean child covariance when the two observations remain in the same child. -/
theorem block_covariance_level {d : ℕ} {scales : List ℕ} (p : FinDist A)
    (child : A → HierarchicalSamples A Z scales) (f : Z → ℝ) (i j : Fin d × Fin scales.prod) :
    (level p child : HierarchicalSamples A Z (d :: scales)).blockCovariance f
        (finProdFinEquiv i) (finProdFinEquiv j) =
      (if i.1 = j.1 then p.expect (fun a => (child a).blockCovariance f i.2 j.2) else 0) +
        p.variance (fun a => (child a).marginal.expect f) := by
  let H : HierarchicalSamples A Z (d :: scales) := .level p child
  change H.blockLaw.expect (fun w => f (w (finProdFinEquiv i)) * f (w (finProdFinEquiv j))) -
    (H.marginal.expect f) ^ 2 = _
  rw [block_expect_pair_level p child i j f f, FinDist.variance_eq_expect_sq_sub]
  simp only [H, marginal, finiteMixtureLaw_expect]
  by_cases h : i.1 = j.1
  · simp only [h, ite_true, blockCovariance, FinDist.expect, mul_sub, Finset.sum_sub_distrib]
    ring
  · simp only [h, ite_false, zero_add, sq]

/-- Two observations of the same statistic in the hierarchical block have nonnegative covariance. -/
theorem block_covariance_nonneg {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (f : Z → ℝ) (i j : Fin scales.prod) : 0 ≤ H.blockCovariance f i j := by
  induction H with
  | leaf p =>
    rw [blockCovariance, blockLaw, observe_expect, marginal]
    simpa only [sq, FinDist.variance_eq_expect_sq_sub] using
      (show 0 ≤ p.variance f from
        Finset.sum_nonneg fun z _ => mul_nonneg (p.nonneg z) (sq_nonneg _))
  | @level d scales p child ih =>
    obtain ⟨i', rfl⟩ := (finProdFinEquiv (m := d) (n := scales.prod)).surjective i
    obtain ⟨j', rfl⟩ := (finProdFinEquiv (m := d) (n := scales.prod)).surjective j
    have hconditional : 0 ≤ (if i'.1 = j'.1 then
        p.expect (fun a => (child a).blockCovariance f i'.2 j'.2) else 0) := by
      split_ifs
      · exact Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (ih a i'.2 j'.2)
      · exact le_rfl
    calc
      0 ≤ _ + _ := add_nonneg hconditional
        (show 0 ≤ p.variance (fun a => (child a).marginal.expect f) from
          Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _))
      _ = _ := (block_covariance_level p child f i' j').symm

/-- The total covariance of a row is independent of the distinguished sample's
position in its refresh block. -/
theorem block_covariance_row_constant {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (f : Z → ℝ) (i j : Fin scales.prod) :
    (∑ t, H.blockCovariance f i t) = ∑ t, H.blockCovariance f j t := by
  induction H with
  | leaf p =>
    have he : i = j := @Subsingleton.elim (Fin 1) _ i j
    rw [he]
  | @level d scales p child ih =>
    let P : HierarchicalSamples A Z (d :: scales) := .level p child
    let e : Fin d × Fin scales.prod ≃ Fin ((d :: scales).prod) := finProdFinEquiv
    obtain ⟨i', rfl⟩ := e.surjective i
    obtain ⟨j', rfl⟩ := e.surjective j
    let v := p.variance (fun a => (child a).marginal.expect f)
    have row (s : Fin d × Fin scales.prod) :
        (∑ t, P.blockCovariance f (e s) t) =
          (∑ r, p.expect (fun a => (child a).blockCovariance f s.2 r)) + (d * scales.prod : ℕ) • v := by
      calc
        _ = ∑ t : Fin d × Fin scales.prod, P.blockCovariance f (e s) (e t) :=
          (e.sum_comp _).symm
        _ = _ := by
          change (∑ t : Fin d × Fin scales.prod,
            (level p child : HierarchicalSamples A Z (d :: scales)).blockCovariance f
              (finProdFinEquiv s) (finProdFinEquiv t)) = _
          simp_rw [block_covariance_level (d := d) p child f]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, Fintype.sum_prod_type]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          simp
    change (∑ t, P.blockCovariance f (e i') t) = ∑ t, P.blockCovariance f (e j') t
    rw [row, row]
    congr 1
    simp only [FinDist.expect]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun r a => p.prob a * (child a).blockCovariance f j'.2 r)]
    simp_rw [← Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => congrArg (p.prob a * ·) (ih a i'.2 j'.2)

end HierarchicalSamples

end

end
end QuantumMachineLearning.Papers.MassiveData26
