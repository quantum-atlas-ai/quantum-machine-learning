module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalDrift
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion

/-!
# Conditioning a finite record on an observation

The finite posterior normalizes the actual observation fiber, with the
unconditional law as a fallback on missing observations. The tower law and
the contraction of the expected maximum drift give the passage from (72)
to (71) of arXiv:2604.07639v2 when the corresponding conditional means
factor through the observed reference sample.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_mass observe_expect)
open Qatlib.Papers.QRegression21.MainResults.FinDist (expect_sub)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The distribution on the original record conditioned on an observed value.
The fallback law is used only for observations of mass zero. -/
def observationFiberLaw {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (read : X → Y) (y : Y) : FinDist X :=
  if h : (observe p read).prob y = 0 then p else
    { prob := fun x => if read x = y then p.prob x / (observe p read).prob y else 0
      nonneg := fun x => by
        split_ifs
        · exact div_nonneg (p.nonneg _) ((observe p read).nonneg _)
        · exact le_rfl
      sum_one := by
        calc
          _ = (∑ x, if read x = y then p.prob x else 0) / (observe p read).prob y := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = 1 := by rw [← observe_mass, div_self h] }

/-- An observation mass times the posterior record mass equals the joint mass,
including when the observation is impossible. -/
theorem observation_fiber_weighted_prob {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (read : X → Y) (y : Y) (x : X) :
    (observe p read).prob y * (observationFiberLaw p read y).prob x =
      if read x = y then p.prob x else 0 := by
  by_cases hm : (observe p read).prob y = 0
  · by_cases hy : read x = y
    · have hle : (if read x = y then p.prob x else 0) ≤ (observe p read).prob y := by
        rw [observe_mass]
        exact Finset.single_le_sum (f := fun w => if read w = y then p.prob w else 0)
          (fun w _ => by
            by_cases h : read w = y
            · rw [ite_eq_left h]; exact p.nonneg w
            · rw [ite_eq_right h]) (Finset.mem_univ x)
      rw [ite_eq_left hy, hm] at hle
      simp only [hm, zero_mul, hy, ite_true]
      exact (le_antisymm hle (p.nonneg x)).symm
    · simp [hm, hy]
  · unfold observationFiberLaw
    rw [dite_eq_right hm]
    change (observe p read).prob y * (if read x = y then p.prob x / (observe p read).prob y else 0) = _
    split_ifs <;> simp [mul_div_cancel₀, hm]

/-- Conditioning and then mixing with the exact observation masses restores the original record law. -/
theorem observation_fiber_mixture {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (read : X → Y) :
    finiteMixtureLaw (observe p read) (observationFiberLaw p read) = p := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro x
  rw [finiteMixtureLaw_prob]
  simp_rw [observation_fiber_weighted_prob]
  simp

/-- A readout from the observation posteriors averages to its unconditional readout law. -/
theorem observation_fiber_readout_mixture {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    (p : FinDist X) (read : X → Y) (f : X → T) :
    finiteMixtureLaw (observe p read) (fun y => observe (observationFiberLaw p read y) f) = observe p f := by
  rw [← observe_finiteMixtureLaw, observation_fiber_mixture]

/-- On a positive-probability observation, its posterior expectation is its
joint payoff divided by the observation mass. -/
theorem observation_fiber_expect {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (read : X → Y) (y : Y) (f : X → ℝ) (hy : (observe p read).prob y ≠ 0) :
    (observationFiberLaw p read y).expect f =
      p.expect (fun x => (if read x = y then (1 : ℝ) else 0) * f x) / (observe p read).prob y := by
  unfold FinDist.expect
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  unfold observationFiberLaw
  rw [dite_eq_right hy]
  change (if read x = y then p.prob x / (observe p read).prob y else 0) * f x = _
  by_cases h : read x = y <;> simp [h, div_mul_eq_mul_div]

namespace HierarchicalSamples

variable {A Z : Type} [Fintype A] [Fintype Z]


/-- Multiplicative tests on the leaves factor into tests on child blocks once
the shared situation is fixed. The product uses the actual chronological reading. -/
theorem block_expect_payoff_product {d : ℕ} {scales : List ℕ} (p : FinDist A)
    (child : A → HierarchicalSamples A Z scales) (f : Fin ((d :: scales).prod) → Z → ℝ) :
    (level p child : HierarchicalSamples A Z (d :: scales)).blockLaw.expect
        (fun w => ∏ i, f i (w i)) =
      p.expect (fun a => ∏ j : Fin d, (child a).blockLaw.expect
        (fun w => ∏ k : Fin scales.prod, f (finProdFinEquiv (j, k)) (w k))) := by
  rw [block_expect_level]
  congr 1
  funext a
  let e : Fin d × Fin scales.prod ≃ Fin ((d :: scales).prod) := finProdFinEquiv
  change (independentSampleLaw (fun _ : Fin d => (child a).blockLaw)).expect
    (fun rec => ∏ i, f i (rec (e.symm i).1 (e.symm i).2)) = _
  have hprod (rec : Fin d → Fin scales.prod → Z) :
      (∏ i, f i (rec (e.symm i).1 (e.symm i).2)) =
        ∏ j : Fin d, ∏ k : Fin scales.prod, f (e (j, k)) (rec j k) := by
    rw [← e.prod_comp (fun i => f i (rec (e.symm i).1 (e.symm i).2)), Fintype.prod_prod_type]
    simp only [e.symm_apply_apply]
  simp_rw [hprod]
  exact independentSampleLaw_expect_prod (fun _ : Fin d => (child a).blockLaw)
    (fun j (w : Fin scales.prod → Z) => ∏ k : Fin scales.prod, f (e (j, k)) (w k))

/-- A block record with positive mass cannot put a zero-marginal value at
any of its positions. -/
theorem block_prob_zero_of_marginal_zero {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (i : Fin scales.prod) (w : Fin scales.prod → Z) (hw : H.marginal.prob (w i) = 0) :
    H.blockLaw.prob w = 0 := by
  let f (z : Z) : ℝ := if z = w i then 1 else 0
  have hm : H.blockLaw.expect (fun v => f (v i)) = 0 := by
    rw [H.block_expect_coord, expect_address_indicator, hw]
  have hle : H.blockLaw.prob w * f (w i) ≤ H.blockLaw.expect (fun v => f (v i)) :=
    Finset.single_le_sum (f := fun x => H.blockLaw.prob x * f (x i))
      (fun x _ => mul_nonneg (H.blockLaw.nonneg x) (by dsimp only [f]; split_ifs <;> norm_num))
      (Finset.mem_univ w)
  rw [hm] at hle
  simp only [f, ite_true, mul_one] at hle
  exact le_antisymm hle (H.blockLaw.nonneg w)



/-- A multiplicative test has zero expectation if one factor vanishes on
the marginal support of its position. -/
theorem block_expect_product_zero_of_support {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (i : Fin scales.prod) (f : Fin scales.prod → Z → ℝ)
    (hf : ∀ z, H.marginal.prob z ≠ 0 → f i z = 0) :
    H.blockLaw.expect (fun w => ∏ j, f j (w j)) = 0 := by
  unfold FinDist.expect
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : H.blockLaw.prob w = 0
  · simp [h]
  · have hi := hf (w i) (fun hm => h (H.block_prob_zero_of_marginal_zero i w hm))
    have hprod : (∏ j, f j (w j)) = 0 :=
      Finset.prod_eq_zero (f := fun j => f j (w j)) (Finset.mem_univ i) hi
    change H.blockLaw.prob w * (∏ j, f j (w j)) = 0
    rw [hprod, mul_zero]

/-- When the observed value recovers the shared parent situation, a
multiplicative block test masked to that observation uses just the
corresponding parent term of the mixture. -/
theorem block_expect_product_masked_visible_parent {d : ℕ} {scales : List ℕ}
    (p : FinDist A) (child : A → HierarchicalSamples A Z scales) (read : Z → A)
    (hread : ∀ a z, (child a).marginal.prob z ≠ 0 → read z = a)
    (i : Fin d × Fin scales.prod) (r : Z) (f : Fin ((d :: scales).prod) → Z → ℝ) :
    let e : Fin d × Fin scales.prod ≃ Fin ((d :: scales).prod) := finProdFinEquiv
    let test (j : Fin ((d :: scales).prod)) (z : Z) := if j = e i ∧ z ≠ r then 0 else f j z
    (level p child : HierarchicalSamples A Z (d :: scales)).blockLaw.expect
        (fun w => ∏ j, test j (w j)) =
      p.prob (read r) * ∏ j : Fin d, (child (read r)).blockLaw.expect
        (fun w => ∏ k : Fin scales.prod, test (e (j, k)) (w k)) := by
  let e : Fin d × Fin scales.prod ≃ Fin ((d :: scales).prod) := finProdFinEquiv
  let test (j : Fin ((d :: scales).prod)) (z : Z) := if j = e i ∧ z ≠ r then 0 else f j z
  change (level p child : HierarchicalSamples A Z (d :: scales)).blockLaw.expect
      (fun w => ∏ j, test j (w j)) =
    p.prob (read r) * ∏ j : Fin d, (child (read r)).blockLaw.expect
      (fun w => ∏ k : Fin scales.prod, test (e (j, k)) (w k))
  have heq := block_expect_payoff_product p child test
  rw [heq]
  change (∑ a, p.prob a * ∏ j : Fin d, (child a).blockLaw.expect
      (fun w => ∏ k : Fin scales.prod, test (e (j, k)) (w k))) = _
  rw [Finset.sum_eq_single (read r)]
  · intro a _ ha
    have hz : (child a).blockLaw.expect
        (fun w => ∏ k : Fin scales.prod, test (e (i.1, k)) (w k)) = 0 := by
      apply (child a).block_expect_product_zero_of_support i.2
      intro z h
      have hzr : z ≠ r := fun he => ha (he ▸ (hread a z h).symm)
      change test (e (i.1, i.2)) z = 0
      simp [test, hzr]
    rw [Finset.prod_eq_zero (Finset.mem_univ i.1) hz, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Any slot outside the remaining schedule still carries its initial label
in each positive-mass leaf output. -/
theorem observed_situation_preserves_label {T : Type} [Fintype T] {r : ℕ}
    (kernel : Fin r → (Fin r → A) → FinDist A) (emit : (Fin r → A) → FinDist T)
    (schedule : List (Fin r × ℕ)) (labels : Fin r → A) (slot : Fin r)
    (hslot : slot ∉ schedule.map Prod.fst) (sample : (Fin r → A) × T)
    (hs : (observedSituation kernel emit schedule labels).marginal.prob sample ≠ 0) :
    sample.1 slot = labels slot := by
  induction schedule generalizing labels with
  | nil =>
    by_contra h
    apply hs
    simp only [observedSituation, marginal, observe_mass]
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right]
    intro he
    exact h (congrFun (congrArg Prod.fst he.symm) slot)
  | cons head tail ih =>
    obtain ⟨next, width⟩ := head
    have htail : slot ∉ tail.map Prod.fst := fun h => hslot (List.mem_cons_of_mem _ h)
    have hne : slot ≠ next := fun h => hslot (h ▸ List.mem_cons_self)
    by_contra h
    apply hs
    simp only [observedSituation, marginal, finiteMixtureLaw_prob]
    apply Finset.sum_eq_zero
    intro a _
    have hz : (observedSituation kernel emit tail (Function.update labels next a)).marginal.prob sample = 0 := by
      by_contra ha
      have he := ih (Function.update labels next a) htail ha
      rw [Function.update_of_ne hne] at he
      exact h he
    rw [hz, mul_zero]

/-- The current sampled label is readable from every possible leaf of its
child when the remaining schedule does not overwrite the current slot. -/
theorem observed_child_recovers_label {T : Type} [Fintype T] {r : ℕ}
    (kernel : Fin r → (Fin r → A) → FinDist A) (emit : (Fin r → A) → FinDist T)
    (schedule : List (Fin r × ℕ)) (labels : Fin r → A) (slot : Fin r)
    (hslot : slot ∉ schedule.map Prod.fst) (label : A) (sample : (Fin r → A) × T)
    (hs : (observedSituation kernel emit schedule (Function.update labels slot label)).marginal.prob sample ≠ 0) :
    sample.1 slot = label := by
  rw [observed_situation_preserves_label kernel emit schedule _ slot hslot sample hs,
    Function.update_self]

/-- An actual window position, read out from the full window law, has the
declared one-sample marginal. -/
theorem window_observe_coord {scales : List ℕ} {cycles M : ℕ} (H : HierarchicalSamples A Z scales)
    (select : Fin M → Fin cycles × Fin scales.prod) (i : Fin M) :
    observe (H.windowLaw select) (fun w => w i) = H.marginal := by
  apply finiteLaw_ext_of_expect
  intro f
  rw [observe_expect, H.window_expect_coord]

/-- The reference-frequency statistic is the true posterior mean at every
reference observation with positive probability. -/
theorem reference_frequency_eq_fiber_expect {scales : List ℕ} {cycles M : ℕ}
    (H : HierarchicalSamples A Z scales) (select : Fin M → Fin cycles × Fin scales.prod)
    (i : Fin M) (r z : Z) (hr : H.marginal.prob r ≠ 0) :
    H.referenceFrequency select i r z =
      (observationFiberLaw (H.windowLaw select) (fun w => w i) r).expect
        (FinDist.avg (fun v => if v = z then 1 else 0)) := by
  rw [observation_fiber_expect _ _ _ _ (by simpa only [H.window_observe_coord select i] using hr),
    H.window_observe_coord, referenceFrequency]

/-- The conditional maximum drift is bounded by the reference drift once
the true conditional window mean factors through the observed reference.
The full record may carry any past history in addition to the window. -/
theorem history_mean_max_drift_of_reference {scales : List ℕ} {cycles M : ℕ} [Nonempty Z]
    (H : HierarchicalSamples A Z scales) (i₀ : Fin scales.prod) (hM : 0 < M)
    (select : Fin M ↪ Fin cycles × Fin scales.prod) (i : Fin M)
    {W B : Type} [Fintype W] [Fintype B] (law : FinDist W) (history : W → B)
    (future : W → (Fin M → Z)) (hfuture : observe law future = H.windowLaw select)
    (hfactor : ∀ y, 0 < (observe law history).prob y → ∀ z : Z,
      (observationFiberLaw law history y).expect
          (fun w => FinDist.avg (fun v => if v = z then 1 else 0) (future w)) =
        (observe (observationFiberLaw law history y) (fun w => future w i)).expect
          (fun r => H.referenceFrequency select i r z))
    {pmax : ℝ} (hpmax : 0 ≤ pmax) (hp : ∀ z : Z, H.marginal.prob z ≤ pmax) :
    (observe law history).expect (fun y => Finset.univ.sup' Finset.univ_nonempty
      (fun z => |(observationFiberLaw law history y).expect
        (fun w => FinDist.avg (fun v => if v = z then 1 else 0) (future w)) - H.marginal.prob z|)) ≤
      H.repetitionNumber i₀ / (M : ℝ) * Real.sqrt (pmax * Fintype.card Z) := by
  let prior := observe law history
  let kernel (y : B) := observe (observationFiberLaw law history y) (fun w => future w i)
  let cost (r : Z) := Finset.univ.sup' Finset.univ_nonempty
    (fun z => |H.referenceFrequency select i r z - H.marginal.prob z|)
  have hmarg : finiteMixtureLaw prior kernel = H.marginal := by
    change finiteMixtureLaw (observe law history)
      (fun y => observe (observationFiberLaw law history y) (fun w => future w i)) = _
    rw [observation_fiber_readout_mixture]
    apply finiteLaw_ext_of_expect
    intro f
    rw [observe_expect]
    calc
      _ = (observe law future).expect (fun w => f (w i)) := (observe_expect law future _).symm
      _ = _ := by rw [hfuture, H.window_expect_coord]
  have hinner (y : B) (hy : 0 < prior.prob y) :
      Finset.univ.sup' Finset.univ_nonempty (fun z => |(observationFiberLaw law history y).expect
        (fun w => FinDist.avg (fun v => if v = z then 1 else 0) (future w)) - H.marginal.prob z|) ≤
      (kernel y).expect cost := by
    apply Finset.sup'_le
    intro z _
    rw [hfactor y hy z]
    change |(kernel y).expect (fun r => H.referenceFrequency select i r z) - H.marginal.prob z| ≤ _
    rw [← (kernel y).expect_const (H.marginal.prob z), ← expect_sub]
    calc
      _ ≤ ∑ r, (kernel y).prob r * |H.referenceFrequency select i r z - H.marginal.prob z| := by
        unfold FinDist.expect
        simpa only [abs_mul, abs_of_nonneg ((kernel y).nonneg _)] using
          (Finset.abs_sum_le_sum_abs (fun r => (kernel y).prob r *
            (H.referenceFrequency select i r z - H.marginal.prob z)) Finset.univ)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r _
        apply mul_le_mul_of_nonneg_left _ ((kernel y).nonneg r)
        exact Finset.le_sup' (fun v => |H.referenceFrequency select i r v - H.marginal.prob v|)
          (Finset.mem_univ z)
  calc
    _ ≤ prior.expect (fun y => (kernel y).expect cost) := by
      apply Finset.sum_le_sum
      intro y _
      change prior.prob y * _ ≤ prior.prob y * _
      rcases (prior.nonneg y).eq_or_lt with hy | hy
      · simp [← hy]
      · exact mul_le_mul_of_nonneg_left (hinner y hy) hy.le
    _ = H.marginal.expect cost := by rw [← finiteMixtureLaw_expect, hmarg]
    _ ≤ _ := H.reference_mean_max_drift_le i₀ hM select i hpmax hp

end HierarchicalSamples

end
end
end QuantumMachineLearning.Papers.MassiveData26
