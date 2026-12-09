module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalSeparation
public import QuantumMachineLearning.Papers.MassiveData26.ReferenceObservationTower

/-!
# Separation in the chronological refresh stream

A finite record is a chronological readout of independent refresh blocks.
The product identity extends from the reference block to the entire record.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26.HierarchicalSamples

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Read every refresh block in chronological order. -/
def chronologicalStreamLaw {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (cycles : ℕ) : FinDist (Fin (cycles * scales.prod) → Z) :=
  H.windowLaw (finProdFinEquiv (m := cycles) (n := scales.prod)).symm

/-- Restrict a reference-masked product on the actual record to its
independent refresh-block moments. -/
theorem stream_masked_product_eq {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles : ℕ} (a : Fin cycles × Fin scales.prod) (r : Z)
    (f : Fin (cycles * scales.prod) → Z → ℝ) :
    maskedBlockMoment (H.chronologicalStreamLaw cycles) (finProdFinEquiv a) r f =
      ∏ j, maskedChildMoment (fun _ : Fin cycles => H.blockLaw) a r j
        (fun k => f (finProdFinEquiv (j, k))) := by
  let e : Fin cycles × Fin scales.prod ≃ Fin (cycles * scales.prod) := finProdFinEquiv
  let test (j : Fin (cycles * scales.prod)) (z : Z) :=
    if j = e a ∧ z ≠ r then 0 else f j z
  rw [maskedBlockMoment, chronologicalStreamLaw, windowLaw, observe_expect]
  change (independentSampleLaw (fun _ : Fin cycles => H.blockLaw)).expect
    (fun blocks => ∏ i, test i (blocks (e.symm i).1 (e.symm i).2)) = _
  have hprod (blocks : Fin cycles → Fin scales.prod → Z) :
      (∏ i, test i (blocks (e.symm i).1 (e.symm i).2)) =
        ∏ j : Fin cycles, ∏ k : Fin scales.prod, test (e (j, k)) (blocks j k) := by
    rw [← e.prod_comp (fun i => test i (blocks (e.symm i).1 (e.symm i).2)),
      Fintype.prod_prod_type]
    simp only [e.symm_apply_apply]
  simp_rw [hprod, masked_child_moment_eq_flat]
  exact independentSampleLaw_expect_prod (fun _ : Fin cycles => H.blockLaw)
    (fun j (w : Fin scales.prod → Z) => ∏ k, test (e (j, k)) (w k))

/-- For the chronological stream, product tests before and from a fixed
visible sample separate under the actual joint law. -/
theorem stream_masked_product_separation {scales : List ℕ}
    {H : HierarchicalSamples A Z scales} (hH : LabelsReadable H) {cycles : ℕ}
    (i : Fin (cycles * scales.prod)) (r : Z) (f g : Fin (cycles * scales.prod) → Z → ℝ)
    (hf : ∀ j, i ≤ j → ∀ z, f j z = 1)
    (hg : ∀ j, j < i → ∀ z, g j z = 1) :
    maskedBlockMoment (H.chronologicalStreamLaw cycles) i r (fun j z => f j z * g j z) *
      maskedBlockMoment (H.chronologicalStreamLaw cycles) i r (fun _ _ => 1) =
    maskedBlockMoment (H.chronologicalStreamLaw cycles) i r f *
      maskedBlockMoment (H.chronologicalStreamLaw cycles) i r g := by
  obtain ⟨a, rfl⟩ := (finProdFinEquiv (m := cycles) (n := scales.prod)).surjective i
  simp only [stream_masked_product_eq]
  exact masked_child_product_separation (fun _ : Fin cycles => H.blockLaw) a r f g hf hg
    (fun F G hF hG => block_masked_product_separation hH a.2 r F G hF hG)

/-- Read the entire chronological prefix of the indicated length. -/
def chronologicalPrefix {N t : ℕ} (ht : t ≤ N) (record : Fin N → Z) : Fin t → Z :=
  fun j => record (j.castLE ht)

/-- A reference-masked moment has the exact joint payoff of the
corresponding product test restricted to the reference observation. -/
theorem masked_block_moment_eq_joint {N : ℕ} (p : FinDist (Fin N → Z))
    (i : Fin N) (r : Z) (f : Fin N → Z → ℝ) :
    maskedBlockMoment p i r f =
      p.expect (fun w => if w i = r then ∏ j, f j (w j) else 0) := by
  unfold maskedBlockMoment
  apply congrArg p.expect
  funext w
  by_cases hr : w i = r
  · rw [ite_eq_left hr]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      rw [ite_eq_right (show ¬ (i = i ∧ w i ≠ r) from fun hc => hc.2 hr)]
    · rw [ite_eq_right (fun hc => h hc.1)]
  · rw [ite_eq_right hr]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_left ⟨rfl, hr⟩)

/-- The conditional mean of any payoff at or after the reference is the
mixture of the reference posteriors, with the true conditional distribution
of that reference given the entire prefix. -/
theorem stream_prefix_coordinate_mean {scales : List ℕ}
    {H : HierarchicalSamples A Z scales} (hH : LabelsReadable H)
    {cycles t : ℕ} (ht : t ≤ cycles * scales.prod) (i j : Fin (cycles * scales.prod))
    (hi : i.val = t) (hij : i ≤ j) (y : Fin t → Z) (payoff : Z → ℝ)
    (hy : (observe (H.chronologicalStreamLaw cycles) (chronologicalPrefix ht)).prob y ≠ 0) :
    let p := H.chronologicalStreamLaw cycles
    (observationFiberLaw p (chronologicalPrefix ht) y).expect (fun w => payoff (w j)) =
      (observe (observationFiberLaw p (chronologicalPrefix ht) y) (fun w => w i)).expect
        (fun r => (observationFiberLaw p (fun w => w i) r).expect (fun w => payoff (w j))) := by
  let _ : DecidableEq (Fin t → Z) := fun _ _ => Classical.propDecidable _
  let p := H.chronologicalStreamLaw cycles
  let N := cycles * scales.prod
  let F (k : Fin N) (z : Z) : ℝ :=
    if hk : k.val < t then if z = y ⟨k.val, hk⟩ then 1 else 0 else 1
  let G (k : Fin N) (z : Z) : ℝ := if k = j then payoff z else 1
  have hF (k : Fin N) (hk : i ≤ k) (z : Z) : F k z = 1 := by
    have hkval : i.val ≤ k.val := hk
    rw [hi] at hkval
    exact dite_eq_right (not_lt.mpr hkval)
  have hG (k : Fin N) (hk : k < i) (z : Z) : G k z = 1 := by
    have hkj : k ≠ j := by
      intro he
      apply not_lt.mpr hij
      simpa only [he] using hk
    exact ite_eq_right hkj
  have hprefix (w : Fin N → Z) :
      (∏ k, F k (w k)) = if chronologicalPrefix ht w = y then 1 else 0 := by
    by_cases hw : chronologicalPrefix ht w = y
    · rw [ite_eq_left hw]
      apply Finset.prod_eq_one
      intro k _
      by_cases hk : k.val < t
      · have hv : (⟨k.val, hk⟩ : Fin t).castLE ht = k := Fin.ext rfl
        have hcoord := congrFun hw (⟨k.val, hk⟩ : Fin t)
        change w ((⟨k.val, hk⟩ : Fin t).castLE ht) = y ⟨k.val, hk⟩ at hcoord
        rw [hv] at hcoord
        change (if h : k.val < t then if w k = y ⟨k.val, h⟩ then 1 else 0 else 1) = 1
        rw [dite_eq_left hk, ite_eq_left hcoord]
      · exact dite_eq_right hk
    · rw [ite_eq_right hw]
      obtain ⟨l, hl⟩ := not_forall.mp (fun h => hw (funext h))
      apply Finset.prod_eq_zero (Finset.mem_univ (l.castLE ht))
      change w (l.castLE ht) ≠ y l at hl
      change (if h : l.val < t then if w (l.castLE ht) = y ⟨l.val, h⟩ then 1 else 0 else 1) = 0
      rw [dite_eq_left l.isLt]
      exact ite_eq_right hl
  have hvalue (w : Fin N → Z) : (∏ k, G k (w k)) = payoff (w j) := by
    calc
      _ = G j (w j) := by
        apply Finset.prod_eq_single j
        · intro k _ hk
          exact ite_eq_right hk
        · exact fun h => (h (Finset.mem_univ _)).elim
      _ = _ := ite_eq_left rfl
  change (observationFiberLaw p (chronologicalPrefix ht) y).expect _ = _
  apply observation_fiber_expect_of_reference_moments p _ _ y _ hy
  intro r
  have hsplit := stream_masked_product_separation hH i r F G hF hG
  have hjoin (w : Fin N → Z) (v : ℝ) :
      (if w i = r then (if chronologicalPrefix ht w = y then (1 : ℝ) else 0) * v else 0) =
        if chronologicalPrefix ht w = y ∧ w i = r then v else 0 := by
    by_cases hw : chronologicalPrefix ht w = y <;> by_cases hr : w i = r <;> simp [hw, hr]
  have hjoin_one (w : Fin N → Z) :
      (if w i = r then if chronologicalPrefix ht w = y then (1 : ℝ) else 0 else 0) =
        if chronologicalPrefix ht w = y ∧ w i = r then 1 else 0 := by
    simpa only [mul_one] using hjoin w 1
  have hr : (observe p (fun w => w i)).prob r =
      p.expect (fun w => if w i = r then 1 else 0) := by
    calc
      _ = (observe p (fun w => w i)).expect (fun z => if z = r then 1 else 0) :=
        (expect_address_indicator (observe p (fun w => w i)) r).symm
      _ = _ := observe_expect p (fun w => w i) _
  have hFG : maskedBlockMoment p i r (fun k z => F k z * G k z) =
      p.expect (fun w => if chronologicalPrefix ht w = y ∧ w i = r then payoff (w j) else 0) := by
    rw [masked_block_moment_eq_joint]
    apply congrArg p.expect
    funext w
    rw [Finset.prod_mul_distrib, hprefix w, hvalue w]
    exact hjoin w _
  have hOne : maskedBlockMoment p i r (fun _ _ => 1) = (observe p (fun w => w i)).prob r := by
    rw [masked_block_moment_eq_joint, hr]
    simp only [Finset.prod_const_one]
  have hF' : maskedBlockMoment p i r F =
      p.expect (fun w => if chronologicalPrefix ht w = y ∧ w i = r then 1 else 0) := by
    rw [masked_block_moment_eq_joint]
    apply congrArg p.expect
    funext w
    rw [hprefix w]
    exact hjoin_one w
  have hG' : maskedBlockMoment p i r G =
      p.expect (fun w => if w i = r then payoff (w j) else 0) := by
    rw [masked_block_moment_eq_joint]
    apply congrArg p.expect
    funext w
    rw [hvalue w]
  change maskedBlockMoment p i r (fun k z => F k z * G k z) *
      maskedBlockMoment p i r (fun _ _ => 1) =
    maskedBlockMoment p i r F * maskedBlockMoment p i r G at hsplit
  rw [hFG, hOne, hF', hG'] at hsplit
  exact hsplit

end
end
end QuantumMachineLearning.Papers.MassiveData26.HierarchicalSamples
