module

public import QuantumMachineLearning.Papers.ImprovedQuantumData20.SubsetThresholdProbe
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Adaptive search with fresh subset tests

Each internal node measures a fresh block with a binary POVM and follows
the branch for the classical outcome. The depth indexes the exact number
of measured blocks on every branch.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.ImprovedQuantumData20

noncomputable section
@[expose] public section

variable {I K : Type} [Fintype I] [DecidableEq I]

/-- An adaptive search using a fresh block of q copies at each of d queries. -/
inductive ThresholdSearchTree (I K : Type) [Fintype I] [DecidableEq I] (q : ℕ) : ℕ → Type
  | leaf (k : K) : ThresholdSearchTree I K q 0
  | step {d : ℕ} (test : POVM Bool (Fin q → I)) (yes no : ThresholdSearchTree I K q d) :
      ThresholdSearchTree I K q (d + 1)

namespace ThresholdSearchTree

/-- Probability of a specified output event under the fresh-block Born law. -/
def eventWeight {q : ℕ} (ρ : MState I) (P : K → Prop) [DecidablePred P] :
    {d : ℕ} → ThresholdSearchTree I K q d → ℝ
  | _, .leaf k => if P k then 1 else 0
  | _, .step test yes no =>
    let p : ℝ := (test.measure (ρ.npow q) true : ℝ)
    p * eventWeight ρ P yes + (1 - p) * eventWeight ρ P no

/-- The event law takes values in the unit interval. -/
theorem eventWeight_mem {q d : ℕ} (ρ : MState I) (P : K → Prop) [DecidablePred P]
    (T : ThresholdSearchTree I K q d) : eventWeight ρ P T ∈ Set.Icc (0 : ℝ) 1 := by
  induction T with
  | leaf k =>
    simp only [eventWeight]
    split_ifs <;> norm_num
  | step test yes no ihYes ihNo =>
    let p : Prob := test.measure (ρ.npow q) true
    have hp : 0 ≤ (p : ℝ) := p.zero_le_coe
    have hn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.coe_le_one
    change 0 ≤ (p : ℝ) * eventWeight ρ P yes + (1 - (p : ℝ)) * eventWeight ρ P no ∧
      (p : ℝ) * eventWeight ρ P yes + (1 - (p : ℝ)) * eventWeight ρ P no ≤ 1
    refine ⟨add_nonneg (mul_nonneg hp ihYes.1) (mul_nonneg hn ihNo.1), ?_⟩
    calc
      _ ≤ (p : ℝ) * 1 + (1 - (p : ℝ)) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left ihYes.2 hp) (mul_le_mul_of_nonneg_left ihNo.2 hn)
      _ = 1 := by ring

/-- An implication between output events gives the corresponding probability inequality. -/
theorem eventWeight_mono {q d : ℕ} (T : ThresholdSearchTree I K q d) (ρ : MState I)
    (P Q : K → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ k, P k → Q k) :
    eventWeight ρ P T ≤ eventWeight ρ Q T := by
  induction T with
  | leaf k =>
    by_cases hp : P k
    · simp [eventWeight, hp, h k hp]
    · simp only [eventWeight, ite_eq_right hp]
      split_ifs <;> norm_num
  | step test yes no ihYes ihNo =>
    let p : Prob := test.measure (ρ.npow q) true
    exact add_le_add (mul_le_mul_of_nonneg_left ihYes p.zero_le_coe)
      (mul_le_mul_of_nonneg_left ihNo (sub_nonneg.mpr p.coe_le_one))

/-- The measured copies charged to a complete execution, for any outcome path. -/
def copiesUsed {q : ℕ} : {d : ℕ} → ThresholdSearchTree I K q d → (Fin d → Bool) → ℕ
  | _, .leaf _, _ => 0
  | _, .step _ yes no, path =>
    q + copiesUsed (if path 0 then yes else no) (Fin.tail path)

/-- Each possible path uses precisely its depth times its fresh block size. -/
theorem copiesUsed_eq {q d : ℕ} (T : ThresholdSearchTree I K q d) (path : Fin d → Bool) :
    T.copiesUsed path = d * q := by
  induction T with
  | leaf => simp [copiesUsed]
  | step _ yes no ihYes ihNo =>
    simp only [copiesUsed, Nat.succ_mul]
    split_ifs
    · rw [ihYes, Nat.add_comm]
    · rw [ihNo, Nat.add_comm]

end ThresholdSearchTree

/-- Candidate labels in the true branch. -/
def thresholdSearchLeftCandidates {d : ℕ} (labels : (Fin (d + 1) → Bool) → K) : Finset K :=
  open scoped Classical in
  Finset.univ.image (fun w => labels (Fin.cons true w))

/-- Build the adaptive measurements before seeing the unknown state. -/
def buildThresholdSearch (E : K → HermitianMat I ℂ) (hE : ∀ k, 0 ≤ E k)
    (hE₁ : ∀ k, E k ≤ 1) {q : ℕ} (hq : 0 < q)
    (base u c : ℝ) (hu : 0 < u) (hc : 0 ≤ c) :
    (d : ℕ) → ((Fin d → Bool) → K) → ThresholdSearchTree I K q d
  | 0, labels => .leaf (labels Fin.elim0)
  | d + 1, labels =>
    let cutoff := base + 2 * u * d + u
    let test := (subsetThresholdProbe (thresholdSearchLeftCandidates labels) E hE hE₁ hq cutoff u c hu hc).choose
    .step test
      (buildThresholdSearch E hE hE₁ hq base u c hu hc d (fun w => labels (Fin.cons true w)))
      (buildThresholdSearch E hE hE₁ hq base u c hu hc d (fun w => labels (Fin.cons false w)))

private theorem weighted_failure_le {p x y b η : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hb : 0 ≤ b) (hx : x ≤ b) (hy : y ≤ 1) (hη : 1 - p ≤ η) :
    p * x + (1 - p) * y ≤ b + η := by
  calc
    _ ≤ p * b + (1 - p) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx hp)
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp₁))
    _ ≤ 1 * b + (1 - p) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hp₁ hb) le_rfl
    _ ≤ _ := by linarith

/-- Balanced search produces a label above the final threshold, except with
probability at most d times the allowed error of one subset query. -/
theorem thresholdSearch_failure_le [Fintype K] (ρ : MState I) (E : K → HermitianMat I ℂ)
    (hE : ∀ k, 0 ≤ E k) (hE₁ : ∀ k, E k ≤ 1) {q : ℕ} (hq : 0 < q)
    (base u c η : ℝ) (hu : 0 < u) (hc : 0 ≤ c) (hη : 0 ≤ η)
    (hquiet : c * Fintype.card K * (2 * Real.exp (-(q : ℝ) * u ^ 2 / 2)) ≤ η)
    (hloud : 1 - η ≤ (c / (1 + c)) * (1 - 2 * Real.exp (-(q : ℝ) * u ^ 2 / 2)))
    (d : ℕ) (labels : (Fin d → Bool) → K)
    (hgood : ∃ w, base + 2 * u * d ≤ hypothesisBorn ρ (E (labels w))) :
    open scoped Classical in
    (buildThresholdSearch E hE hE₁ hq base u c hu hc d labels).eventWeight ρ
      (fun k => hypothesisBorn ρ (E k) < base) ≤ (d : ℝ) * η := by
  classical
  induction d with
  | zero =>
    obtain ⟨w, hw⟩ := hgood
    simp only [Nat.cast_zero, mul_zero, add_zero] at hw
    have he : w = Fin.elim0 := Subsingleton.elim _ _
    simp [buildThresholdSearch, ThresholdSearchTree.eventWeight, ← he, not_lt_of_ge hw]
  | succ d ih =>
    let left := fun w : Fin d → Bool => labels (Fin.cons true w)
    let right := fun w : Fin d → Bool => labels (Fin.cons false w)
    let cutoff := base + 2 * u * d + u
    let s := thresholdSearchLeftCandidates labels
    let probe := subsetThresholdProbe s E hE hE₁ hq cutoff u c hu hc
    let p : Prob := probe.choose.measure (ρ.npow q) true
    let bad k := hypothesisBorn ρ (E k) < base
    let L := (buildThresholdSearch E hE hE₁ hq base u c hu hc d left).eventWeight ρ bad
    let R := (buildThresholdSearch E hE hE₁ hq base u c hu hc d right).eventWeight ρ bad
    change (p : ℝ) * L + (1 - (p : ℝ)) * R ≤ ((d + 1 : ℕ) : ℝ) * η
    rw [Nat.cast_succ, add_mul, one_mul]
    have hp : 0 ≤ (p : ℝ) := p.zero_le_coe
    have hp₁ : (p : ℝ) ≤ 1 := p.coe_le_one
    have hb : 0 ≤ (d : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
    have hL₁ : L ≤ 1 := (ThresholdSearchTree.eventWeight_mem ρ bad _).2
    have hR₁ : R ≤ 1 := (ThresholdSearchTree.eventWeight_mem ρ bad _).2
    have hmem (w : Fin d → Bool) : left w ∈ s :=
      Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    have hthreshold (k : K) (h : base + 2 * u * (↑(d + 1) : ℝ) ≤ hypothesisBorn ρ (E k)) :
        cutoff + u ≤ hypothesisBorn ρ (E k) := by
      change base + 2 * u * d + u + u ≤ _
      rw [Nat.cast_succ] at h
      linarith
    obtain ⟨w, hw⟩ := hgood
    by_cases hh : ∃ v, cutoff + u ≤ hypothesisBorn ρ (E (left v))
    · obtain ⟨v, hv⟩ := hh
      have hpHigh := hloud.trans ((probe.choose_spec ρ).2 ⟨left v, hmem v, hv⟩)
      have hL : L ≤ (d : ℝ) * η := ih left ⟨v, by dsimp [cutoff] at hv; linarith⟩
      exact weighted_failure_le hp hp₁ hb hL hR₁ (by linarith)
    · have h0 : w 0 = false := by
        cases hw0 : w 0 with
        | false => rfl
        | true =>
          exfalso
          apply hh
          refine ⟨Fin.tail w, hthreshold _ ?_⟩
          have he : Fin.cons true (Fin.tail w) = w := by
            rw [← hw0, Fin.cons_self_tail]
          simpa only [left, he] using hw
      have he : Fin.cons false (Fin.tail w) = w := by
        rw [← h0, Fin.cons_self_tail]
      have hR : R ≤ (d : ℝ) * η := ih right ⟨Fin.tail w, by
        have h := hthreshold _ hw
        simpa only [right, he] using (show base + 2 * u * d ≤ hypothesisBorn ρ (E (labels w)) from
          by dsimp [cutoff] at h; linarith)⟩
      by_cases hl : ∃ v, base + 2 * u * d ≤ hypothesisBorn ρ (E (left v))
      · have hL : L ≤ (d : ℝ) * η := ih left hl
        calc
          _ ≤ (p : ℝ) * ((d : ℝ) * η) + (1 - (p : ℝ)) * ((d : ℝ) * η) :=
            add_le_add (mul_le_mul_of_nonneg_left hL hp)
              (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hp₁))
          _ ≤ _ := by linarith
      · have hs (k) (hk : k ∈ s) : hypothesisBorn ρ (E k) + u ≤ cutoff := by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
          have hv : hypothesisBorn ρ (E (left v)) < base + 2 * u * d :=
            lt_of_not_ge (fun h => hl ⟨v, h⟩)
          dsimp [cutoff]
          linarith
        have hsCard : (s.card : ℝ) ≤ Fintype.card K := by
          exact_mod_cast s.card_le_univ
        have hpLow : (p : ℝ) ≤ η := ((probe.choose_spec ρ).1 hs).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsCard hc)
            (mul_nonneg (by norm_num) (Real.exp_nonneg _))).trans hquiet)
        have h := weighted_failure_le (p := 1 - (p : ℝ)) (η := η) (sub_nonneg.mpr hp₁)
          (by linarith) hb hR hL₁ (by linarith)
        linarith

/-- Every nonempty finite candidate set admits a complete binary labeling
of depth equal to the ceiling of its base-two logarithm. -/
theorem thresholdSearch_labels [Fintype K] (fallback : K) :
    ∃ labels : (Fin (Nat.clog 2 (Fintype.card K)) → Bool) → K,
      Function.Surjective labels := by
  classical
  let d := Nat.clog 2 (Fintype.card K)
  have hc : Fintype.card (Fin d → Bool) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hd : Fintype.card K ≤ Fintype.card (Fin d → Bool) := by
    rw [hc]
    exact Nat.le_pow_clog (by decide) _
  let e := (Fintype.equivFin K).toEmbedding.trans
    ((Fin.castLEEmb hd).trans (Fintype.equivFin (Fin d → Bool)).symm.toEmbedding)
  refine ⟨Function.extend e id (fun _ => fallback), fun k => ⟨e k, ?_⟩⟩
  exact e.injective.extend_apply id (fun _ => fallback) k

end
end
end QuantumMachineLearning.Papers.ImprovedQuantumData20
