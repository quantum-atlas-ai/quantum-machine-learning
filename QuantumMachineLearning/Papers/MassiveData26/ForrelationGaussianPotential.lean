module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPathBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The potential of a Forrelation absorption path

This is the potential used in Bansal–Sinha Claims 5.7 and 5.8.
A marked coordinate contributes one, and a one-sided mark adds
its distance to the boundary in the direction of propagation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open scoped Classical

noncomputable section
@[expose] public section

/-- The local contribution to the potential, indexed by a block coordinate. -/
def forrelationGaussianSitePotential {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (z : ForrelationGaussianSite N k) : ℕ :=
  if f.leftMark z then
    if f.rightMark z then 1 else 1 + z.1.val
  else if f.rightMark z then 1 + (k - z.1.val) else 0

/-- The marked union size plus the distances of all one-sided marks to their propagation boundaries. -/
def forrelationGaussianPotential {N k : ℕ} (f : ForrelationGaussianProfile N k) : ℕ :=
  ∑ z, forrelationGaussianSitePotential f z

private theorem sum_two_site_changes {A : Type} [Fintype A] (F G : A → ℕ)
    (a b : A) (hne : a ≠ b) (h : ∀ z, z ≠ a → z ≠ b → F z = G z) :
    (∑ z, F z) + G a + G b = (∑ z, G z) + F a + F b := by
  have he (z : A) : F z + (if z = a then G a else 0) + (if z = b then G b else 0) =
      G z + (if z = a then F a else 0) + (if z = b then F b else 0) := by
    by_cases ha : z = a
    · subst z
      simp [hne, Nat.add_comm]
    · by_cases hb : z = b
      · subst z
        simp [hne.symm, Nat.add_comm]
      · simp [ha, hb, h z ha hb]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset A)) rfl (fun z _ => he z)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hs

private theorem site_potential_preserved {N k : ℕ} (f g : ForrelationGaussianProfile N k)
    (z : ForrelationGaussianSite N k) (hL : f.leftMark z ↔ g.leftMark z)
    (hR : f.rightMark z ↔ g.rightMark z) :
    forrelationGaussianSitePotential f z = forrelationGaussianSitePotential g z := by
  by_cases hl : f.leftMark z <;> by_cases hr : f.rightMark z
  · simp [forrelationGaussianSitePotential, hl, hr, hL.mp hl, hR.mp hr]
  · simp [forrelationGaussianSitePotential, hl, hr, hL.mp hl, mt hR.mpr hr]
  · simp [forrelationGaussianSitePotential, hl, hr, mt hL.mpr hl, hR.mp hr]
  · simp [forrelationGaussianSitePotential, hl, hr, mt hL.mpr hl, mt hR.mpr hr]

/-- A step loses part of the maximum potential drop precisely when its destination
already has the mark that the step adds. -/
def forrelationGaussianStepDefect {N k : ℕ} (f : ForrelationGaussianProfile N k) :
    ForrelationGaussianStep N k → ℕ
  | .left q _ b => if f.rightMark (q.succ, b) then q.val + 1 else 0
  | .right q a _ => if f.leftMark (q.castSucc, a) then k - q.val else 0

/-- The total deficit in the potential drop along a path. -/
def forrelationGaussianPathDefect {N k : ℕ} (f : ForrelationGaussianProfile N k) :
    List (ForrelationGaussianStep N k) → ℕ
  | [] => 0
  | step :: tail => forrelationGaussianStepDefect f step +
      forrelationGaussianPathDefect (step.apply f) tail

private theorem valid_step_potential {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} (m : ForrelationGaussianMismatch f)
    (step : ForrelationGaussianStep N k) (hs : step ∈ m.steps S) :
    let g := step.apply f
    let I := if f.mark step.destination then 1 else 0
    forrelationGaussianPotential g + I ≤ forrelationGaussianPotential f ∧
      forrelationGaussianPotential f ≤ forrelationGaussianPotential g + (k + 1) * I ∧
      forrelationGaussianPotential f + forrelationGaussianStepDefect f step =
        forrelationGaussianPotential g + (k + 1) * I := by
  cases m with
  | left q p a hblock hcdf hmark =>
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hs
    let g := (ForrelationGaussianStep.left q a b).apply f
    let l : ForrelationGaussianSite N k := (q.castSucc, a)
    let r : ForrelationGaussianSite N k := (q.succ, b)
    have hn : l ≠ r := forrelation_gaussian_row_sites_ne q a b
    have hL (z) : g.leftMark z ↔ f.leftMark z ∨ z = l :=
      (forrelation_gaussian_step_marks f q a b z).1
    have hR (z) : g.rightMark z ↔ f.rightMark z ∨ z = r :=
      (forrelation_gaussian_step_marks f q a b z).2.1
    have hl : ¬ f.leftMark l := fun h => (f.leftMark_castSucc q a).mp h hcdf
    have hr : f.rightMark l := ⟨p, hblock, hmark⟩
    have hfl : forrelationGaussianSitePotential f l = 1 + (k - q.val) := by
      simp [forrelationGaussianSitePotential, hl, hr, l]
    have hgl : forrelationGaussianSitePotential g l = 1 := by
      simp [forrelationGaussianSitePotential, (hL l).mpr (Or.inr rfl), (hR l).mpr (Or.inl hr)]
    have hgr : g.rightMark r := (hR r).mpr (Or.inr rfl)
    have hrr : g.leftMark r ↔ f.leftMark r := (hL r).trans (or_iff_left hn.symm)
    have hsum := sum_two_site_changes (forrelationGaussianSitePotential f)
      (forrelationGaussianSitePotential g) l r hn (fun z hzL hzR =>
        site_potential_preserved f g z ((hL z).trans (or_iff_left hzL)).symm
          ((hR z).trans (or_iff_left hzR)).symm)
    change forrelationGaussianPotential f + forrelationGaussianSitePotential g l +
      forrelationGaussianSitePotential g r = forrelationGaussianPotential g +
        forrelationGaussianSitePotential f l + forrelationGaussianSitePotential f r at hsum
    rw [hfl, hgl] at hsum
    change forrelationGaussianPotential g + (if f.mark r then 1 else 0) ≤ forrelationGaussianPotential f ∧
      forrelationGaussianPotential f ≤ forrelationGaussianPotential g + (k + 1) * (if f.mark r then 1 else 0) ∧
      forrelationGaussianPotential f + (if f.rightMark r then q.val + 1 else 0) =
        forrelationGaussianPotential g + (k + 1) * (if f.mark r then 1 else 0)
    have hval : r.1.val = q.val + 1 := rfl
    have hq := q.isLt
    by_cases ha : f.leftMark r <;> by_cases hb : f.rightMark r
    all_goals
      simp [forrelationGaussianSitePotential, hgr, ha, hb, hrr, ForrelationGaussianProfile.mark, hval] at hsum ⊢
      omega
  | right q p b hblock hcdf hmark =>
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hs
    let g := (ForrelationGaussianStep.right q a b).apply f
    let l : ForrelationGaussianSite N k := (q.castSucc, a)
    let r : ForrelationGaussianSite N k := (q.succ, b)
    have hn : l ≠ r := forrelation_gaussian_row_sites_ne q a b
    have hL (z) : g.leftMark z ↔ f.leftMark z ∨ z = l :=
      (forrelation_gaussian_step_marks f q a b z).2.2.1
    have hR (z) : g.rightMark z ↔ f.rightMark z ∨ z = r :=
      (forrelation_gaussian_step_marks f q a b z).2.2.2
    have hl : f.leftMark r := ⟨p, hblock.symm, hmark⟩
    have hr : ¬ f.rightMark r := fun h => (f.rightMark_succ q b).mp h hcdf
    have hfr : forrelationGaussianSitePotential f r = 1 + (q.val + 1) := by
      simp [forrelationGaussianSitePotential, hl, hr, r]
    have hgr : forrelationGaussianSitePotential g r = 1 := by
      simp [forrelationGaussianSitePotential, (hL r).mpr (Or.inl hl), (hR r).mpr (Or.inr rfl)]
    have hgl : g.leftMark l := (hL l).mpr (Or.inr rfl)
    have hll : g.rightMark l ↔ f.rightMark l := (hR l).trans (or_iff_left hn)
    have hsum := sum_two_site_changes (forrelationGaussianSitePotential f)
      (forrelationGaussianSitePotential g) l r hn (fun z hzL hzR =>
        site_potential_preserved f g z ((hL z).trans (or_iff_left hzL)).symm
          ((hR z).trans (or_iff_left hzR)).symm)
    change forrelationGaussianPotential f + forrelationGaussianSitePotential g l +
      forrelationGaussianSitePotential g r = forrelationGaussianPotential g +
        forrelationGaussianSitePotential f l + forrelationGaussianSitePotential f r at hsum
    rw [hfr, hgr] at hsum
    change forrelationGaussianPotential g + (if f.mark l then 1 else 0) ≤ forrelationGaussianPotential f ∧
      forrelationGaussianPotential f ≤ forrelationGaussianPotential g + (k + 1) * (if f.mark l then 1 else 0) ∧
      forrelationGaussianPotential f + (if f.leftMark l then k - q.val else 0) =
        forrelationGaussianPotential g + (k + 1) * (if f.mark l then 1 else 0)
    have hval : l.1.val = q.val := rfl
    have hq := q.isLt
    by_cases ha : f.leftMark l <;> by_cases hb : f.rightMark l
    all_goals
      simp [forrelationGaussianSitePotential, hgl, ha, hb, hll, ForrelationGaussianProfile.mark, hval] at hsum ⊢
      omega

/-- Claim 5.8 along a path. Each type I step drops the potential by at least
one and at most the number of blocks. Type II preserves the potential. -/
theorem forrelation_gaussian_path_potential {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} {path : List (ForrelationGaussianStep N k)}
    (h : ForrelationGaussianPathValid S f path) :
    let E := forrelationGaussianPotential
    let g := forrelationGaussianPathProfile f path
    let I := forrelationGaussianPathTypeICount f path
    E g + I ≤ E f ∧ E f ≤ E g + (k + 1) * I := by
  induction h with
  | nil => simp [forrelationGaussianPathProfile, forrelationGaussianPathTypeICount]
  | @cons f m step hs tail _ ih =>
    simp only [forrelationGaussianPathProfile, List.foldl_cons, forrelationGaussianPathTypeICount,
      Nat.mul_add] at ih ⊢
    obtain ⟨h₁, h₂, _⟩ := valid_step_potential m step hs
    obtain ⟨ih₁, ih₂⟩ := ih
    omega

/-- Adding the total deficit to the actual potential drop gives one full
block count per type I step. -/
theorem forrelation_gaussian_path_defect_identity {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} {path : List (ForrelationGaussianStep N k)}
    (h : ForrelationGaussianPathValid S f path) :
    forrelationGaussianPotential f + forrelationGaussianPathDefect f path =
      forrelationGaussianPotential (forrelationGaussianPathProfile f path) +
        (k + 1) * forrelationGaussianPathTypeICount f path := by
  induction h with
  | nil => simp [forrelationGaussianPathDefect, forrelationGaussianPathProfile,
      forrelationGaussianPathTypeICount]
  | @cons f m step hs tail _ ih =>
    have hstep := (valid_step_potential m step hs).2.2
    simp only [forrelationGaussianPathDefect, forrelationGaussianPathProfile, List.foldl_cons,
      forrelationGaussianPathTypeICount, Nat.mul_add] at ih ⊢
    omega

private theorem marked_le_potential {N k : ℕ} (f : ForrelationGaussianProfile N k) :
    forrelationGaussianMarkedCount f ≤ forrelationGaussianPotential f := by
  unfold forrelationGaussianMarkedCount forrelationGaussianPotential
  apply Finset.sum_le_sum
  intro z _
  by_cases hL : f.leftMark z <;> by_cases hR : f.rightMark z <;>
    simp [ForrelationGaussianProfile.mark, forrelationGaussianSitePotential, hL, hR]

private theorem inactive_left_mark_at_zero {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (hinactive : ¬ Nonempty (ForrelationGaussianMismatch f)) (z : ForrelationGaussianSite N k)
    (hl : f.leftMark z) (hr : ¬ f.rightMark z) : z.1.val = 0 := by
  by_contra h
  obtain ⟨p, hp, hm⟩ := hl
  let q : Fin k := ⟨z.1.val - 1, by have hz := z.1.isLt; omega⟩
  have hq : q.succ = z.1 := Fin.ext (by change z.1.val - 1 + 1 = z.1.val; omega)
  have hc : f q (Sum.inr z.2) = .cdf := by
    by_contra hn
    exact hr ⟨q, hq, hn⟩
  exact hinactive ⟨.right q p z.2 (hq.trans hp.symm) hc hm⟩

private theorem inactive_right_mark_at_last {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (hinactive : ¬ Nonempty (ForrelationGaussianMismatch f)) (z : ForrelationGaussianSite N k)
    (hl : ¬ f.leftMark z) (hr : f.rightMark z) : z.1.val = k := by
  by_contra h
  obtain ⟨p, hp, hm⟩ := hr
  let q : Fin k := ⟨z.1.val, by have hz := z.1.isLt; omega⟩
  have hq : q.castSucc = z.1 := Fin.ext rfl
  have hc : f q (Sum.inl z.2) = .cdf := by
    by_contra hn
    exact hl ⟨q, hq, hn⟩
  exact hinactive ⟨.left q p z.2 (hp.trans hq.symm) hc hm⟩

/-- Once no interior mark is active, the potential is exactly the size of the marked union. -/
theorem forrelation_gaussian_inactive_potential {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (hinactive : ¬ Nonempty (ForrelationGaussianMismatch f)) :
    forrelationGaussianPotential f = forrelationGaussianMarkedCount f := by
  unfold forrelationGaussianMarkedCount forrelationGaussianPotential
  apply Finset.sum_congr rfl
  intro z _
  by_cases hL : f.leftMark z <;> by_cases hR : f.rightMark z
  · simp [forrelationGaussianSitePotential, ForrelationGaussianProfile.mark, hL, hR]
  · simp [forrelationGaussianSitePotential, ForrelationGaussianProfile.mark, hL, hR,
      inactive_left_mark_at_zero f hinactive z hL hR]
  · simp [forrelationGaussianSitePotential, ForrelationGaussianProfile.mark, hL, hR,
      inactive_right_mark_at_last f hinactive z hL hR]
  · simp [forrelationGaussianSitePotential, ForrelationGaussianProfile.mark, hL, hR]

private theorem sum_site_marks {N k : ℕ} (e : Fin k → Fin (k + 1)) (he : Function.Injective e)
    (M : ForrelationGaussianSite N k → Prop) (P : Fin k → Fin N → Prop) (W : Fin (k + 1) → ℕ)
    (hm : ∀ z, M z ↔ ∃ q : Fin k, e q = z.1 ∧ P q z.2) :
    (∑ z : ForrelationGaussianSite N k, if M z then W z.1 else 0) =
      ∑ q, ∑ i, if P q i then W (e q) else 0 := by
  rw [Fintype.sum_prod_type]
  let F (j : Fin (k + 1)) := ∑ i : Fin N, if M (j, i) then W j else 0
  change (∑ j, F j) = _
  have hs : (∑ j, F j) = ∑ j ∈ Finset.univ.image e, F j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have h (i : Fin N) : ¬ M (j, i) := by
      intro hi
      obtain ⟨q, hq, _⟩ := (hm (j, i)).mp hi
      exact hj (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hq⟩)
    simp [F, h]
  rw [hs, Finset.sum_image he.injOn]
  apply Finset.sum_congr rfl
  intro q _
  have hi (i : Fin N) : M (e q, i) ↔ P q i := by
    rw [hm]
    constructor
    · rintro ⟨r, hr, hp⟩
      exact (he hr) ▸ hp
    · exact fun h => ⟨q, rfl, h⟩
  simp only [F, hi]

private theorem initial_site_mark_sums {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (W : Fin (k + 1) → ℕ) :
    let f := forrelationGaussianInitialProfile S ab
    (∑ z, if f.leftMark z then W z.1 else 0) = (∑ q : Fin k, W q.castSucc) ∧
      (∑ z, if f.rightMark z then W z.1 else 0) = ∑ q : Fin k, W q.succ := by
  let f := forrelationGaussianInitialProfile S ab
  have hL (q : Fin k) (i : Fin N) : f q (Sum.inl i) ≠ .cdf ↔ i = (ab q).1.val := by
    by_cases h : i = (ab q).1.val <;> simp [f, forrelationGaussianInitialProfile, h]
  have hR (q : Fin k) (i : Fin N) : f q (Sum.inr i) ≠ .cdf ↔ i = (ab q).2.val := by
    by_cases h : i = (ab q).2.val <;> simp [f, forrelationGaussianInitialProfile, h]
  change (∑ z, if f.leftMark z then W z.1 else 0) = _ ∧
    (∑ z, if f.rightMark z then W z.1 else 0) = _
  constructor
  · rw [sum_site_marks Fin.castSucc (Fin.castSucc_injective k) f.leftMark
      (fun q i => f q (Sum.inl i) ≠ .cdf) W (fun _ => Iff.rfl)]
    simp_rw [hL]
    simp
  · rw [sum_site_marks Fin.succ (Fin.succ_injective k) f.rightMark
      (fun q i => f q (Sum.inr i) ≠ .cdf) W (fun _ => Iff.rfl)]
    simp_rw [hR]
    simp

private def matchedCount {N k : ℕ} (f : ForrelationGaussianProfile N k) : ℕ :=
  ∑ z, if f.leftMark z ∧ f.rightMark z then (1 : ℕ) else 0

private theorem initial_count_with_matched {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) :
    let f := forrelationGaussianInitialProfile S ab
    forrelationGaussianMarkedCount f + matchedCount f = k + k := by
  let f := forrelationGaussianInitialProfile S ab
  have h := initial_site_mark_sums S ab (fun _ => 1)
  have he : forrelationGaussianMarkedCount f + matchedCount f =
      (∑ z, if f.leftMark z then (1 : ℕ) else 0) + ∑ z, if f.rightMark z then (1 : ℕ) else 0 := by
    unfold forrelationGaussianMarkedCount matchedCount
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hL : f.leftMark z <;> by_cases hR : f.rightMark z <;>
      simp [ForrelationGaussianProfile.mark, hL, hR]
  change forrelationGaussianMarkedCount f + matchedCount f = k + k
  rw [he, h.1, h.2]
  simp

private theorem initial_potential_with_matched {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) :
    let f := forrelationGaussianInitialProfile S ab
    forrelationGaussianPotential f + (k + 1) * matchedCount f = (k + 1) * k := by
  let f := forrelationGaussianInitialProfile S ab
  have hLeft := (initial_site_mark_sums S ab (fun j => 1 + j.val)).1
  have hRight := (initial_site_mark_sums S ab (fun j => 1 + (k - j.val))).2
  have he : forrelationGaussianPotential f + (k + 1) * matchedCount f =
      (∑ z, if f.leftMark z then (1 + z.1.val) else 0) +
        ∑ z, if f.rightMark z then (1 + (k - z.1.val)) else 0 := by
    unfold forrelationGaussianPotential matchedCount
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    have hz := z.1.isLt
    by_cases hL : f.leftMark z <;> by_cases hR : f.rightMark z
    · simp only [forrelationGaussianSitePotential, hL, hR, and_self, ite_true, Nat.mul_one]
      omega
    · simp [forrelationGaussianSitePotential, hL, hR]
    · simp [forrelationGaussianSitePotential, hL, hR]
    · simp [forrelationGaussianSitePotential, hL, hR]
  change forrelationGaussianPotential f + (k + 1) * matchedCount f = (k + 1) * k
  rw [he, hLeft, hRight, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _q : Fin k, (k + 1) := by
      apply Finset.sum_congr rfl
      intro q _
      have hq := q.isLt
      change (1 + q.val) + (1 + (k - (q.val + 1))) = k + 1
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- Claim 5.7 in terms of the size of the initial marked union.
Here `k` counts rows, so `k + 1` is the number of blocks. -/
theorem forrelation_gaussian_initial_potential {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) :
    let f := forrelationGaussianInitialProfile S ab
    forrelationGaussianPotential f + (k + 1) * k =
      (k + 1) * forrelationGaussianMarkedCount f := by
  have hs := congrArg (fun n : ℕ => (k + 1) * n) (initial_count_with_matched S ab)
  simp only [Nat.mul_add] at hs
  have hE := initial_potential_with_matched S ab
  omega

/-- The marked union and the path depth bounds of Lemma 5.6. The lower
depth bound is expressed without division using `k + 1` blocks. -/
theorem forrelation_gaussian_initial_leaf_size_and_depth {N k : ℕ} (hk : 0 < k)
    (S : Fin (k + 1) → Finset (Fin N)) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)) :
    let J := ∑ j, (forrelationGaussianMarkedBlock
      (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) j).card
    k + 1 ≤ J ∧ J ≤ (k + 1) * k ∧ k * J ≤ (k + 1) * (k + path.length) := by
  let f := forrelationGaussianInitialProfile S ab
  let g := forrelationGaussianPathProfile f path
  let I := forrelationGaussianPathTypeICount f path
  change k + 1 ≤ _ ∧ _ ≤ (k + 1) * k ∧ k * _ ≤ (k + 1) * (k + path.length)
  rw [← forrelation_gaussian_marked_count_eq]
  change k + 1 ≤ forrelationGaussianMarkedCount g ∧ forrelationGaussianMarkedCount g ≤ (k + 1) * k ∧
    k * forrelationGaussianMarkedCount g ≤ (k + 1) * (k + path.length)
  have hv := forrelation_gaussian_leaf_paths_valid S f path hp
  have hI := forrelation_gaussian_leaf_paths_terminal S f (forrelation_gaussian_initial_profile_supported S ab) path hp
  have hJ : forrelationGaussianPotential g = forrelationGaussianMarkedCount g :=
    forrelation_gaussian_inactive_potential g hI
  have hE : forrelationGaussianPotential f + (k + 1) * k = (k + 1) * forrelationGaussianMarkedCount f :=
    forrelation_gaussian_initial_potential S ab
  have hU : forrelationGaussianMarkedCount f ≤ 2 * k := forrelation_gaussian_initial_marked_count_le S ab
  have hg : forrelationGaussianMarkedCount f ≤ forrelationGaussianMarkedCount g :=
    (forrelation_gaussian_path_count_balance hv).1
  have ⟨h₁, h₂⟩ := forrelation_gaussian_path_potential hv
  change forrelationGaussianPotential g + I ≤ forrelationGaussianPotential f at h₁
  change forrelationGaussianPotential f ≤ forrelationGaussianPotential g + (k + 1) * I at h₂
  rw [hJ] at h₁ h₂
  have hmin : k + 1 ≤ forrelationGaussianMarkedCount f := by
    have hm := marked_le_potential f
    have he : (k + 1) * forrelationGaussianMarkedCount f =
        k * forrelationGaussianMarkedCount f + forrelationGaussianMarkedCount f := by
      rw [Nat.add_mul, one_mul]
    rw [he] at hE
    have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
    have ht : k * (k + 1) ≤ k * forrelationGaussianMarkedCount f := by omega
    exact Nat.le_of_mul_le_mul_left ht hk
  have hmax : forrelationGaussianPotential f ≤ (k + 1) * k := by
    have ht : (k + 1) * forrelationGaussianMarkedCount f ≤ (k + 1) * k + (k + 1) * k := by
      rw [← Nat.mul_add, ← two_mul]
      exact Nat.mul_le_mul_left (k + 1) hU
    omega
  have ha := (forrelation_gaussian_path_accounting hv).2.1
  change forrelationGaussianMarkedCount g + I = forrelationGaussianMarkedCount f + path.length at ha
  have ht : (k + 1) * forrelationGaussianMarkedCount g + (k + 1) * I =
      (k + 1) * forrelationGaussianMarkedCount f + (k + 1) * path.length := by
    simp only [← Nat.mul_add, ha]
  have he : (k + 1) * forrelationGaussianMarkedCount g =
      k * forrelationGaussianMarkedCount g + forrelationGaussianMarkedCount g := by
    rw [Nat.add_mul, one_mul]
  rw [he] at ht
  rw [Nat.mul_add]
  omega

private def rowWidth {N k : ℕ} (f : ForrelationGaussianProfile N k) (q : Fin k) : ℕ :=
  max (Finset.univ.filter (fun a => f.leftMark (q.castSucc, a))).card
    (Finset.univ.filter (fun b => f.rightMark (q.succ, b))).card

private theorem row_mark_card_step_le {N k : ℕ} (e : Fin k → Fin (k + 1))
    (he : Function.Injective e) (before after : ForrelationGaussianSite N k → Prop)
    (q : Fin k) (a : Fin N)
    (h : ∀ z, after z ↔ before z ∨ z = (e q, a)) (r : Fin k) :
    (Finset.univ.filter (fun b => after (e r, b))).card ≤
      (Finset.univ.filter (fun b => before (e r, b))).card + if r = q then 1 else 0 := by
  by_cases hr : r = q
  · subst r
    simp only [ite_true]
    refine (Finset.card_le_card ?_).trans (Finset.card_insert_le a _)
    intro b hb
    simp only [Finset.mem_filter_univ] at hb
    rcases (h (e q, b)).mp hb with hb | hb
    · exact Finset.mem_insert_of_mem (by simpa only [Finset.mem_filter_univ] using hb)
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.snd hb))
  · simp only [hr, ite_false, Nat.add_zero]
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter_univ] at hb ⊢
    rcases (h (e r, b)).mp hb with hb | hb
    · exact hb
    · exact (hr (he (congrArg Prod.fst hb))).elim

private theorem step_width_le {N k : ℕ} {f g : ForrelationGaussianProfile N k}
    (q : Fin k) (a b : Fin N)
    (hL : ∀ z, g.leftMark z ↔ f.leftMark z ∨ z = (q.castSucc, a))
    (hR : ∀ z, g.rightMark z ↔ f.rightMark z ∨ z = (q.succ, b)) :
    (∑ r, rowWidth g r) ≤ (∑ r, rowWidth f r) + 1 := by
  calc
    _ ≤ ∑ r, (rowWidth f r + if r = q then 1 else 0) := by
      apply Finset.sum_le_sum
      intro r _
      unfold rowWidth
      apply max_le
      · exact (row_mark_card_step_le Fin.castSucc (Fin.castSucc_injective k) _ _ q a hL r).trans
          (Nat.add_le_add_right (le_max_left _ _) _)
      · exact (row_mark_card_step_le Fin.succ (Fin.succ_injective k) _ _ q b hR r).trans
          (Nat.add_le_add_right (le_max_right _ _) _)
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem path_width_le {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (path : List (ForrelationGaussianStep N k)) :
    (∑ q, rowWidth (forrelationGaussianPathProfile f path) q) ≤
      (∑ q, rowWidth f q) + path.length := by
  induction path generalizing f with
  | nil => simp [forrelationGaussianPathProfile]
  | cons step rest ih =>
    have hs : (∑ q, rowWidth (step.apply f) q) ≤ (∑ q, rowWidth f q) + 1 := by
      cases step with
      | left q a b =>
        exact step_width_le q a b (fun z => (forrelation_gaussian_step_marks f q a b z).1)
          (fun z => (forrelation_gaussian_step_marks f q a b z).2.1)
      | right q a b =>
        exact step_width_le q a b (fun z => (forrelation_gaussian_step_marks f q a b z).2.2.1)
          (fun z => (forrelation_gaussian_step_marks f q a b z).2.2.2)
    have ht := ih (step.apply f)
    simp only [forrelationGaussianPathProfile, List.foldl_cons, List.length_cons] at ht ⊢
    omega

private theorem initial_width {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) :
    (∑ q, rowWidth (forrelationGaussianInitialProfile S ab) q) = k := by
  let f := forrelationGaussianInitialProfile S ab
  have h (q : Fin k) : rowWidth f q = 1 := by
    have hL : (Finset.univ.filter fun a => f.leftMark (q.castSucc, a)) = {(ab q).1.val} := by
      ext a
      simp only [Finset.mem_filter_univ, Finset.mem_singleton, f.leftMark_castSucc]
      by_cases ha : a = (ab q).1.val <;> simp [f, forrelationGaussianInitialProfile, ha]
    have hR : (Finset.univ.filter fun b => f.rightMark (q.succ, b)) = {(ab q).2.val} := by
      ext b
      simp only [Finset.mem_filter_univ, Finset.mem_singleton, f.rightMark_succ]
      by_cases hb : b = (ab q).2.val <;> simp [f, forrelationGaussianInitialProfile, hb]
    rw [rowWidth, hL, hR]
    simp
  change (∑ q, rowWidth f q) = k
  simp [h]

private theorem terminal_width {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (hint : ¬ Nonempty (ForrelationGaussianMismatch f)) (q : Fin k) :
    rowWidth f q = max (forrelationGaussianMarkedBlock f q.castSucc).card
      (forrelationGaussianMarkedBlock f q.succ).card := by
  have hL : (Finset.univ.filter fun a => f.leftMark (q.castSucc, a)) =
      forrelationGaussianMarkedBlock f q.castSucc := by
    ext a
    simp only [Finset.mem_filter_univ, f.leftMark_castSucc,
      forrelation_gaussian_mem_markedBlock_left f hint q a]
  have hR : (Finset.univ.filter fun b => f.rightMark (q.succ, b)) =
      forrelationGaussianMarkedBlock f q.succ := by
    ext b
    simp only [Finset.mem_filter_univ, f.rightMark_succ,
      forrelation_gaussian_mem_markedBlock_right f hint q b]
  rw [rowWidth, hL, hR]

/-- The sum, over the rows, of the larger marked block size at its two ends. -/
def forrelationGaussianAdjacentMaxSum {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N)) : ℕ :=
  ∑ q : Fin k, max (J q.castSucc).card (J q.succ).card

/-- Each step can increase the larger side of only one row. At termination
that row spans two whole marked blocks, so their maxima add to a depth bound. -/
theorem forrelation_gaussian_initial_leaf_adjacent_max_sum_le {N k : ℕ}
    (S : Fin (k + 1) → Finset (Fin N)) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)) :
    let J := forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path)
    forrelationGaussianAdjacentMaxSum J ≤ k + path.length := by
  let f := forrelationGaussianInitialProfile S ab
  have hi := forrelation_gaussian_leaf_paths_terminal S f
    (forrelation_gaussian_initial_profile_supported S ab) path hp
  simpa only [f, forrelationGaussianAdjacentMaxSum, terminal_width _ hi, initial_width S ab] using path_width_le f path

/-- Assign every block other than `j` to a distinct adjacent row. -/
theorem forrelation_gaussian_sum_block_cards_le_adjacent_max_add_block {N k : ℕ}
    (J : Fin (k + 1) → Finset (Fin N)) (j : Fin (k + 1)) :
    (∑ i, (J i).card) ≤ forrelationGaussianAdjacentMaxSum J + (J j).card := by
  have h : (∑ q : Fin k, (J (j.succAbove q)).card) ≤ forrelationGaussianAdjacentMaxSum J := by
    apply Finset.sum_le_sum
    intro q _
    by_cases hq : q.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ hq]
      exact le_max_left _ _
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hq)]
      exact le_max_right _ _
  rw [Fin.sum_univ_succAbove (fun i => (J i).card) j]
  omega

/-- At a multiple of the block count, unequal block sizes increase the
integer dimension exponent by at least one. -/
theorem forrelation_gaussian_adjacent_max_sum_gt_of_unequal_block_cards {N k : ℕ}
    (J : Fin (k + 1) → Finset (Fin N)) (m : ℕ) (hsize : (∑ i, (J i).card) = (k + 1) * m)
    (hne : ∃ i j, (J i).card ≠ (J j).card) : k * m < forrelationGaussianAdjacentMaxSum J := by
  by_contra hn
  have hmax := Nat.le_of_not_gt hn
  have hmin (j : Fin (k + 1)) : m ≤ (J j).card := by
    have hc := forrelation_gaussian_sum_block_cards_le_adjacent_max_add_block J j
    rw [hsize, Nat.add_mul, one_mul] at hc
    omega
  have hall (j : Fin (k + 1)) : m = (J j).card := by
    by_contra hne'
    have hc := Finset.sum_lt_sum (fun i _ => hmin i)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hmin j) hne'⟩
    have hl : (k + 1) * m < (∑ i, (J i).card) := by simpa using hc
    exact (lt_irrefl _) (hsize ▸ hl)
  obtain ⟨i, j, hij⟩ := hne
  exact hij ((hall i).symm.trans (hall j))

/-- A leaf can omit any one marked block from the sum in the depth bound,
assigning every other block to a distinct adjacent row. -/
theorem forrelation_gaussian_initial_leaf_size_le_depth_add_block {N k : ℕ}
    (S : Fin (k + 1) → Finset (Fin N)) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab))
    (j : Fin (k + 1)) :
    let J := forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path)
    (∑ i, (J i).card) ≤ k + path.length + (J j).card := by
  exact (forrelation_gaussian_sum_block_cards_le_adjacent_max_add_block _ j).trans
    (Nat.add_le_add_right (forrelation_gaussian_initial_leaf_adjacent_max_sum_le S ab path hp) _)

/-- The depth inequality of Lemma 5.6 is an equality after adding the
total deficit from repeatedly marking a destination on the same side. -/
theorem forrelation_gaussian_initial_leaf_defect_identity {N k : ℕ}
    (S : Fin (k + 1) → Finset (Fin N)) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)) :
    let f := forrelationGaussianInitialProfile S ab
    let J := ∑ j, (forrelationGaussianMarkedBlock (forrelationGaussianPathProfile f path) j).card
    (k + 1) * (k + path.length) = k * J + forrelationGaussianPathDefect f path := by
  let f := forrelationGaussianInitialProfile S ab
  let g := forrelationGaussianPathProfile f path
  let I := forrelationGaussianPathTypeICount f path
  dsimp only
  rw [← forrelation_gaussian_marked_count_eq]
  change (k + 1) * (k + path.length) =
    k * forrelationGaussianMarkedCount g + forrelationGaussianPathDefect f path
  have hv := forrelation_gaussian_leaf_paths_valid S f path hp
  have hi := forrelation_gaussian_leaf_paths_terminal S f
    (forrelation_gaussian_initial_profile_supported S ab) path hp
  have hd := forrelation_gaussian_path_defect_identity hv
  change forrelationGaussianPotential f + forrelationGaussianPathDefect f path =
    forrelationGaussianPotential g + (k + 1) * I at hd
  rw [forrelation_gaussian_inactive_potential g hi] at hd
  have he : forrelationGaussianPotential f + (k + 1) * k =
      (k + 1) * forrelationGaussianMarkedCount f := forrelation_gaussian_initial_potential S ab
  have ha := (forrelation_gaussian_path_accounting hv).2.1
  change forrelationGaussianMarkedCount g + I = forrelationGaussianMarkedCount f + path.length at ha
  have ht := congrArg (fun n : ℕ => (k + 1) * n) ha
  simp only [Nat.mul_add] at ht ⊢
  rw [Nat.add_mul k 1, one_mul] at ht
  omega

/-- The deficit bounds the gap between the total marked size and the number
of blocks times the marked size of any one block. -/
theorem forrelation_gaussian_initial_leaf_size_le_scaled_block_add_defect {N k : ℕ}
    (S : Fin (k + 1) → Finset (Fin N)) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab))
    (j : Fin (k + 1)) :
    let f := forrelationGaussianInitialProfile S ab
    let J := forrelationGaussianMarkedBlock (forrelationGaussianPathProfile f path)
    (∑ i, (J i).card) ≤ (k + 1) * (J j).card + forrelationGaussianPathDefect f path := by
  let f := forrelationGaussianInitialProfile S ab
  let J := forrelationGaussianMarkedBlock (forrelationGaussianPathProfile f path)
  change (∑ i, (J i).card) ≤ (k + 1) * (J j).card + forrelationGaussianPathDefect f path
  have hdepth := forrelation_gaussian_initial_leaf_size_le_depth_add_block S ab path hp j
  change (∑ i, (J i).card) ≤ k + path.length + (J j).card at hdepth
  have h := Nat.mul_le_mul_left (k + 1) hdepth
  have he := forrelation_gaussian_initial_leaf_defect_identity S ab path hp
  change (k + 1) * (k + path.length) = k * (∑ i, (J i).card) + forrelationGaussianPathDefect f path at he
  rw [Nat.mul_add (k + 1) (k + path.length), he, Nat.add_mul k 1, one_mul] at h
  omega

/-- Equality in the depth bound is possible only when every marked block
has the same cardinality. -/
theorem forrelation_gaussian_initial_leaf_equal_block_cards_of_zero_defect {N k : ℕ}
    (S : Fin (k + 1) → Finset (Fin N)) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab))
    (hD : forrelationGaussianPathDefect (forrelationGaussianInitialProfile S ab) path = 0) :
    let J := forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path)
    ∀ j₁ j₂, (J j₁).card = (J j₂).card := by
  let J := forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path)
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => (J i).card) Finset.univ_nonempty
  have hdepth : (∑ i, (J i).card) ≤ (k + 1) * (J j).card := by
    simpa only [hD, Nat.add_zero] using forrelation_gaussian_initial_leaf_size_le_scaled_block_add_defect S ab path hp j
  have hall (i : Fin (k + 1)) : (J j).card = (J i).card := by
    by_contra hn
    have hh := Finset.sum_lt_sum (fun i hi => hj i hi)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hj i (Finset.mem_univ i)) hn⟩
    have hl : (k + 1) * (J j).card < ∑ i, (J i).card := by simpa using hh
    exact (not_lt_of_ge hdepth) hl
  exact fun j₁ j₂ => (hall j₁).symm.trans (hall j₂)

/-- The sum of adjacent block maxima gives a support-dependent bound on
the leaf's covariance coefficient. -/
theorem forrelation_gaussian_initial_leaf_covariance_power_by_adjacent_max {N k : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ a b, H a b ^ 2 = (N : ℝ)⁻¹)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)) :
    let J := forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path)
    |(∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path| ≤
      ((Real.sqrt (N : ℝ))⁻¹) ^ forrelationGaussianAdjacentMaxSum J := by
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hRone : (Real.sqrt (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNone)
  exact (forrelation_gaussian_leaf_covariance_abs_le H hflat S t ht ab path).trans
    (pow_le_pow_of_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRone
      (forrelation_gaussian_initial_leaf_adjacent_max_sum_le S ab path hp))

/-- A leaf whose marked union size is not divisible by the number of blocks
has strictly greater depth than the relaxed bound in Lemma 5.6. -/
theorem forrelation_gaussian_initial_leaf_defect_pos_of_not_dvd {N k : ℕ}
    (S : Fin (k + 1) → Finset (Fin N)) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab))
    (hJ : ¬ (k + 1) ∣ ∑ j, (forrelationGaussianMarkedBlock
      (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) j).card) :
    0 < forrelationGaussianPathDefect (forrelationGaussianInitialProfile S ab) path := by
  let J := ∑ j, (forrelationGaussianMarkedBlock
    (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) j).card
  have he := forrelation_gaussian_initial_leaf_defect_identity S ab path hp
  change (k + 1) * (k + path.length) =
    k * J + forrelationGaussianPathDefect (forrelationGaussianInitialProfile S ab) path at he
  by_contra hn
  simp only [Nat.eq_zero_of_not_pos hn, Nat.add_zero] at he
  have hkJ : (k + 1) ∣ k * J := he ▸ dvd_mul_right (k + 1) (k + path.length)
  have hsum : (k + 1) ∣ k * J + J := by
    simpa only [Nat.add_mul, one_mul] using dvd_mul_right (k + 1) J
  exact hJ (Nat.dvd_add_iff_right hkJ |>.mpr hsum)

/-- The covariance coefficient of each leaf carries the dimension
factor of (5.24), using the size of that leaf's marked union. -/
theorem forrelation_gaussian_initial_leaf_covariance_power {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ a b, H a b ^ 2 = (N : ℝ)⁻¹)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)) :
    let J := ∑ j, (forrelationGaussianMarkedBlock
      (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) j).card
    |(∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path| ≤
      ((Real.sqrt (N : ℝ))⁻¹) ^ ((J : ℝ) * ((k : ℝ) / (k + 1))) := by
  let J := ∑ j, (forrelationGaussianMarkedBlock
    (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) j).card
  let R := (Real.sqrt (N : ℝ))⁻¹
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
  have hRone : R ≤ 1 := inv_le_one_of_one_le₀ (by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNone)
  have hd : k * J ≤ (k + 1) * (k + path.length) :=
    (forrelation_gaussian_initial_leaf_size_and_depth hk S ab path hp).2.2
  have hcast : (k : ℝ) * (J : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + path.length) := by
    exact_mod_cast hd
  have he : (J : ℝ) * ((k : ℝ) / (k + 1)) ≤ (k : ℝ) + path.length := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
    rwa [mul_comm (J : ℝ) (k : ℝ), mul_comm ((k : ℝ) + (path.length : ℝ)) ((k : ℝ) + 1)]
  refine (forrelation_gaussian_leaf_covariance_abs_le H hflat S t ht ab path).trans ?_
  change R ^ (k + path.length) ≤ R ^ ((J : ℝ) * ((k : ℝ) / (k + 1)))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hR hRone (by simpa only [Nat.cast_add] using he)

/-- A positive deficit gains an extra dimension factor with exponent
one over the number of blocks. -/
theorem forrelation_gaussian_initial_leaf_covariance_power_of_defect_pos {N k : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ a b, H a b ^ 2 = (N : ℝ)⁻¹)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab))
    (hD : 0 < forrelationGaussianPathDefect (forrelationGaussianInitialProfile S ab) path) :
    let J := ∑ j, (forrelationGaussianMarkedBlock
      (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) j).card
    let R := (Real.sqrt (N : ℝ))⁻¹
    |(∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path| ≤
      R ^ ((J : ℝ) * ((k : ℝ) / (k + 1))) * R ^ ((1 : ℝ) / (k + 1)) := by
  let J := ∑ j, (forrelationGaussianMarkedBlock
    (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) j).card
  let R := (Real.sqrt (N : ℝ))⁻¹
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
  have hRone : R ≤ 1 := inv_le_one_of_one_le₀ (by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNone)
  have hd : k * J + 1 ≤ (k + 1) * (k + path.length) := by
    rw [forrelation_gaussian_initial_leaf_defect_identity S ab path hp]
    exact Nat.add_le_add_left hD (k * J)
  have hcast : (k : ℝ) * (J : ℝ) + 1 ≤ ((k : ℝ) + 1) * ((k : ℝ) + path.length) := by
    exact_mod_cast hd
  have he : (J : ℝ) * ((k : ℝ) / (k + 1)) + 1 / (k + 1) ≤ (k : ℝ) + path.length := by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
    rwa [mul_comm (J : ℝ) (k : ℝ), mul_comm ((k : ℝ) + (path.length : ℝ)) ((k : ℝ) + 1)]
  refine (forrelation_gaussian_leaf_covariance_abs_le H hflat S t ht ab path).trans ?_
  change R ^ (k + path.length) ≤ R ^ ((J : ℝ) * ((k : ℝ) / (k + 1))) * R ^ ((1 : ℝ) / (k + 1))
  rw [← Real.rpow_natCast, ← Real.rpow_add hR]
  exact Real.rpow_le_rpow_of_exponent_ge hR hRone (by simpa only [Nat.cast_add] using he)

/-- The dimension factor times the marked-factor bound controls the
absolute weight of each leaf before summing leaves with the same marked union. -/
theorem forrelation_gaussian_initial_leaf_weight_abs_le {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ a b, H a b ^ 2 = (N : ℝ)⁻¹)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab))
    (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    let f := forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path
    let J := ∑ j, (forrelationGaussianMarkedBlock f j).card
    |((∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path) *
      forrelationGaussianLeafFactors H t f record| ≤
        ((Real.sqrt (N : ℝ))⁻¹) ^ ((J : ℝ) * ((k : ℝ) / (k + 1))) * (4 * ((k : ℝ) + 1)) ^ (2 * k) := by
  dsimp only
  rw [abs_mul]
  exact mul_le_mul
    (forrelation_gaussian_initial_leaf_covariance_power hN hk H hflat S t ht ab path hp)
    (forrelation_gaussian_initial_leaf_factors_abs_le H S t (fun q => (ht q).1) ab path hp record)
    (abs_nonneg _) (Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)

end
end
end QuantumMachineLearning.Papers.MassiveData26
