module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianLeaf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

/-!
# Counting steps and derivative orders in Forrelation paths

An absorption consumes a one-sided mark on an interior block.
The destination either introduces one new marked coordinate or
leaves the marked union unchanged. Only differentiation of an
already marked factor raises the total derivative order.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open scoped Classical InnerProductSpace

noncomputable section
@[expose] public section

/-- A block coordinate with both an outgoing and an incoming mark distinguished by their row. -/
abbrev ForrelationGaussianSite (N k : ℕ) := Fin (k + 1) × Fin N

/-- A left-row mark at a block site. -/
def ForrelationGaussianProfile.leftMark {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (z : ForrelationGaussianSite N k) : Prop :=
  ∃ q : Fin k, q.castSucc = z.1 ∧ f q (Sum.inl z.2) ≠ .cdf

/-- A right-row mark at a block site. -/
def ForrelationGaussianProfile.rightMark {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (z : ForrelationGaussianSite N k) : Prop :=
  ∃ q : Fin k, q.succ = z.1 ∧ f q (Sum.inr z.2) ≠ .cdf

/-- A site is marked if either incident row has a mark. -/
def ForrelationGaussianProfile.mark {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (z : ForrelationGaussianSite N k) : Prop := f.leftMark z ∨ f.rightMark z

/-- An interior site is active when exactly one of its two incident rows has a mark. -/
def ForrelationGaussianProfile.active {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (z : ForrelationGaussianSite N k) : Prop :=
  0 < z.1.val ∧ z.1.val < k ∧
    ((f.leftMark z ∧ ¬ f.rightMark z) ∨ (f.rightMark z ∧ ¬ f.leftMark z))

/-- The number of block coordinates in the marked union. -/
def forrelationGaussianMarkedCount {N k : ℕ} (f : ForrelationGaussianProfile N k) : ℕ := by
  classical
  exact ∑ z, if f.mark z then (1 : ℕ) else 0

/-- The number of active one-sided marks in the interior blocks. -/
def forrelationGaussianActiveCount {N k : ℕ} (f : ForrelationGaussianProfile N k) : ℕ := by
  classical
  exact ∑ z, if f.active z then (1 : ℕ) else 0

/-- The site in the neighboring block whose factor the step differentiates. -/
def ForrelationGaussianStep.destination {N k : ℕ} :
    ForrelationGaussianStep N k → ForrelationGaussianSite N k
  | .left q _ b => (q.succ, b)
  | .right q a _ => (q.castSucc, a)

/-- Type I transitions differentiate a site already present in the marked union. -/
def forrelationGaussianPathTypeICount {N k : ℕ} (f : ForrelationGaussianProfile N k) :
    List (ForrelationGaussianStep N k) → ℕ
  | [] => 0
  | step :: rest =>
    (if f.mark step.destination then 1 else 0) + forrelationGaussianPathTypeICount (step.apply f) rest

/-- The derivative order of a configuration factor. -/
def ForrelationGaussianFactor.order : ForrelationGaussianFactor → ℕ
  | .cdf => 0
  | .density n | .kernel n => n

/-- The sum of the derivative orders in a configuration. -/
def forrelationGaussianTotalOrder {N k : ℕ} (f : ForrelationGaussianProfile N k) : ℕ :=
  ∑ c : Fin k × (Fin N ⊕ Fin N), (f c.1 c.2).order

private theorem updated_marker (g : ForrelationGaussianFactor) :
    g.derivative ≠ .cdf := by
  cases g <;> simp [ForrelationGaussianFactor.derivative]

private theorem absorb_mark_iff {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (q r : Fin k) (a b c : Fin N ⊕ Fin N) :
    ((forrelationGaussianAbsorb f q a b) r c ≠ .cdf) ↔
      f r c ≠ .cdf ∨ (r = q ∧ (c = a ∨ c = b)) := by
  by_cases hr : r = q
  · subst r
    by_cases ha : c = a
    · subst c
      simp [forrelationGaussianAbsorb]
    · by_cases hb : c = b
      · subst c
        simp [forrelationGaussianAbsorb, ha, updated_marker]
      · simp [forrelationGaussianAbsorb, ha, hb]
  · simp [forrelationGaussianAbsorb, hr]

private theorem absorb_left_mark {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (q : Fin k) (a : Fin N) (u v : Fin N ⊕ Fin N)
    (h : ∀ i, Sum.inl i = u ∨ Sum.inl i = v ↔ i = a) (z : ForrelationGaussianSite N k) :
    (forrelationGaussianAbsorb f q u v).leftMark z ↔ f.leftMark z ∨ z = (q.castSucc, a) := by
  unfold ForrelationGaussianProfile.leftMark
  simp_rw [absorb_mark_iff, h]
  constructor
  · rintro ⟨r, hr, hm | ⟨rfl, ha⟩⟩
    · exact Or.inl ⟨r, hr, hm⟩
    · exact Or.inr (Prod.ext hr.symm ha)
  · rintro (⟨r, hr, hm⟩ | rfl)
    · exact ⟨r, hr, Or.inl hm⟩
    · exact ⟨q, rfl, Or.inr ⟨rfl, rfl⟩⟩

private theorem absorb_right_mark {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (q : Fin k) (b : Fin N) (u v : Fin N ⊕ Fin N)
    (h : ∀ i, Sum.inr i = u ∨ Sum.inr i = v ↔ i = b) (z : ForrelationGaussianSite N k) :
    (forrelationGaussianAbsorb f q u v).rightMark z ↔ f.rightMark z ∨ z = (q.succ, b) := by
  unfold ForrelationGaussianProfile.rightMark
  simp_rw [absorb_mark_iff, h]
  constructor
  · rintro ⟨r, hr, hm | ⟨rfl, hb⟩⟩
    · exact Or.inl ⟨r, hr, hm⟩
    · exact Or.inr (Prod.ext hr.symm hb)
  · rintro (⟨r, hr, hm⟩ | rfl)
    · exact ⟨r, hr, Or.inl hm⟩
    · exact ⟨q, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- A step adds the two indicated row marks and preserves every existing mark. -/
theorem forrelation_gaussian_step_marks {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (q : Fin k) (a b : Fin N) (z : ForrelationGaussianSite N k) :
    let left := (ForrelationGaussianStep.left q a b).apply f
    let right := (ForrelationGaussianStep.right q a b).apply f
    (left.leftMark z ↔ f.leftMark z ∨ z = (q.castSucc, a)) ∧
    (left.rightMark z ↔ f.rightMark z ∨ z = (q.succ, b)) ∧
    (right.leftMark z ↔ f.leftMark z ∨ z = (q.castSucc, a)) ∧
    (right.rightMark z ↔ f.rightMark z ∨ z = (q.succ, b)) :=
  ⟨absorb_left_mark f q a _ _ (by intro i; simp) z,
    absorb_right_mark f q b _ _ (by intro i; simp) z,
    absorb_left_mark f q a _ _ (by intro i; simp) z,
    absorb_right_mark f q b _ _ (by intro i; simp) z⟩

private theorem absorb_totalOrder {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (q : Fin k) (a b : Fin N ⊕ Fin N) (ha : f q a = .cdf) (hne : b ≠ a) :
    forrelationGaussianTotalOrder (forrelationGaussianAbsorb f q a b) =
      forrelationGaussianTotalOrder f + if f q b ≠ .cdf then 1 else 0 := by
  classical
  have hdelta (z : Fin k × (Fin N ⊕ Fin N)) :
      ((forrelationGaussianAbsorb f q a b) z.1 z.2).order =
        (f z.1 z.2).order + if z = (q, b) then (if f q b ≠ .cdf then 1 else 0) else 0 := by
    obtain ⟨r, c⟩ := z
    by_cases hr : r = q
    · subst r
      by_cases hb : c = b
      · subst c
        cases h : f q b <;> simp [forrelationGaussianAbsorb, hne, h, ForrelationGaussianFactor.order,
          ForrelationGaussianFactor.derivative]
      · by_cases hc : c = a
        · subst c
          simp [forrelationGaussianAbsorb, ha, hb, ForrelationGaussianFactor.order]
        · simp [forrelationGaussianAbsorb, hc, hb]
    · simp [forrelationGaussianAbsorb, hr]
  unfold forrelationGaussianTotalOrder
  simp_rw [hdelta, Finset.sum_add_distrib]
  simp

/-- A left mark at the row's own block is precisely the mark of its left factor. -/
theorem ForrelationGaussianProfile.leftMark_castSucc {N k : ℕ} (f : ForrelationGaussianProfile N k) (q : Fin k)
    (a : Fin N) : f.leftMark (q.castSucc, a) ↔ f q (Sum.inl a) ≠ .cdf := by
  constructor
  · rintro ⟨r, hr, hm⟩
    exact (Fin.castSucc_injective k hr) ▸ hm
  · exact fun hm => ⟨q, rfl, hm⟩

/-- A right mark at the row's own block is precisely the mark of its right factor. -/
theorem ForrelationGaussianProfile.rightMark_succ {N k : ℕ} (f : ForrelationGaussianProfile N k) (q : Fin k)
    (b : Fin N) : f.rightMark (q.succ, b) ↔ f q (Sum.inr b) ≠ .cdf := by
  constructor
  · rintro ⟨r, hr, hm⟩
    exact (Fin.succ_injective k hr) ▸ hm
  · exact fun hm => ⟨q, rfl, hm⟩

private theorem active_le_marked {N k : ℕ} (f : ForrelationGaussianProfile N k) :
    forrelationGaussianActiveCount f ≤ forrelationGaussianMarkedCount f := by
  classical
  unfold forrelationGaussianActiveCount forrelationGaussianMarkedCount
  apply Finset.sum_le_sum
  intro z _
  by_cases ha : f.active z
  · have hm : f.mark z := ha.2.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    simp [ha, hm]
  · simp [ha]

private theorem step_count_balance {N k : ℕ} (f g : ForrelationGaussianProfile N k)
    (src dst : ForrelationGaussianSite N k) (hne : src ≠ dst)
    (hs : f.active src) (hsl : g.leftMark src) (hsr : g.rightMark src)
    (hg : g.mark dst) (hkeep : ∀ z, z ≠ src → z ≠ dst →
      (g.leftMark z ↔ f.leftMark z) ∧ (g.rightMark z ↔ f.rightMark z))
    (hactive : f.mark dst → (g.active dst → f.active dst))
    (horder : forrelationGaussianTotalOrder g ≤ forrelationGaussianTotalOrder f +
      if f.mark dst then 1 else 0) :
    let I := if f.mark dst then 1 else 0
    forrelationGaussianMarkedCount g + I = forrelationGaussianMarkedCount f + 1 ∧
      forrelationGaussianActiveCount g + I ≤ forrelationGaussianActiveCount f ∧
      forrelationGaussianTotalOrder g ≤ forrelationGaussianTotalOrder f + I := by
  classical
  have hsrcOld : f.mark src := hs.2.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hsrcNew : g.mark src := Or.inl hsl
  have hnact : ¬ g.active src := fun h => h.2.2.elim (fun h => h.2 hsr) (fun h => h.2 hsl)
  have hu (z : ForrelationGaussianSite N k) :
      (if g.mark z then (1 : ℕ) else 0) =
        (if f.mark z then 1 else 0) + if z = dst ∧ ¬ f.mark dst then 1 else 0 := by
    by_cases hd : z = dst
    · subst z
      by_cases h : f.mark dst <;> simp [h, hg]
    · by_cases hz : z = src
      · subst z
        simp [hsrcOld, hsrcNew, hne]
      · have h := hkeep z hz hd
        have hi : g.mark z ↔ f.mark z := or_congr h.1 h.2
        by_cases hf : f.mark z
        · simp [hf, hi.2 hf, hd]
        · have hg : ¬ g.mark z := fun h => hf (hi.1 h)
          simp [hf, hg, hd]
  have hm (z : ForrelationGaussianSite N k) :
      (if g.active z then (1 : ℕ) else 0) + (if z = src then 1 else 0) ≤
        (if f.active z then 1 else 0) + if z = dst ∧ ¬ f.mark dst then 1 else 0 := by
    by_cases hz : z = src
    · subst z
      simp [hs, hnact, hne]
    · by_cases hd : z = dst
      · subst z
        by_cases h : f.mark dst
        · by_cases hga : g.active dst
          · simp [hz, h, hga, hactive h hga]
          · simp [hz, h, hga]
        · by_cases hga : g.active dst <;> simp [hz, h, hga]
      · have h := hkeep z hz hd
        simp [ForrelationGaussianProfile.active, h.1, h.2, hz, hd]
  have hgrowth : forrelationGaussianMarkedCount g =
      forrelationGaussianMarkedCount f + if f.mark dst then 0 else 1 := by
    unfold forrelationGaussianMarkedCount
    simp_rw [hu, Finset.sum_add_distrib]
    by_cases h : f.mark dst <;> simp [h]
  have hactiveSum := Finset.sum_le_sum (s := (Finset.univ : Finset (ForrelationGaussianSite N k)))
    (fun z _ => hm z)
  simp only [Finset.sum_add_distrib] at hactiveSum
  have hloss : forrelationGaussianActiveCount g + 1 ≤
      forrelationGaussianActiveCount f + if f.mark dst then 0 else 1 := by
    unfold forrelationGaussianActiveCount
    by_cases h : f.mark dst <;> simpa [h] using hactiveSum
  by_cases h : f.mark dst
  · simp only [h, ite_true] at hgrowth hloss horder ⊢
    omega
  · simp only [h, ite_false] at hgrowth hloss horder ⊢
    omega

/-- The two sites of a row lie in distinct blocks. -/
theorem forrelation_gaussian_row_sites_ne {N k : ℕ} (q : Fin k) (a b : Fin N) :
    ((q.castSucc, a) : ForrelationGaussianSite N k) ≠ (q.succ, b) := by
  intro h
  have hv := congrArg (fun z : ForrelationGaussianSite N k => z.1.val) h
  change q.val = q.val + 1 at hv
  omega

private theorem valid_step_counts {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} (m : ForrelationGaussianMismatch f)
    (step : ForrelationGaussianStep N k) (hstep : step ∈ m.steps S) :
    let I := if f.mark step.destination then 1 else 0
    forrelationGaussianMarkedCount (step.apply f) + I = forrelationGaussianMarkedCount f + 1 ∧
      forrelationGaussianActiveCount (step.apply f) + I ≤ forrelationGaussianActiveCount f ∧
      forrelationGaussianTotalOrder (step.apply f) ≤ forrelationGaussianTotalOrder f + I := by
  cases m with
  | left q p a hblock hcdf hmark =>
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hstep
    let g := forrelationGaussianAbsorb f q (Sum.inl a) (Sum.inr b)
    let src : ForrelationGaussianSite N k := (q.castSucc, a)
    let dst : ForrelationGaussianSite N k := (q.succ, b)
    have hne : src ≠ dst := forrelation_gaussian_row_sites_ne q a b
    have hL (z : ForrelationGaussianSite N k) : g.leftMark z ↔ f.leftMark z ∨ z = src :=
      absorb_left_mark f q a _ _ (by intro i; simp) z
    have hR (z : ForrelationGaussianSite N k) : g.rightMark z ↔ f.rightMark z ∨ z = dst :=
      absorb_right_mark f q b _ _ (by intro i; simp) z
    have hrf : f.rightMark src := ⟨p, hblock, hmark⟩
    have hlf : ¬ f.leftMark src := fun h => (f.leftMark_castSucc q a).1 h hcdf
    have hsrc : f.active src := by
      refine ⟨?_, q.isLt, Or.inr ⟨hrf, hlf⟩⟩
      have hv := congrArg Fin.val hblock
      change p.val + 1 = q.val at hv
      change 0 < q.val
      omega
    have hnewR : g.rightMark dst := (hR dst).2 (Or.inr rfl)
    refine step_count_balance f g src dst hne hsrc ((hL src).2 (Or.inr rfl))
      ((hR src).2 (Or.inl hrf)) (Or.inr hnewR) ?_ ?_ ?_
    · intro z hs hd
      exact ⟨(hL z).trans (or_iff_left hs), (hR z).trans (or_iff_left hd)⟩
    · intro hm ha
      have hsame := (hL dst).trans (or_iff_left hne.symm)
      unfold ForrelationGaussianProfile.mark at hm
      unfold ForrelationGaussianProfile.active at ha ⊢
      tauto
    · rw [show g = forrelationGaussianAbsorb f q (Sum.inl a) (Sum.inr b) from rfl,
        absorb_totalOrder f q _ _ hcdf (by simp)]
      by_cases hb : f q (Sum.inr b) ≠ .cdf
      · have hm : f.mark dst := Or.inr ((f.rightMark_succ q b).2 hb)
        simp [hb, hm]
      · simp [hb]
  | right q p b hblock hcdf hmark =>
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hstep
    let g := forrelationGaussianAbsorb f q (Sum.inr b) (Sum.inl a)
    let src : ForrelationGaussianSite N k := (q.succ, b)
    let dst : ForrelationGaussianSite N k := (q.castSucc, a)
    have hne : src ≠ dst := (forrelation_gaussian_row_sites_ne q a b).symm
    have hL (z : ForrelationGaussianSite N k) : g.leftMark z ↔ f.leftMark z ∨ z = dst :=
      absorb_left_mark f q a _ _ (by intro i; simp) z
    have hR (z : ForrelationGaussianSite N k) : g.rightMark z ↔ f.rightMark z ∨ z = src :=
      absorb_right_mark f q b _ _ (by intro i; simp) z
    have hlf : f.leftMark src := ⟨p, hblock.symm, hmark⟩
    have hrf : ¬ f.rightMark src := fun h => (f.rightMark_succ q b).1 h hcdf
    have hsrc : f.active src := by
      refine ⟨Nat.succ_pos _, ?_, Or.inl ⟨hlf, hrf⟩⟩
      have hv := congrArg Fin.val hblock
      change q.val + 1 = p.val at hv
      change q.val + 1 < k
      have hp := p.isLt
      omega
    have hnewL : g.leftMark dst := (hL dst).2 (Or.inr rfl)
    refine step_count_balance f g src dst hne hsrc ((hL src).2 (Or.inl hlf))
      ((hR src).2 (Or.inr rfl)) (Or.inl hnewL) ?_ ?_ ?_
    · intro z hs hd
      exact ⟨(hL z).trans (or_iff_left hd), (hR z).trans (or_iff_left hs)⟩
    · intro hm ha
      have hsame := (hR dst).trans (or_iff_left hne.symm)
      unfold ForrelationGaussianProfile.mark at hm
      unfold ForrelationGaussianProfile.active at ha ⊢
      tauto
    · rw [show g = forrelationGaussianAbsorb f q (Sum.inr b) (Sum.inl a) from rfl,
        absorb_totalOrder f q _ _ hcdf (by simp)]
      by_cases ha : f q (Sum.inl a) ≠ .cdf
      · have hm : f.mark dst := Or.inl ((f.leftMark_castSucc q a).2 ha)
        simp [ha, hm]
      · simp [ha]

/-- The marked count is the size of the union `J` from the paper, summed over the blocks. -/
theorem forrelation_gaussian_marked_count_eq {N k : ℕ} (f : ForrelationGaussianProfile N k) :
    forrelationGaussianMarkedCount f = ∑ j, (forrelationGaussianMarkedBlock f j).card := by
  unfold forrelationGaussianMarkedCount
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have hm (i : Fin N) : f.mark (j, i) ↔ i ∈ forrelationGaussianMarkedBlock f j := by
    simp only [ForrelationGaussianProfile.mark, ForrelationGaussianProfile.leftMark,
      ForrelationGaussianProfile.rightMark, forrelationGaussianMarkedBlock, Finset.mem_filter_univ]
  simp_rw [hm]
  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Each step either introduces one new site or is type I. Type I steps
consume active marks and bound the growth of total derivative order. -/
theorem forrelation_gaussian_path_accounting {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} {path : List (ForrelationGaussianStep N k)}
    (h : ForrelationGaussianPathValid S f path) :
    let g := forrelationGaussianPathProfile f path
    let I := forrelationGaussianPathTypeICount f path
    I ≤ path.length ∧
      forrelationGaussianMarkedCount g + I = forrelationGaussianMarkedCount f + path.length ∧
      forrelationGaussianActiveCount g + I ≤ forrelationGaussianActiveCount f ∧
      forrelationGaussianTotalOrder g ≤ forrelationGaussianTotalOrder f + I := by
  induction h with
  | nil => simp [forrelationGaussianPathProfile, forrelationGaussianPathTypeICount]
  | @cons f m step hs tail _ ih =>
    simp only [forrelationGaussianPathProfile, List.foldl_cons, List.length_cons,
      forrelationGaussianPathTypeICount] at ih ⊢
    obtain ⟨h₁, h₂, h₃⟩ := valid_step_counts m step hs
    obtain ⟨ih₁, ih₂, ih₃, ih₄⟩ := ih
    by_cases hd : f.mark step.destination
    · simp only [hd, ite_true] at h₁ h₂ h₃ ⊢
      omega
    · simp only [hd, ite_false] at h₁ h₂ h₃ ⊢
      omega

/-- A valid path spends one step either by adding to the marked union or by consuming an active mark.
Each additional derivative order also consumes an active mark. -/
theorem forrelation_gaussian_path_count_balance {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} {path : List (ForrelationGaussianStep N k)}
    (h : ForrelationGaussianPathValid S f path) :
    let g := forrelationGaussianPathProfile f path
    forrelationGaussianMarkedCount f ≤ forrelationGaussianMarkedCount g ∧
      path.length + forrelationGaussianMarkedCount f + forrelationGaussianActiveCount g ≤
        forrelationGaussianMarkedCount g + forrelationGaussianActiveCount f ∧
      forrelationGaussianTotalOrder g + forrelationGaussianActiveCount g ≤
        forrelationGaussianTotalOrder f + forrelationGaussianActiveCount f := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := forrelation_gaussian_path_accounting h
  omega

/-- The path length is at most the final union of marked coordinates. -/
theorem forrelation_gaussian_leaf_path_length_le {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (f : ForrelationGaussianProfile N k) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S f) :
    path.length ≤ ∑ j, (forrelationGaussianMarkedBlock (forrelationGaussianPathProfile f path) j).card := by
  rw [← forrelation_gaussian_marked_count_eq]
  have ⟨_, hb, _⟩ := forrelation_gaussian_path_count_balance (forrelation_gaussian_leaf_paths_valid S f path hp)
  have hm := active_le_marked f
  omega

private theorem initial_order_zero {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) :
    forrelationGaussianTotalOrder (forrelationGaussianInitialProfile S ab) = 0 := by
  unfold forrelationGaussianTotalOrder
  apply Finset.sum_eq_zero
  rintro ⟨q, a | b⟩ _
  · by_cases h : a = (ab q).1.val <;> simp [forrelationGaussianInitialProfile, h, ForrelationGaussianFactor.order]
  · by_cases h : b = (ab q).2.val <;> simp [forrelationGaussianInitialProfile, h, ForrelationGaussianFactor.order]

/-- With one mark on each side of each row, at most twice the number of rows are marked sites. -/
theorem forrelation_gaussian_initial_marked_count_le {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) :
    forrelationGaussianMarkedCount (forrelationGaussianInitialProfile S ab) ≤ 2 * k := by
  let l (q : Fin k) : ForrelationGaussianSite N k := (q.castSucc, (ab q).1.val)
  let r (q : Fin k) : ForrelationGaussianSite N k := (q.succ, (ab q).2.val)
  let D := (Finset.univ.image l) ∪ (Finset.univ.image r)
  have hl (q : Fin k) (i : Fin N) :
      forrelationGaussianInitialProfile S ab q (Sum.inl i) ≠ .cdf ↔ i = (ab q).1.val := by
    by_cases h : i = (ab q).1.val <;> simp [forrelationGaussianInitialProfile, h]
  have hr (q : Fin k) (i : Fin N) :
      forrelationGaussianInitialProfile S ab q (Sum.inr i) ≠ .cdf ↔ i = (ab q).2.val := by
    by_cases h : i = (ab q).2.val <;> simp [forrelationGaussianInitialProfile, h]
  have he (z : ForrelationGaussianSite N k) : (forrelationGaussianInitialProfile S ab).mark z ↔ z ∈ D := by
    obtain ⟨j, i⟩ := z
    simp only [D, l, r, ForrelationGaussianProfile.mark, ForrelationGaussianProfile.leftMark,
      ForrelationGaussianProfile.rightMark, hl, hr, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨q, hq, hi⟩ | ⟨q, hq, hi⟩)
      · exact Or.inl ⟨q, hq, hi.symm⟩
      · exact Or.inr ⟨q, hq, hi.symm⟩
    · rintro (⟨q, hq, hi⟩ | ⟨q, hq, hi⟩)
      · exact Or.inl ⟨q, hq, hi.symm⟩
      · exact Or.inr ⟨q, hq, hi.symm⟩
  unfold forrelationGaussianMarkedCount
  simp_rw [he]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h := (Finset.card_union_le (Finset.univ.image l) (Finset.univ.image r)).trans
    (add_le_add Finset.card_image_le Finset.card_image_le)
  simpa only [D, Nat.cast_id, Finset.card_univ, Fintype.card_fin, two_mul] using h

/-- Claim 5.9's bound on the number of type I steps from the initial profile. -/
theorem forrelation_gaussian_initial_leaf_typeI_le {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)) :
    forrelationGaussianPathTypeICount (forrelationGaussianInitialProfile S ab) path ≤ 2 * k := by
  have ⟨_, _, hb, _⟩ := forrelation_gaussian_path_accounting (forrelation_gaussian_leaf_paths_valid S _ path hp)
  have hm := active_le_marked (forrelationGaussianInitialProfile S ab)
  have hc := forrelation_gaussian_initial_marked_count_le S ab
  omega

/-- Claim 5.9's total derivative order bound. With `k` rows, the paper has `k + 1` blocks. -/
theorem forrelation_gaussian_initial_leaf_order_le {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)) :
    forrelationGaussianTotalOrder
      (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) ≤ 2 * k := by
  have ⟨_, _, hb⟩ := forrelation_gaussian_path_count_balance (forrelation_gaussian_leaf_paths_valid S _ path hp)
  have h₀ := initial_order_zero S ab
  have h₁ := active_le_marked (forrelationGaussianInitialProfile S ab)
  have h₂ := forrelation_gaussian_initial_marked_count_le S ab
  omega

private theorem factor_abs_le_order {k : ℕ} (g : ForrelationGaussianFactor) (hg : g.order ≤ 2 * k)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |g.value t x| ≤ (4 * ((k : ℝ) + 1)) ^ g.order := by
  let C : ℝ := 4 * ((k : ℝ) + 1)
  have hC : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow (n : ℕ) (hn : n ≤ 2 * k) : (n : ℝ) ^ ((n : ℝ) / 2) ≤ C ^ n := by
    have hcast : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ C ^ ((n : ℝ) / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ ≤ C ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = _ := Real.rpow_natCast C n
  refine (g.abs_le_bound ht x).trans ?_
  cases g with
  | cdf => exact le_rfl
  | density n => exact hpow n hg
  | kernel n => exact hpow n hg

/-- The sum of the derivative orders controls the marked Gaussian factors along a leaf. -/
theorem forrelation_gaussian_initial_leaf_factors_abs_le {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (S : Fin (k + 1) → Finset (Fin N))
    (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q) (ab : (q : Fin k) → ForrelationLinkChoice S q)
    (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab))
    (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    |forrelationGaussianLeafFactors H t
      (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path) record| ≤
      (4 * ((k : ℝ) + 1)) ^ (2 * k) := by
  let f := forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path
  let C : ℝ := 4 * ((k : ℝ) + 1)
  have hC : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have htotal : forrelationGaussianTotalOrder f ≤ 2 * k := forrelation_gaussian_initial_leaf_order_le S ab path hp
  have hs (q : Fin k) (a : Fin N ⊕ Fin N) : (f q a).order ≤ 2 * k := by
    refine le_trans ?_ htotal
    unfold forrelationGaussianTotalOrder
    exact Finset.single_le_sum (f := fun c : Fin k × (Fin N ⊕ Fin N) => (f c.1 c.2).order)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (q, a))
  have hrow (q : Fin k) :
      |forrelationGaussianMarkedRowFactors H t f q (record q)| ≤ C ^ (∑ a, (f q a).order) := by
    unfold forrelationGaussianMarkedRowFactors forrelationGaussianFactorProduct
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ a ∈ Finset.univ.filter (fun a => f q a ≠ .cdf), C ^ (f q a).order :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun a _ => factor_abs_le_order (f q a) (hs q a) (ht q) _)
      _ = ∏ a, C ^ (f q a).order := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro a _
        by_cases ha : f q a = .cdf <;> simp [ha, ForrelationGaussianFactor.order]
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  change |forrelationGaussianLeafFactors H t f record| ≤ C ^ (2 * k)
  unfold forrelationGaussianLeafFactors
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ q, C ^ (∑ a, (f q a).order) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun q _ => hrow q)
    _ = C ^ forrelationGaussianTotalOrder f := by
      rw [Finset.prod_pow_eq_pow_sum, forrelationGaussianTotalOrder, Fintype.sum_prod_type]
    _ ≤ _ := pow_le_pow_right₀ hC htotal

end
end
end QuantumMachineLearning.Papers.MassiveData26
