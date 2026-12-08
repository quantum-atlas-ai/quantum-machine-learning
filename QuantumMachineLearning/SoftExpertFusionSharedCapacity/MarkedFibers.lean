module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MarkedWidth
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.WalshMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed fibers of the uniquely marked interactions

Each surviving interaction belongs to exactly one marked vertex. The other
vertices in that interaction are unmarked. One common parameter setting can
therefore optimize all fiber signs simultaneously.

-/

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Actual edges whose only marked bit is v. -/
@[expose] public def markFiber {n : ℕ} (edges : Finset (Finset (Fin n)))
    (M : Finset (Fin n)) (v : Fin n) : Finset (Finset (Fin n)) :=
  edges.filter fun e => e ∩ M = {v}

/-- Coefficient of the marked bit in the single-mark projection at a fixed unmarked sign word. -/
@[expose] public noncomputable def fiberScore {n : ℕ} (edges : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (M : Finset (Fin n)) (v : Fin n) (s : Word n) : ℝ :=
  ∑ e ∈ markFiber edges M v, z e * ∏ i ∈ e.erase v, fairSign (s i)

/-- The singleton intersection certifies both incidences. -/
private theorem singleton_mark_mem {n : ℕ} {e M : Finset (Fin n)} {v : Fin n}
    (h : e ∩ M = {v}) : v ∈ e ∧ v ∈ M := Finset.mem_inter.mp (by simp [h])

/-- Erasing the marked bit preserves all coefficient squares, because the remaining
character determines its original edge. This applies the moment theorem to the actual fiber. -/
public theorem fiber_absolute_lower {n k : ℕ} (edges : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (M : Finset (Fin n)) (v : Fin n)
    (hk : ∀ e ∈ edges, e.card ≤ k) :
    Real.sqrt (∑ e ∈ markFiber edges M v, (z e)^2) / (3:ℝ)^k ≤
      𝔼 s, |fiberScore edges z M v s| := by
  classical
  let F := markFiber edges M v
  let tails := F.image (fun e => e.erase v)
  have hr (e : Finset (Fin n)) (he : e ∈ F) : insert v (e.erase v) = e :=
    Finset.insert_erase (singleton_mark_mem (Finset.mem_filter.mp he).2).1
  have hinj : Set.InjOn (fun e : Finset (Fin n) => e.erase v) ↑F := by
    intro a ha b hb eq
    exact (hr a ha).symm.trans ((congrArg (insert v) eq).trans (hr b hb))
  have hkt (t : Finset (Fin n)) (ht : t ∈ tails) : t.card ≤ k := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.card_le_card (Finset.erase_subset ..)).trans
      (hk e (Finset.mem_filter.mp he).1)
  have reindex (f : Finset (Fin n) → ℝ) :
      ∑ t ∈ tails, f t = ∑ e ∈ F, f (e.erase v) := Finset.sum_image hinj
  have hsq : (∑ t ∈ tails, z (insert v t)^2) = ∑ e ∈ F, (z e)^2 := by
    rw [reindex]
    exact Finset.sum_congr rfl fun e he => by rw [hr e he]
  have hscore (s : Word n) : (∑ t ∈ tails, z (insert v t) * ∏ i ∈ t, fairSign (s i)) =
      fiberScore edges z M v s := by
    rw [reindex]
    exact Finset.sum_congr rfl fun e he => by rw [hr e he]
  simpa only [hsq, hscore] using sparse_absolute_lower n k tails (fun t => z (insert v t)) hkt

/-- A single legal sign table attains the sum of the absolute fiber responses for each
fixed unmarked sign word. Hence the sum is controlled by the original vertex range. -/
public theorem fiber_sum_le {n k : ℕ} (edges : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (M : Finset (Fin n))
    (hk : ∀ e ∈ edges, e.card ≤ k) (mid W : ℝ) (hW : 0 ≤ W)
    (hvertex : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
      multilinear edges id z x ∈ Set.Icc (mid-W) (mid+W)) (s : Word n) :
    ∑ v ∈ M, |fiberScore edges z M v s| ≤ 2*(k:ℝ)^2*W := by
  classical
  let G := fun v => fiberScore edges z M v s
  let x (i : Fin n) := if i ∈ M then (if 0 ≤ G i then (1:ℝ) else -1) else fairSign (s i)
  have hx (i : Fin n) : x i = 1 ∨ x i = -1 := by
    by_cases hi : i ∈ M
    · by_cases h : 0 ≤ G i <;> simp [x, hi, h]
    · cases h : s i <;> simp [x, hi, fairSign, h]
  have hgain (v : Fin n) (hv : v ∈ M) : |G v| = x v * G v := by
    by_cases h : 0 ≤ G v
    · simp [x,hv,h,abs_of_nonneg h]
    · simp [x,hv,h,abs_of_neg (lt_of_not_ge h)]
  have H := single_mark_le edges id z M k hk mid W hW hvertex x hx
  apply le_trans _ ((le_abs_self _).trans H)
  change (∑ v ∈ M, |G v|) ≤ ∑ e ∈ edges, if (e ∩ M).card = 1 then z e * ∏ i ∈ e, x i else 0
  apply le_of_eq
  rw [Finset.sum_congr rfl hgain]
  simp only [G, fiberScore, markFiber, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (e ∩ M).card = 1
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    obtain ⟨hve,hvM⟩ := singleton_mark_mem hv
    simp only [hv, Finset.card_singleton, ite_true, Finset.singleton_inj]
    rw [Finset.sum_ite_eq, ite_eq_left hvM, ← Finset.mul_prod_erase e x hve]
    have hu : (∏ i ∈ e.erase v, x i) = ∏ i ∈ e.erase v, fairSign (s i) := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hne,hie⟩ := Finset.mem_erase.mp hi
      have him : i ∉ M := by
        intro h'
        have hi' := Finset.mem_inter.mpr ⟨hie,h'⟩
        rw [hv] at hi'
        exact hne (Finset.mem_singleton.mp hi')
      simp [x, him]
    rw [hu]
    ring
  · simp only [h, ite_false]
    apply Finset.sum_eq_zero
    intro v _
    exact ite_eq_right fun hv => h (Finset.card_eq_one.mpr ⟨v,hv⟩)

/-- Owners with load at most a pay at most sqrt(a) times the Euclidean coefficient length
inside each fiber, including when the fiber is empty. -/
private theorem owner_charge_le {n k : ℕ} (edges : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (M : Finset (Fin n)) (v : Fin n) (a : ℕ)
    (owner : Finset (Fin n) → Fin n) (hk : ∀ e ∈ edges, e.card ≤ k)
    (load : (edges.filter (fun e => owner e = v)).card ≤ a) :
    (∑ e ∈ (markFiber edges M v).filter (fun e => owner e = v), |z e|) ≤
      (Real.sqrt a * (3:ℝ)^k) * (𝔼 s, |fiberScore edges z M v s|) := by
  let F := markFiber edges M v
  let O := F.filter fun e => owner e = v
  have hcard : O.card ≤ a := (Finset.card_le_card (show O ⊆ edges.filter _ by
    intro e he
    obtain ⟨hF, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF).1, hv⟩)).trans load
  have hs : (∑ e ∈ O, (z e)^2) ≤ ∑ e ∈ F, (z e)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have hcs : (∑ e ∈ O, |z e|)^2 ≤ (O.card:ℝ) * ∑ e ∈ O, (z e)^2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq O (fun _ => (1:ℝ)) (fun e => |z e|)
  have h := hcs.trans (mul_le_mul (show (O.card:ℝ) ≤ (a:ℝ) by exact_mod_cast hcard)
    hs (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hf : (0:ℝ) ≤ ∑ e ∈ F, (z e)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : (∑ e ∈ O, |z e|) ≤ Real.sqrt a * Real.sqrt (∑ e ∈ F, (z e)^2) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rwa [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ a), Real.sq_sqrt hf]
  have h₂ := (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ) < 3) k)).mp
    (fiber_absolute_lower edges z M v hk)
  calc
    _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg a)
    _ = _ := by ring

/-- Total mass of uniquely marked edges assigned to their mark is controlled for each mask
by the original score half-range, the owner load and the order alone. -/
public theorem isolated_charge_le {n k : ℕ} (edges : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (M : Finset (Fin n)) (a : ℕ) (owner : Finset (Fin n) → Fin n)
    (hk : ∀ e ∈ edges, e.card ≤ k) (load : ∀ v, (edges.filter fun e => owner e = v).card ≤ a)
    (mid W : ℝ) (hW : 0 ≤ W) (hvertex : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
      multilinear edges id z x ∈ Set.Icc (mid-W) (mid+W)) :
    (∑ e ∈ edges, if e ∩ M = {owner e} then |z e| else 0) ≤
       (Real.sqrt a * (3:ℝ)^k) * (2*(k:ℝ)^2*W) := by
  classical
  have HID : (∑ v ∈ M, ∑ e ∈ (markFiber edges M v).filter (fun e => owner e = v), |z e|) =
      ∑ e ∈ edges, if e ∩ M = {owner e} then |z e| else 0 := by
    simp only [markFiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    have hrew (v : Fin n) :
        (if e ∩ M = {v} then if owner e = v then |z e| else 0 else 0) =
        (if owner e = v then if e ∩ M = {v} then |z e| else 0 else 0) := by
      by_cases h : owner e = v <;> simp [h]
    simp_rw [hrew]
    rw [Finset.sum_ite_eq]
    by_cases h : owner e ∈ M
    · simp [h]
    · have hn : e ∩ M ≠ {owner e} := fun eq => h (singleton_mark_mem eq).2
      simp [h,hn]
  rw [← HID]
  refine (Finset.sum_le_sum fun v _ => owner_charge_le edges z M v a owner hk (load v)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have swap :
      (∑ v ∈ M, 𝔼 s : Word n, |fiberScore edges z M v s|) =
        𝔼 s : Word n, ∑ v ∈ M, |fiberScore edges z M v s| := by
    simp only [Finset.expect, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [swap]
  exact (Finset.expect_le_expect (s := Finset.univ) fun s _ => fiber_sum_le edges z M hk mid W hW hvertex s).trans_eq (Fintype.expect_const _)

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
