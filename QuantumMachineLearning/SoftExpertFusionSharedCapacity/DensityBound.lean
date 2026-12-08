module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MarkedFibers
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.RandomMarks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support density and Walsh score range

The density inequalities produce an actual ownership assignment. Uniform
mark averaging yields the upper control on the total coefficient mass of
every mixed-order polynomial with the prescribed support. The constant
below uses fair marks at all orders.

-/

open scoped BigOperators
namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- A density bound on every subfamily gives an actual owner bit of bounded load. -/
public theorem density_owner {n : ℕ} (hn : 0 < n) (edges : Finset (Finset (Fin n))) (a : ℕ)
    (hd : ∀ F : Finset {e // e ∈ edges}, F.card ≤ (F.biUnion fun e => e.val).card * a) :
    ∃ owner : Finset (Fin n) → Fin n, (∀ e ∈ edges, owner e ∈ e) ∧
      ∀ v, (edges.filter fun e => owner e = v).card ≤ a := by
  classical
  obtain ⟨assign, hinj, hm⟩ :=
    (bounded_assignment_iff (fun e : {e // e ∈ edges} => e.val) a).mp hd
  let owner (e : Finset (Fin n)) : Fin n := if h : e ∈ edges then (assign ⟨e,h⟩).1 else ⟨0, hn⟩
  have own (e : Finset (Fin n)) (he : e ∈ edges) : owner e = (assign ⟨e,he⟩).1 := by
    simp [owner, he]
  refine ⟨owner, fun e he => (own e he) ▸ hm ⟨e,he⟩, ?_⟩
  intro v
  let F := edges.filter fun e => owner e = v
  let emb (e : F) : {e // e ∈ edges} := ⟨e.val, (Finset.mem_filter.mp e.2).1⟩
  let slot (e : F) := (assign (emb e)).2
  have hi : Function.Injective slot := by
    intro e f eq
    have e1 : (assign (emb e)).1 = v := (own e.val (emb e).2).symm.trans (Finset.mem_filter.mp e.2).2
    have f1 : (assign (emb f)).1 = v := (own f.val (emb f).2).symm.trans (Finset.mem_filter.mp f.2).2
    have h := hinj (Prod.ext (e1.trans f1.symm) eq)
    exact Subtype.ext (congrArg (fun t : {t // t ∈ edges} => t.val) h)
  change F.card ≤ a
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective slot hi

/-- On any positive ambient dimension, every signed coefficient array satisfies the
support-density upper bound on its column relaxation. Every hypothesis concerns input
geometry, the allowed coefficients or the actual range on legal sign assignments. -/
public theorem density_width {n k : ℕ} (hn : 0 < n) (edges : Finset (Finset (Fin n)))
    (z : Finset (Fin n) → ℝ) (a : ℕ)
    (degree : ∀ e ∈ edges, e.card ≤ k)
    (density : ∀ F : Finset {e // e ∈ edges}, F.card ≤ (F.biUnion fun e => e.val).card * a)
    (mid W : ℝ) (hW : 0 ≤ W) (vertices : ∀ x : Fin n → ℝ, (∀ i, x i = 1 ∨ x i = -1) →
      multilinear edges id z x ∈ Set.Icc (mid-W) (mid+W)) :
    (∑ e ∈ edges, |z e|) ≤ (2:ℝ)^k * (Real.sqrt a * 3^k) * (2*(k:ℝ)^2*W) := by
  classical
  obtain ⟨owner, ho, load⟩ := density_owner hn edges a density
  let C := (Real.sqrt a * (3:ℝ)^k) * (2*(k:ℝ)^2*W)
  have hpoint (M : Finset (Fin n)) :
      (∑ e ∈ edges, if e ∩ M = {owner e} then |z e| else 0) ≤ C :=
    isolated_charge_le edges z M a owner degree load mid W hW vertices
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun M _ => hpoint M
  rw [sum_unique_marks edges z owner ho] at hsum
  have hmean : (∑ e ∈ edges, (2:ℝ)^(n-e.card) * |z e|) ≤ (2:ℝ)^n * C := by
    simpa using hsum
  have hpow (e : Finset (Fin n)) (he : e ∈ edges) :
      (2:ℝ)^n ≤ 2^k * (2:ℝ)^(n-e.card) := by
    have hcard : e.card ≤ n := by simpa using Finset.card_le_univ e
    have hd := degree e he
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (mul_le_mul_iff_of_pos_left (pow_pos (by norm_num : (0:ℝ) < 2) n)).mp
  calc
    (2:ℝ)^n * (∑ e ∈ edges, |z e|) ≤ 2^k * ∑ e ∈ edges, 2^(n-e.card) * |z e| := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpow e he) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity : (0:ℝ) ≤ 2^k)
    _ = _ := by dsimp [C]; ring

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
