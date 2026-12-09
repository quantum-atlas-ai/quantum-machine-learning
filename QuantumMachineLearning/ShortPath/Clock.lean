module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import QuantumMachineLearning.ShortPath.FiniteLaw

@[expose] public section

/-!
-/

set_option autoImplicit false

namespace ShortPath

/-- Candidate j is stored as the zero-based index j−1. -/
def guess {E : ℕ} (j : Fin E) : ℕ := j.val + 1

/-- All guesses, attempts, and Grover slots in the padded clock are public. -/
abbrev Slots (E K : ℕ) := Fin E × Fin 64 × Fin K

/-- The padded clock charges all candidates and all attempts, including rejected runs. -/
theorem clock_slots (E K : ℕ) : Fintype.card (Slots E K) = E * 64 * K := by
  simp [Slots, mul_assoc]

/-- The public clock rounds up to a minimal binary power with less than
factor-two overhead. -/
theorem public_binary_clock (target : ℝ) (ht : 1 < target) :
    ∃ h : ℕ, target ≤ (2 : ℝ) ^ h ∧ (2 : ℝ) ^ h < 2 * target ∧
      ∀ i < h, (2 : ℝ) ^ i < target := by
  have hex : ∃ h : ℕ, target ≤ (2 : ℝ) ^ h :=
    (pow_unbounded_of_one_lt target (by norm_num : (1 : ℝ) < 2)).imp fun _ hp => hp.le
  let h := Nat.find hex
  have hb : target ≤ (2 : ℝ) ^ h := Nat.find_spec hex
  have hmin (i : ℕ) (hi : i < h) : (2 : ℝ) ^ i < target :=
    lt_of_not_ge (Nat.find_min hex hi)
  have hpos : 0 < h := by
    by_contra hn
    have hzero : h = 0 := by omega
    simp [hzero] at hb
    linarith
  have hrec : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ h by omega)] using pow_succ (2 : ℝ) (h - 1)
  exact ⟨h, hb, by rw [hrec]; linarith [hmin (h - 1) (by omega)], hmin⟩

/-- Run every scheduled slot, replacing the slots after the enabled prefix with identity. -/
def paddedLoop {S : Type*} (active : ℕ) (step : S → S) (init : S) : ℕ → S
  | 0 => init
  | t + 1 =>
    let state := paddedLoop active step init t
    if t < active then step state else state

/-- The padded execution has exactly the behavior of its active prefix. -/
theorem paddedLoop_eq {S : Type*} (active : ℕ) (step : S → S) (init : S) (K : ℕ) :
    paddedLoop active step init K = (step^[min K active]) init := by
  induction K with
  | zero => simp [paddedLoop]
  | succ t ih =>
    rw [paddedLoop, ih]
    by_cases ht : t < active
    · simp only [ht, ite_true, min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht),
        Function.iterate_succ_apply']
    · have h₁ : active ≤ t := by omega
      have h₂ : active ≤ t + 1 := by omega
      simp only [ht, ite_false, min_eq_right h₁, min_eq_right h₂]

/-- Every positive feasible optimum has an index in the public candidate range. -/
theorem guess_exists (E M : ℕ) (hM₀ : 0 < M) (hME : M ≤ E) :
    ∃ j : Fin E, guess j = M := by
  exact ⟨⟨M - 1, by omega⟩, by simp [guess]; omega⟩

/-- Only feasible reports that pass both the public shift and true score checks
enter the final comparison. The fallback is always retained. -/
noncomputable def verified {X : Type*} [DecidableEq X] {E : ℕ}
    (shift : ℝ) (feasible : X → Bool) (score : X → ℕ) (fallback : X)
    (reports : Fin E → Fin 64 → Option X) : Finset X := by
  classical
  exact insert fallback (((Finset.univ : Finset (Fin E × Fin 64)).filter
    fun p => shift < (guess p.1 : ℝ)).biUnion fun p =>
      ((reports p.1 p.2).toFinset).filter fun x => feasible x ∧ guess p.1 ≤ score x)

/-- The rescored maximum is feasible for arbitrary reports, even on wrong branches. -/
theorem verified_feasible {X : Type*} [DecidableEq X] {E : ℕ}
    (s : ℝ) (valid : X → Bool) (score : X → ℕ) (x₀ : X)
    (reports : Fin E → Fin 64 → Option X) (h₀ : valid x₀ = true) :
    ∀ x ∈ verified s valid score x₀ reports, valid x = true := by
  classical
  intro x hx
  simp only [verified, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨p, _, _, hv, _⟩
  · exact h₀
  · exact hv

/-- The fixed-clock wrapper returns a feasible maximum, and a correct-guess hit
forces that maximum to be the true optimum regardless of all other reports. -/
theorem fixed_clock_coverage {X : Type*} [DecidableEq X] {E : ℕ}
    (s : ℝ) (valid : X → Bool) (score : X → ℕ) (x₀ : X)
    (reports : Fin E → Fin 64 → Option X) (M : ℕ) (h₀ : valid x₀ = true)
    (hM₀ : 0 < M) (hME : M ≤ E) (hs : s < (M : ℝ))
    (hmax : ∀ x, valid x = true → score x ≤ M) :
    ∃ j : Fin E, guess j = M ∧ ∃ out ∈ verified s valid score x₀ reports,
      valid out = true ∧ (∀ x ∈ verified s valid score x₀ reports, score x ≤ score out) ∧
      ((∃ t : Fin 64, ∃ x, reports j t = some x ∧ valid x = true ∧ M ≤ score x) →
        score out = M) := by
  classical
  obtain ⟨j, hj⟩ := guess_exists E M hM₀ hME
  have hne : (verified s valid score x₀ reports).Nonempty :=
    ⟨x₀, by simp [verified]⟩
  obtain ⟨out, hout, hbest⟩ := Finset.exists_max_image _ score hne
  have hv := verified_feasible s valid score x₀ reports h₀ out hout
  refine ⟨j, hj, out, hout, hv, hbest, ?_⟩
  rintro ⟨t, x, hrep, hx, hscore⟩
  have hmem : x ∈ verified s valid score x₀ reports := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr
      ⟨(j, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj] using hs⟩,
        Finset.mem_filter.mpr ⟨by simp [hrep], hx, by simpa [hj] using hscore⟩⟩
  exact le_antisymm (hmax out hv) (hscore.trans (hbest x hmem))

/-- Either arm of the mixed readout, followed by acceptance, provides a
one-attempt success probability of at least 1/16. -/
theorem mixed_attempt (accept direct grover : ℝ)
    (ha : 1 / 2 ≤ accept) (hd : 0 ≤ direct) (hg : 0 ≤ grover)
    (hbranch : 1 / 4 ≤ direct ∨ 1 / 4 ≤ grover) :
    1 / 16 ≤ accept * (direct / 2 + grover / 2) := by
  have hm : 1 / 8 ≤ direct / 2 + grover / 2 := by rcases hbranch with hh | hh <;> linarith
  calc
    1 / 16 = (1 / 2 : ℝ) * (1 / 8) := by norm_num
    _ ≤ _ := mul_le_mul ha hm (by norm_num) (by linarith)

/-- A uniform conditional miss bound gives the same all-miss estimate as
independent restarts. The error is charged to the whole output distribution. -/
theorem fixed_restarts (miss : ℕ → ℝ) (actual : ℝ)
    (hinit : miss 0 ≤ 1) (hstep : ∀ t < 64, miss (t + 1) ≤ miss t * (15 / 16))
    (herror : 1 - miss 64 - 1 / 10 ≤ actual) :
    2 / 3 ≤ actual := by
  have hind : ∀ t ≤ 64, miss t ≤ (15 / 16 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using hinit
    | succ t ih =>
      intro ht
      rw [pow_succ]
      exact (hstep t (by omega)).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num))
  have hp : (15 / 16 : ℝ) ^ (64 : ℕ) < 1 / 16 := by norm_num
  linarith [hind 64 le_rfl]

/-- In the actual joint distribution of candidate reports, arbitrary wrong
guesses preserve the success mass of the correct guess after rescoring. -/
theorem fixed_clock_mass {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (p : FiniteLaw Ω) (E M : ℕ) (s : ℝ) (valid : X → Bool) (score : X → ℕ)
    (x₀ : X) (reports : Ω → Fin E → Fin 64 → Option X) (h₀ : valid x₀ = true)
    (hpos : 0 < M) (hME : M ≤ E) (hs : s < (M : ℝ))
    (hmax : ∀ x, valid x = true → score x ≤ M)
    (hgood : ∀ j : Fin E, guess j = M →
      2 / 3 ≤ chance p (fun ω => ∃ t : Fin 64, ∃ x,
        reports ω j t = some x ∧ valid x = true ∧ M ≤ score x)) :
    2 / 3 ≤ chance p (fun ω => ∃ out ∈ verified s valid score x₀ (reports ω),
      valid out = true ∧ score out = M ∧
        ∀ x ∈ verified s valid score x₀ (reports ω), score x ≤ score out) := by
  obtain ⟨j, hj⟩ := guess_exists E M hpos hME
  refine (hgood j hj).trans (chance_mono p ?_)
  intro ω hhit
  obtain ⟨k, hk, out, hout, hvalid, hbest, hcorrect⟩ :=
    fixed_clock_coverage s valid score x₀ (reports ω) M h₀ hpos hME hs hmax
  have heq : j = k := Fin.ext (by unfold guess at hj hk; omega)
  subst k
  exact ⟨out, hout, hvalid, hcorrect hhit, hbest⟩

end ShortPath
