module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessPhysicalNet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Explicit budgets for the finite-input process learner

A logarithmic bound on the candidate count controls all three sampling
parameters. A square input-record size absorbs the dependence of the
gate-net radius on the record size.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

noncomputable section
@[expose] public section

/-- The local gate-net radius used for a record with t² inputs. -/
def processNetRadius (p t : ℕ) : ℝ := 1 / (512 * (t : ℝ) ^ 2 * ((p : ℝ) + 1))

/-- An upper bound on log cardinality per unit of the square-root record size. -/
def processNetLogGrowth (w p : ℕ) : ℝ :=
  (p : ℝ) * (2 * w + 256 * (1027 + (p : ℝ)))

/-- The logarithmic size used to choose the search depth and the quantum blocks. -/
def processNetLogBudget (w p t : ℕ) : ℝ :=
  (p : ℝ) * (2 * Real.log w + 256 * (Real.log 1024 + 2 * Real.log t + Real.log ((p : ℝ) + 1)))

/-- The physical net with the chosen local radius has a logarithmic size bound. -/
theorem processNet_log_card_le_budget {w p t k : ℕ} (hw : 0 < w) (ht : 0 < t) (hk : 0 < k)
    (hCard : (k : ℝ) ≤ (((w : ℝ) ^ 2) * (2 / processNetRadius p t) ^ (256 : ℕ)) ^ p) :
    Real.log (k : ℝ) ≤ processNetLogBudget w p t := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have htPos : (0 : ℝ) < t := by exact_mod_cast ht
  have hRadius : 2 / processNetRadius p t = 1024 * (t : ℝ) ^ 2 * ((p : ℝ) + 1) := by
    unfold processNetRadius
    field_simp
    ring
  rw [hRadius] at hCard
  have hLog := Real.log_le_log (show (0 : ℝ) < k by exact_mod_cast hk) hCard
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hLog
  simpa [processNetLogBudget] using hLog

/-- The coarse linear bound controls the choice of the input-record length. -/
theorem processNet_log_budget_le_growth {w p t : ℕ} (hw : 0 < w) (ht : 0 < t) :
    processNetLogBudget w p t ≤ processNetLogGrowth w p * t := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htPos : (0 : ℝ) < t := by linarith
  unfold processNetLogBudget
  calc
    _ ≤ (p : ℝ) * (2 * w + 256 * (1024 + 2 * t + ((p : ℝ) + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [Real.log_le_sub_one_of_pos hwR, Real.log_le_sub_one_of_pos htPos,
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1024 by norm_num),
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < (p : ℝ) + 1 by positivity)]
    _ ≤ processNetLogGrowth w p * t := by
      unfold processNetLogGrowth
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith only [mul_nonneg (show 0 ≤ 2 * (w : ℝ) + 256 * (1025 + (p : ℝ)) by positivity)
        (sub_nonneg.mpr htR)]

/-- The logarithmic candidate count also obeys the coarse bound used for input sampling. -/
theorem processNet_log_card_le {w p t k : ℕ} (hw : 0 < w) (ht : 0 < t) (hk : 0 < k)
    (hCard : (k : ℝ) ≤ (((w : ℝ) ^ 2) * (2 / processNetRadius p t) ^ (256 : ℕ)) ^ p) :
    Real.log (k : ℝ) ≤ processNetLogGrowth w p * t :=
  (processNet_log_card_le_budget hw ht hk hCard).trans (processNet_log_budget_le_growth hw ht)

/-- The compatibility block uses this many copies of the input record. -/
def processCompatibilityCopies (L : ℝ) : ℕ := ⌈128 * (20 + L)⌉₊ + 1

/-- The binary subset test uses this many compatibility blocks. -/
def processSubsetCopies (D : ℕ) (L δ : ℝ) : ℕ :=
  ⌈200 * ((D : ℝ) + 1) ^ 2 * (8 + L + 2 * (((D : ℝ) + 1) / δ))⌉₊ + 1

/-- Given an upper bound on log candidate count, the selected block
budgets suffice for every candidate set below that bound. -/
theorem processSearch_copy_budget {k D : ℕ} (hk : 0 < k) {L δ : ℝ} (hδ : 0 < δ)
    (hL : Real.log (k : ℝ) ≤ L) (hD : 2 * L ≤ D) :
    let d := Nat.clog 2 k
    let η := δ / ((d : ℝ) + 1)
    let u := 1 / (10 * ((d : ℝ) + 1))
    d ≤ D ∧
    128 * Real.log (20 * (k : ℝ)) ≤ (processCompatibilityCopies L : ℝ) ∧
    (2 / u ^ 2) * Real.log (8 * (k : ℝ) / η ^ 2) ≤ (processSubsetCopies D L δ : ℝ) := by
  dsimp only
  let d := Nat.clog 2 k
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < k := by linarith
  have hL0 : 0 ≤ L := (Real.log_nonneg hkR).trans hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  have hd : d ≤ D := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hlog : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ D) := by
      rw [Real.log_pow]
      have h := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg D)
      linarith
    exact_mod_cast (Real.log_le_log_iff hkPos (by positivity)).mp hlog
  have hdR : (d : ℝ) ≤ D := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have hD1 : 0 < (D : ℝ) + 1 := by positivity
  refine ⟨hd, ?_, ?_⟩
  · have hlog : Real.log (20 * (k : ℝ)) ≤ 20 + L := by
      rw [Real.log_mul (by norm_num) hkPos.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num)]
    unfold processCompatibilityCopies
    exact (mul_le_mul_of_nonneg_left hlog (by norm_num)).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  · change (2 / (1 / (10 * ((d : ℝ) + 1))) ^ 2) *
      Real.log (8 * (k : ℝ) / (δ / ((d : ℝ) + 1)) ^ 2) ≤ _
    have harg : 8 * (k : ℝ) / (δ / ((d : ℝ) + 1)) ^ 2 =
        8 * (k : ℝ) * (((d : ℝ) + 1) / δ) ^ 2 := by
      field_simp
    have hlog : Real.log (8 * (k : ℝ) / (δ / ((d : ℝ) + 1)) ^ 2) ≤
        8 + L + 2 * (((D : ℝ) + 1) / δ) := by
      rw [harg, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hkPos.ne', Real.log_pow]
      have hdiv := div_le_div_of_nonneg_right (show (d : ℝ) + 1 ≤ (D : ℝ) + 1 by linarith) hδ.le
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num),
        Real.log_le_sub_one_of_pos (div_pos hd1 hδ)]
    have hfactor : (2 / (1 / (10 * ((d : ℝ) + 1))) ^ 2) = 200 * ((d : ℝ) + 1) ^ 2 := by
      field_simp
      ring
    rw [hfactor]
    unfold processSubsetCopies
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
    have hsq : ((d : ℝ) + 1) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ hd1.le (by linarith) _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      (by positivity)).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))

/-- The same logarithmic candidate count bounds the input sampling error. -/
theorem processInput_tail_budget {k m : ℕ} (hk : 0 < k) {ε δ L : ℝ} (hδ : 0 < δ)
    (hL : Real.log (k : ℝ) ≤ L) (hm : L + 2 / δ ≤ (m : ℝ) * ε ^ 2 / 8) :
    (k : ℝ) * (2 * Real.exp (-(m : ℝ) * (ε / 2) ^ 2 / 2)) ≤ δ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log (2 * (k : ℝ) / δ) ≤ L + 2 / δ := by
    rw [← div_mul_eq_mul_div, Real.log_mul (by positivity) hkR.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / δ by positivity)]
  have hExp := Real.exp_le_exp.mpr (show -(m : ℝ) * (ε / 2) ^ 2 / 2 ≤
      -Real.log (2 * (k : ℝ) / δ) by nlinarith [hlog.trans hm])
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hExp
  calc
    _ ≤ (k : ℝ) * (2 * (2 * (k : ℝ) / δ)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num)) hkR.le
    _ = _ := by field_simp

open QuantumMachineLearning.Papers.ImprovedQuantumData20 (ThresholdSearchTree)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

/-- The square root of the chosen input-record length. -/
def processInputSide (w p : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈8 * (processNetLogGrowth w p + 4 / δ + 1) / ε ^ 2⌉₊ + 1

/-- A finite-input version of the process-learning upper bound, with an
explicit polynomial query budget in the wire count, gate count, and
inverse error and failure tolerances. -/
theorem learn_twoQubitProcessWord_polynomial
    {Wire S A X : Type} [Fintype Wire] [DecidableEq Wire] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (e : (Wire → Bool) ≃ S × A) (zero : A) (hw : 0 < Fintype.card Wire)
    {p : ℕ} (fallbackWord : Fin p → TwoQubitProcessGate Wire)
    (law : FinDist X) (input : X → MState S)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let t := processInputSide (Fintype.card Wire) p ε δ
    let m := t ^ 2
    let L := processNetLogBudget (Fintype.card Wire) p t
    let D := ⌈2 * L⌉₊
    let n := processCompatibilityCopies L
    let q := processSubsetCopies D L (δ / 2)
    open scoped Classical in
    ∃ (k : ℕ) (net : Fin k → Fin p → TwoQubitProcessGate Wire)
      (T : (Fin m → X) → ThresholdSearchTree (Fin n → Fin m → S) (Fin k) q
        (Nat.clog 2 (Fintype.card (Fin k)))),
        (∀ record path, (T record).copiesUsed path * (n * m) ≤ D * q * n * m) ∧
        ∀ G : Fin p → TwoQubitProcessGate Wire,
          let actual := fun x => processWordOutput e zero (List.ofFn G) (input x)
          let candidate := fun j x => processWordOutput e zero (List.ofFn (net j)) (input x)
          (∑ record, law.probOf record *
            (T record).eventWeight ((MState.piProd (fun i => actual (record i))).npow n)
              (fun j => ε ≤ law.expect (fun x => TrDistance (actual x) (candidate j x)))) ≤ δ := by
  classical
  dsimp only
  let w := Fintype.card Wire
  let g := processNetLogGrowth w p
  let t := processInputSide w p ε δ
  let m := t ^ 2
  let r := processNetRadius p t
  let L := processNetLogBudget w p t
  let D := ⌈2 * L⌉₊
  let n := processCompatibilityCopies L
  let q := processSubsetCopies D L (δ / 2)
  have ht : 0 < t := Nat.succ_pos _
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htPos : (0 : ℝ) < t := by linarith
  have hm : 0 < m := pow_pos ht _
  have hmR : (m : ℝ) = (t : ℝ) ^ 2 := Nat.cast_pow t 2
  have hsq : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - 1)]
  have hg : 0 ≤ g := by dsimp [g, processNetLogGrowth]; positivity
  have hδHalf : 0 < δ / 2 := by positivity
  have hδHalf₁ : δ / 2 ≤ 1 := by linarith
  have hbudget : 8 * (g + 4 / δ + 1) ≤ (t : ℝ) * ε ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hε)).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hsampleCoarse : g * (t : ℝ) + 2 / (δ / 2) ≤ (m : ℝ) * ε ^ 2 / 8 := by
    have h := mul_le_mul_of_nonneg_right hbudget htPos.le
    have hc : (4 / δ) * (1 : ℝ) ≤ (4 / δ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_left htR (by positivity)
    have hdiv : (2 : ℝ) / (δ / 2) = 4 / δ := by field_simp; norm_num
    rw [hdiv, hmR]
    nlinarith only [h, hc, htPos.le]
  have hsample : L + 2 / (δ / 2) ≤ (m : ℝ) * ε ^ 2 / 8 :=
    (add_le_add (processNet_log_budget_le_growth hw ht) le_rfl).trans hsampleCoarse
  have hmean : 2 ≤ (m : ℝ) * (ε / 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hbudget htPos.le
    have hg' := mul_nonneg hg htPos.le
    have hδ' : 0 ≤ (4 / δ) * (t : ℝ) := by positivity
    rw [hmR]
    nlinarith only [h, hg', hδ', htR]
  have hr : 0 < r := by dsimp [r, processNetRadius]; positivity
  have hr₁ : r ≤ 1 / 2 := by
    unfold r processNetRadius
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ (p : ℝ) + 1 by positivity)
    nlinarith
  have hnear : (p : ℝ) * r ≤ (1 / 512 : ℝ) / (m : ℝ) := by
    rw [hmR]
    dsimp [r, processNetRadius]
    have h := (div_le_div_of_nonneg_right
      (show (p : ℝ) / ((p : ℝ) + 1) ≤ 1 by
        apply (div_le_one (by positivity)).mpr
        linarith)
      (show 0 ≤ 512 * (t : ℝ) ^ 2 by positivity))
    convert h using 1 <;> field_simp
  obtain ⟨k, net, hk, hCard, hLearn⟩ :=
    learn_twoQubitProcessWord e zero hm fallbackWord law input hr hr₁ hnear hε hδHalf hδHalf₁ hmean
  have hL : Real.log (k : ℝ) ≤ L := processNet_log_card_le_budget hw ht hk hCard
  obtain ⟨hd, hn, hq⟩ := processSearch_copy_budget hk hδHalf hL (Nat.le_ceil (2 * L))
  obtain ⟨T, hCalls, hErr⟩ := hLearn
    (show 0 < n from Nat.succ_pos _) (show 0 < q from Nat.succ_pos _) hn
    (by simpa only [Fintype.card_fin] using hq)
  refine ⟨k, net, T, ?_, fun G => ?_⟩
  · intro record path
    rw [hCalls]
    have hd' : Nat.clog 2 (Fintype.card (Fin k)) ≤ D := by
      simpa only [Fintype.card_fin] using hd
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd'))
  · exact (hErr G).trans (by linarith only [processInput_tail_budget hk hδHalf hL hsample])

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
