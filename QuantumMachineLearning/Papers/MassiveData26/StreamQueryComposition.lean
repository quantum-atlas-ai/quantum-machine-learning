module

public import QuantumMachineLearning.Papers.MassiveData26.DiagonalPhaseChannel
public import Qatlib.Concepts.RawChannelWord.CptpWordBound.RawChannelWord
public import Qatlib.Papers.Dissipative15.Mixtures
import Mathlib.Tactic.Ring

/-!

# Composition of independent oracle sketches

This is the finite channel-word argument of Zhao et al., arXiv:2604.07639v2,
Theorem D.13. Each query uses its own record of the same length. The maps
between calls are arbitrary fixed channels on the circuit workspace.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor
open Qatlib.Foundations.PureStateMath (Operator)
open Qatlib.Papers.Dissipative15.Mixtures (convexChannel)

noncomputable section
@[expose] public section

/-- Conjugation by the diagonal phases for a vector of angles. -/
def oracleAngleChannel {D : ℕ} (angle : Fin D → ℝ) : QuantumChannel D D :=
  let U := diagonal fun i => phase (angle i)
  have hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    unfold U
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    change star (phase (angle i)) * phase (angle i) = 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_phase]
    norm_num
  ⟨conjBranch U, completelyPositive_conjBranch U, trace_conjBranch_unitary U hU⟩

/-- Mix the channels over a finite record law and discard the record. -/
def oracleChannelMean {D : ℕ} {X : Type} [Fintype X] (p : FinDist X)
    (C : X → QuantumChannel D D) : QuantumChannel D D :=
  ofPhyslib (convexChannel p.prob p.nonneg p.sum_one (fun x => toPhyslib (C x)))

@[simp] theorem oracleChannelMean_map {D : ℕ} {X : Type} [Fintype X] (p : FinDist X)
    (C : X → QuantumChannel D D) :
    (oracleChannelMean p C).map = ∑ x, (p.prob x : ℂ) • (C x).map := rfl

private theorem oracle_word_mean {D Q : ℕ} {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X)
    (step : Fin Q → X → QuantumChannel D D) :
    (oracleChannelMean (independentSampleLaw (fun _ : Fin Q => p))
      (fun record => run (List.ofFn fun j => step j (record j)))).map =
      (run (List.ofFn fun j => oracleChannelMean p (step j))).map := by
  induction Q with
  | zero =>
    simp [oracleChannelMean_map, independentSampleLaw, run]
  | succ q ih =>
    rw [oracleChannelMean_map, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (q + 1) => X)),
      Fintype.sum_prod_type, List.ofFn_succ]
    let rest (record : Fin q → X) := (run (List.ofFn fun j => step j.succ (record j))).map
    let restLaw := independentSampleLaw (fun _ : Fin q => p)
    let front (x : X) := (step 0 x).map
    have htail : (∑ record, (restLaw.prob record : ℂ) • rest record) =
        (run (List.ofFn fun j => oracleChannelMean p (step j.succ))).map := by
      simpa only [oracleChannelMean_map] using ih (fun j => step j.succ)
    have hterm (x : X) (w : Fin q → X) : (independentSampleLaw (fun _ : Fin (q + 1) => p)).prob
        (Fin.cons x w) = p.prob x * restLaw.prob w := by
      simp [restLaw, independentSampleLaw, Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, hterm, Complex.ofReal_mul, List.ofFn_succ, run,
      Fin.cons_zero, Fin.cons_succ]
    apply LinearMap.ext
    intro ρ
    simp only [QuantumChannel.comp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    change (∑ x, ∑ w, ((p.prob x : ℂ) * (restLaw.prob w : ℂ)) • rest w (front x ρ)) =
      (run (List.ofFn fun j => oracleChannelMean p (step j.succ))).map ((oracleChannelMean p (step 0)).map ρ)
    rw [← htail, oracleChannelMean_map, LinearMap.sum_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
      mul_smul (p.prob x : ℂ) (restLaw.prob w : ℂ) (rest w (front x ρ))

private theorem channel_eq_of_map {D : ℕ} {A B : QuantumChannel D D} (h : A.map = B.map) : A = B := by
  cases A
  cases B
  cases h
  rfl

set_option maxHeartbeats 1000000 in
/-- A word of fresh, independently sampled rotation records has error at most
the sum of its per-query variance budgets. The outer expectation is over
the actual ordered execution on a single workspace. -/
theorem iid_stream_query_word_diamond_le {D Q L : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (hL : 0 < L) (payoff : Fin Q → X → Fin D → ℝ)
    (fixed : Fin (Q + 1) → QuantumChannel D D) {v : ℝ} (hv : 0 ≤ v)
    (hvar : ∀ j i, p.variance (fun x => payoff j x i) ≤ v) :
    let law := independentSampleLaw (fun _ : Fin Q => independentSampleLaw (fun _ : Fin L => p))
    let ideal (j : Fin Q) := oracleAngleChannel (fun i => p.expect (fun x => payoff j x i))
    let actual (j : Fin Q) (w : Fin L → X) :=
      oracleAngleChannel (fun i => FinDist.avg (fun x => payoff j x i) w)
    let execute (C : Fin Q → QuantumChannel D D) :=
      (run (List.ofFn fun j => (fixed j.succ).comp (C j))).comp (fixed 0)
    finiteDiamondNorm ((oracleChannelMean law (fun record => execute (fun j => actual j (record j)))).map -
      (execute ideal).map) ≤ ENNReal.ofReal ((Q : ℝ) * (2 * (v / (L : ℝ)))) := by
  let recordLaw := independentSampleLaw (fun _ : Fin L => p)
  let law := independentSampleLaw (fun _ : Fin Q => recordLaw)
  let ideal (j : Fin Q) := oracleAngleChannel (fun i => p.expect (fun x => payoff j x i))
  let actual (j : Fin Q) (w : Fin L → X) :=
    oracleAngleChannel (fun i => FinDist.avg (fun x => payoff j x i) w)
  let mean (j : Fin Q) := oracleChannelMean recordLaw (actual j)
  let step (j : Fin Q) : ApproxStep D :=
    ⟨(fixed j.succ).comp (mean j), (fixed j.succ).comp (ideal j), 2 * (v / (L : ℝ))⟩
  have hstep (j : Fin Q) :
      0 ≤ (step j).error ∧
        finiteDiamondNorm ((step j).actual.map - (step j).ideal.map) ≤ ENNReal.ofReal (step j).error := by
    refine ⟨by dsimp [step]; positivity, ?_⟩
    have he : finiteDiamondNorm ((mean j).map - (ideal j).map) ≤ ENNReal.ofReal (step j).error := by
      have h := iid_diagonalPhaseRecord_diamond_le hL p (payoff j) hv (hvar j)
      simpa only [mean, oracleChannelMean_map, recordLaw, FinDist.probOf, independentSampleLaw,
        actual, ideal, oracleAngleChannel, step, diagonalPhaseRecord_eq] using h
    let F := (fixed j.succ).map
    let E := (mean j).map - (ideal j).map
    have hdiff : (step j).actual.map - (step j).ideal.map = F.comp E := by
      apply LinearMap.ext
      intro ρ
      change F ((mean j).map ρ) - F ((ideal j).map ρ) = F (E ρ)
      simp only [E, LinearMap.sub_apply, map_sub]
    rw [hdiff]
    exact ((finiteDiamondNorm_algebra D D D E E F).2.1).trans
      ((mul_le_mul (g1 D D (fixed j.succ)).2.1 he bot_le bot_le).trans_eq (one_mul _))
  have hsum : budget (List.ofFn step) = (Q : ℝ) * (2 * (v / (L : ℝ))) := by
    simp [budget, List.map_ofFn, List.sum_ofFn, Function.comp_apply, step]
  have ha (j : Fin Q) : (oracleChannelMean recordLaw (fun w =>
      (fixed j.succ).comp (actual j w))).map = (step j).actual.map := by
    apply LinearMap.ext
    intro ρ
    rw [oracleChannelMean_map]
    change (∑ w, (recordLaw.prob w : ℂ) • ((fixed j.succ).map.comp (actual j w).map)) ρ =
      (fixed j.succ).map ((mean j).map ρ)
    simp [mean, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  let mixedWord := oracleChannelMean law
    (fun record => run (List.ofFn fun j => (fixed j.succ).comp (actual j (record j))))
  have hmean : mixedWord.map = (actualWord (List.ofFn step)).map := by
    dsimp only [mixedWord, law]
    rw [oracle_word_mean recordLaw (fun j w => (fixed j.succ).comp (actual j w)),
      actualWord, List.map_ofFn]
    congr 1
    apply congrArg run
    apply congrArg List.ofFn
    funext j
    exact channel_eq_of_map (ha j)
  have hinit :
      (oracleChannelMean law (fun record =>
        (run (List.ofFn fun j => (fixed j.succ).comp (actual j (record j)))).comp (fixed 0))).map =
      mixedWord.map.comp (fixed 0).map := by
    apply LinearMap.ext
    intro ρ
    simp only [mixedWord, oracleChannelMean_map, QuantumChannel.comp, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
  have hi : (idealWord (List.ofFn step)).map =
      (run (List.ofFn fun j => (fixed j.succ).comp (ideal j))).map := by
    rw [idealWord, List.map_ofFn]
    rfl
  dsimp only
  rw [hinit, hmean]
  change finiteDiamondNorm ((actualWord (List.ofFn step)).map.comp (fixed 0).map -
    (run (List.ofFn fun j => (fixed j.succ).comp (ideal j))).map.comp (fixed 0).map) ≤ _
  rw [← hi]
  let E := (actualWord (List.ofFn step)).map - (idealWord (List.ofFn step)).map
  have heq : (actualWord (List.ofFn step)).map.comp (fixed 0).map -
      (idealWord (List.ofFn step)).map.comp (fixed 0).map = E.comp (fixed 0).map := rfl
  rw [heq, ← hsum]
  have hword := (g2 D (List.ofFn step) (fun s hs => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    exact hstep j)).1
  exact ((finiteDiamondNorm_algebra D D D (fixed 0).map (fixed 0).map E).2.1).trans
    ((mul_le_mul hword (g1 D D (fixed 0)).2.1 bot_le bot_le).trans_eq (mul_one _))

/-- A basis state is assigned an oracle address on an active branch.
The inactive branch is unchanged. The time sign selects the oracle or
its adjoint. The mapping can include arbitrary spectator registers. -/
def pointOracleQueryPayoff {D N Q : ℕ} (address : Fin Q → Fin D → Option (Fin N))
    (adjoint : Fin Q → Bool) (signal : Fin N → ℝ) (t : ℝ)
    (j : Fin Q) (x : Fin N) (i : Fin D) : ℝ :=
  match address j i with
  | none => 0
  | some a => if x = a then (if adjoint j then -t else t) * signal a else 0

/-- The query simulation of Theorem D.13, with its integer number of
samples per query. The disjoint records have `Q * L` data samples in
total. Each controlled or inverse call executes in the original
circuit workspace, with the address map specifying its active basis
states. This estimate counts samples and the composed channel. -/
theorem point_oracle_stream_query_diamond_le {D N Q : ℕ} (hQ : 0 < Q)
    (p : FinDist (Fin N)) (signal : Fin N → ℝ) (t pmax ε : ℝ)
    (ht : t ≠ 0) (hpmax : 0 < pmax) (hε : 0 < ε)
    (hp : ∀ i, p.prob i ≤ pmax) (hs : ∀ i, |signal i| ≤ 1)
    (address : Fin Q → Fin D → Option (Fin N)) (adjoint : Fin Q → Bool)
    (fixed : Fin (Q + 1) → QuantumChannel D D) :
    let L := ⌈2 * pmax * t ^ 2 * (Q : ℝ) / ε⌉₊
    let law := independentSampleLaw (fun _ : Fin Q => independentSampleLaw (fun _ : Fin L => p))
    let actual (j : Fin Q) (w : Fin L → Fin N) :=
      oracleAngleChannel (fun i => FinDist.avg (fun x => pointOracleQueryPayoff address adjoint signal t j x i) w)
    let ideal (j : Fin Q) := oracleAngleChannel (fun i =>
      match address j i with
      | none => 0
      | some a => (if adjoint j then -t else t) * p.prob a * signal a)
    let execute (C : Fin Q → QuantumChannel D D) :=
      (run (List.ofFn fun j => (fixed j.succ).comp (C j))).comp (fixed 0)
    0 < L ∧ finiteDiamondNorm ((oracleChannelMean law (fun record => execute (fun j => actual j (record j)))).map -
      (execute ideal).map) ≤ ENNReal.ofReal ε := by
  let L := ⌈2 * pmax * t ^ 2 * (Q : ℝ) / ε⌉₊
  let payoff := pointOracleQueryPayoff address adjoint signal t
  have hceil : 2 * pmax * t ^ 2 * (Q : ℝ) / ε ≤ (L : ℝ) := Nat.le_ceil _
  have hpos : 0 < 2 * pmax * t ^ 2 * (Q : ℝ) / ε := by positivity
  have hLp : 0 < (L : ℝ) := hpos.trans_le hceil
  have hL : 0 < L := by exact_mod_cast hLp
  have hvar (j : Fin Q) (i : Fin D) :
      p.variance (fun x => payoff j x i) ≤ pmax * t ^ 2 := by
    cases hi : address j i with
    | none =>
      simp [payoff, pointOracleQueryPayoff, hi, FinDist.variance, FinDist.expect,
        mul_nonneg hpmax.le (sq_nonneg t)]
    | some a =>
      have h := (point_phase_payoff_moments p signal (if adjoint j then -t else t) pmax hp hs).2 a
      cases hj : adjoint j <;> simpa [payoff, pointOracleQueryPayoff, hi, hj] using h
  have hmean (j : Fin Q) (i : Fin D) : p.expect (fun x => payoff j x i) =
      match address j i with
      | none => 0
      | some a => (if adjoint j then -t else t) * p.prob a * signal a := by
    cases hi : address j i with
    | none => simp [payoff, pointOracleQueryPayoff, hi, FinDist.expect]
    | some a =>
      simpa only [payoff, pointOracleQueryPayoff, hi] using
        (point_phase_payoff_moments p signal (if adjoint j then -t else t) pmax hp hs).1 a
  have hbudget : (Q : ℝ) * (2 * ((pmax * t ^ 2) / (L : ℝ))) ≤ ε := by
    have hm := (div_le_iff₀ hε).mp hceil
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ hLp).mpr
    linarith only [show (Q : ℝ) * 2 * (pmax * t ^ 2) ≤ ε * (L : ℝ) from by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hm]
  refine ⟨hL, ?_⟩
  have h := iid_stream_query_word_diamond_le p hL payoff fixed (mul_nonneg hpmax.le (sq_nonneg t)) hvar
  simp only [hmean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal hbudget)

end
end
end QuantumMachineLearning.Papers.MassiveData26
