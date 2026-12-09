module

public import QuantumMachineLearning.Papers.MassiveData26.StreamQueryComposition

/-!

# Correlated query errors after an observed prefix

This is the finite channel-composition argument of Zhao et al.,
arXiv:2604.07639v2, Lemma D.17. On each fiber of a pre-call statistic, the
executed prefix and ideal suffix are constant. Both can be factored out of
the weighted error and removed by CPTP contraction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.RawChannelWord.CptpWordBound (g1 run)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath (Operator)

noncomputable section
@[expose] public section

set_option maxHeartbeats 500000 in
/-- The finite diamond norm is subadditive for a finite sum of maps. -/
theorem finiteDiamondNorm_sum_le {D : ℕ} {X : Type}
    (xs : Finset X) (E : X → Operator D →ₗ[ℂ] Operator D) :
    finiteDiamondNorm (∑ x ∈ xs, E x) ≤ ∑ x ∈ xs, finiteDiamondNorm (E x) := by
  classical
  induction xs using Finset.induction_on with
  | empty => simp
  | insert x xs hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ((finiteDiamondNorm_algebra D D D (E x) (∑ y ∈ xs, E y) 0).1).trans
      (add_le_add (le_refl _) ih)

/-- A CPTP precomposition does not increase the finite diamond norm. -/
theorem finiteDiamondNorm_comp_channel_le {D : ℕ}
    (T : Operator D →ₗ[ℂ] Operator D) (P : QuantumChannel D D) :
    finiteDiamondNorm (T.comp P.map) ≤ finiteDiamondNorm T := by
  exact ((finiteDiamondNorm_algebra D D D P.map P.map T).2.1).trans
    ((mul_le_mul (le_refl _) (g1 D D P).2.1 bot_le bot_le).trans_eq (mul_one _))

/-- A CPTP postcomposition does not increase the finite diamond norm. -/
theorem finiteDiamondNorm_channel_comp_le {D : ℕ}
    (T : Operator D →ₗ[ℂ] Operator D) (S : QuantumChannel D D) :
    finiteDiamondNorm (S.map.comp T) ≤ finiteDiamondNorm T := by
  exact ((finiteDiamondNorm_algebra D D D T T S.map).2.1).trans
    ((mul_le_mul (g1 D D S).2.1 (le_refl _) bot_le bot_le).trans_eq (one_mul _))

set_option maxHeartbeats 400000 in
/-- The unconditional one-query error is at most the sum of the diamond norms
of the unnormalized fiber averages. This also covers empty fibers. -/
theorem correlated_prefix_step_diamond_norm_le {D : ℕ} {Ω H : Type}
    [Fintype Ω] [Fintype H] [DecidableEq H]
    (p : FinDist Ω) (stat : Ω → H) (pre : H → QuantumChannel D D)
    (post : H → QuantumChannel D D) (E : Ω → Operator D →ₗ[ℂ] Operator D) :
    finiteDiamondNorm (∑ ω, (p.prob ω : ℂ) •
      (post (stat ω)).map.comp ((E ω).comp (pre (stat ω)).map)) ≤
    ∑ h, finiteDiamondNorm
      (∑ ω ∈ Finset.univ.filter (fun ω => stat ω = h), (p.prob ω : ℂ) • E ω) := by
  classical
  let piece (h : H) : Operator D →ₗ[ℂ] Operator D :=
    ∑ ω ∈ Finset.univ.filter (fun ω => stat ω = h), (p.prob ω : ℂ) • E ω
  let term (ω : Ω) : Operator D →ₗ[ℂ] Operator D :=
    (p.prob ω : ℂ) • (post (stat ω)).map.comp ((E ω).comp (pre (stat ω)).map)
  have hfiber (h : H) :
      (∑ ω ∈ Finset.univ.filter (fun ω => stat ω = h), term ω) =
        (post h).map.comp ((piece h).comp (pre h).map) := by
    apply LinearMap.ext
    intro ρ
    simp only [piece, term, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      map_sum, map_smul]
    exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2]
  change finiteDiamondNorm (∑ ω, term ω) ≤ ∑ h, finiteDiamondNorm (piece h)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := stat) (fun _ _ => Finset.mem_univ _) term]
  calc
    _ ≤ ∑ h, finiteDiamondNorm
        (∑ ω ∈ Finset.univ.filter (fun ω => stat ω = h), term ω) :=
      finiteDiamondNorm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun h _ => by
      rw [hfiber]
      exact (finiteDiamondNorm_channel_comp_le _ _).trans
        (finiteDiamondNorm_comp_channel_le _ _)

set_option maxHeartbeats 400000 in
/-- Given a telescoping identity for the executed and ideal channel means, the
fiber budgets add across query replacements under a single joint law. -/
theorem correlated_query_telescope_diamond_norm_le {D Q : ℕ} {Ω H : Type}
    [Fintype Ω] [Fintype H] [DecidableEq H] (p : FinDist Ω)
    (stat : Fin Q → Ω → H) (pre : Fin Q → H → QuantumChannel D D)
    (post : Fin Q → H → QuantumChannel D D)
    (E : Fin Q → Ω → Operator D →ₗ[ℂ] Operator D)
    (A B : QuantumChannel D D)
    (hword : A.map - B.map = ∑ q, ∑ ω, (p.prob ω : ℂ) •
      (post q (stat q ω)).map.comp ((E q ω).comp (pre q (stat q ω)).map)) :
    finiteDiamondNorm (A.map - B.map) ≤ ∑ q, ∑ h, finiteDiamondNorm
      (∑ ω ∈ Finset.univ.filter (fun ω => stat q ω = h), (p.prob ω : ℂ) • E q ω) := by
  rw [hword]
  exact (finiteDiamondNorm_sum_le _ _).trans <|
    Finset.sum_le_sum fun q _ =>
      correlated_prefix_step_diamond_norm_le p (stat q) (pre q) (post q) (E q)

set_option maxHeartbeats 800000 in
private theorem channel_word_difference {D Q : ℕ} (act ref : Fin Q → QuantumChannel D D) :
    (run (List.ofFn act)).map - (run (List.ofFn ref)).map =
      ∑ q, (run ((List.ofFn ref).drop q.succ.val)).map.comp
        (((act q).map - (ref q).map).comp
          (run ((List.ofFn act).take q.val)).map) := by
  induction Q with
  | zero => simp [List.ofFn_zero]
  | succ q ih =>
    let tailA := run (List.ofFn fun j : Fin q => act j.succ)
    let tailB := run (List.ofFn fun j : Fin q => ref j.succ)
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    have hfirst : (tailA.comp (act 0)).map - (tailB.comp (ref 0)).map =
        tailB.map.comp ((act 0).map - (ref 0).map) +
          (tailA.map - tailB.map).comp (act 0).map := by
      apply LinearMap.ext
      intro ρ
      change tailA.map ((act 0).map ρ) - tailB.map ((ref 0).map ρ) =
        tailB.map ((act 0).map ρ - (ref 0).map ρ) +
          (tailA.map ((act 0).map ρ) - tailB.map ((act 0).map ρ))
      rw [map_sub]
      abel
    change (tailA.comp (act 0)).map - (tailB.comp (ref 0)).map = _
    rw [hfirst]
    have ht := ih (fun j => act j.succ) (fun j => ref j.succ)
    change tailA.map - tailB.map = _ at ht
    rw [ht]
    apply LinearMap.ext
    intro ρ
    simp only [Fin.val_zero, Fin.val_succ, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, run, QuantumChannel.comp, QuantumChannel.id,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply]
    rfl

set_option maxHeartbeats 800000 in
/-- Compare the actual and ideal ordered words under a common finite record law.
Each pre-query statistic determines the actual execution prefix and ideal suffix
for that call. In particular the ideal word may depend on a retained shared record.
The budget uses unnormalized fibers, so no positivity of a fiber mass is required. -/
theorem correlated_query_word_diamond_norm_le {D Q : ℕ} {Ω H : Type}
    [Fintype Ω] [Fintype H] [DecidableEq H] (p : FinDist Ω)
    (act ref : Fin Q → Ω → QuantumChannel D D) (stat : Fin Q → Ω → H)
    (pre post : Fin Q → H → QuantumChannel D D)
    (hpre : ∀ q ω, pre q (stat q ω) =
      run ((List.ofFn fun j => act j ω).take q.val))
    (hpost : ∀ q ω, post q (stat q ω) =
      run ((List.ofFn fun j => ref j ω).drop q.succ.val)) :
    finiteDiamondNorm
      ((oracleChannelMean p (fun ω => run (List.ofFn fun j => act j ω))).map -
        (oracleChannelMean p (fun ω => run (List.ofFn fun j => ref j ω))).map) ≤
      ∑ q, ∑ h, finiteDiamondNorm (∑ ω ∈ Finset.univ.filter (fun ω => stat q ω = h),
        (p.prob ω : ℂ) • ((act q ω).map - (ref q ω).map)) := by
  refine correlated_query_telescope_diamond_norm_le p stat pre post
    (fun q ω => (act q ω).map - (ref q ω).map) _ _ ?_
  rw [oracleChannelMean_map, oracleChannelMean_map, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ ω, (p.prob ω : ℂ) •
        ((run (List.ofFn fun j => act j ω)).map - (run (List.ofFn fun j => ref j ω)).map) :=
      Finset.sum_congr rfl fun ω _ => (smul_sub (p.prob ω : ℂ) _ _).symm
    _ = _ := by
      simp_rw [channel_word_difference, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro ω _
      rw [hpre q ω, hpost q ω]

end
end
end QuantumMachineLearning.Papers.MassiveData26
