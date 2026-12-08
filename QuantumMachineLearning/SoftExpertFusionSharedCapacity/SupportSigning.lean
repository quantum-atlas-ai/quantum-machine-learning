module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.WalshMoments
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MarkedWidth
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous signing on a prescribed support

A single assignment of coefficient signs keeps every legal score small.
The next coefficient sign is chosen by conditional expectation of a finite
sum of hyperbolic cosines. All assignment words index the same retained
coefficient support.

-/

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Greedy potential averaging signs m rows of a finite sign matrix simultaneously. -/
private theorem signing_cosh {S : Type*} [Fintype S] (m : ℕ) (H : Fin m → S → ℝ)
    (hH : ∀ i s, H i s = 1 ∨ H i s = -1) (lam : ℝ) :
    ∃ eta : Word m, (∑ s, Real.cosh (lam * ∑ i, fairSign (eta i) * H i s)) ≤
      (Fintype.card S:ℝ) * (Real.cosh lam)^m := by
  induction m with
  | zero => exact ⟨fun _ => true, by simp⟩
  | succ m ih =>
    obtain ⟨eta,he⟩ := ih (fun i => H i.succ) (fun i => hH i.succ)
    let U (s : S) := ∑ i, fairSign (eta i) * H i.succ s
    let cost (b : Bool) := ∑ s, Real.cosh (lam*(fairSign b * H 0 s + U s))
    have hpair : cost true + cost false = 2 * ((∑ s, Real.cosh (lam*U s)) * Real.cosh lam) := by
      unfold cost
      rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rcases hH 0 s with h | h <;>
        simp only [h, fairSign, Bool.false_eq_true, ite_true, ite_false,
          neg_mul, neg_neg, mul_add, mul_one, mul_neg, Real.cosh_add,
          Real.cosh_neg, Real.sinh_neg] <;> ring
    have Hcost : ∃ b : Bool, cost b ≤ (∑ s, Real.cosh (lam*U s)) * Real.cosh lam := by
      by_cases h : cost true ≤ (∑ s, Real.cosh (lam*U s)) * Real.cosh lam
      · exact ⟨true,h⟩
      · exact ⟨false,by linarith⟩
    obtain ⟨b,hb⟩ := Hcost
    refine ⟨Fin.cons b eta, ?_⟩
    have hval (s : S) : (∑ i, fairSign ((Fin.cons b eta : Word (m+1)) i) * H i s) =
        fairSign b * H 0 s + U s := by rw [Fin.sum_univ_succ]; rfl
    simp_rw [hval]
    exact hb.trans ((mul_le_mul_of_nonneg_right he (Real.cosh_pos lam).le).trans_eq (by
      rw [pow_succ]; ring))

/-- Every m by 2^v table of signs admits one coefficient signing whose absolute row sum
on every v-bit setting is at most twice sqrt(m(v+1)). -/
public theorem simultaneous_signing (m v : ℕ) (hm : 0 < m) (H : Fin m → Word v → ℝ)
    (hH : ∀ i s, H i s = 1 ∨ H i s = -1) :
    ∃ eta : Word m, ∀ s, |∑ i, fairSign (eta i) * H i s| ≤
      2 * Real.sqrt ((m:ℝ)*((v:ℝ)+1)) := by
  let lam := Real.sqrt (((v:ℝ)+1)/(m:ℝ))
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hsq : lam^2 = ((v:ℝ)+1)/(m:ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨eta,heta⟩ := signing_cosh m H hH lam
  refine ⟨eta, fun s => ?_⟩
  let P (s : Word v) := ∑ i, fairSign (eta i) * H i s
  have h1 : Real.cosh (lam*P s) ≤ (2:ℝ)^v * (Real.cosh lam)^m := by
    refine (Finset.single_le_sum (f := fun t => Real.cosh (lam*P t))
      (fun t _ => (Real.cosh_pos _).le) (Finset.mem_univ s)).trans ?_
    simpa using heta
  have habs (t : ℝ) : Real.exp |t| ≤ 2*Real.cosh t := by
    rw [Real.cosh_eq]
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-t)]
    · rw [abs_of_neg (lt_of_not_ge h)]
      linarith [Real.exp_pos t]
  have he2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h2 : (2:ℝ)^v * 2 ≤ Real.exp ((v:ℝ)+1) := by
    rw [← pow_succ, ← Nat.cast_succ, ← mul_one ((v+1:ℕ):ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he2 _
  have h3 : (Real.cosh lam)^m ≤ Real.exp ((m:ℝ)*(lam^2/2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
  have h4 : Real.exp |lam*P s| ≤ Real.exp (((v:ℝ)+1)+(m:ℝ)*(lam^2/2)) := calc
    _ ≤ _ := habs _
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤2)
    _ = ((2:ℝ)^v*2) * (Real.cosh lam)^m := by ring
    _ ≤ _ := (mul_le_mul h2 h3 (pow_nonneg (Real.cosh_pos _).le _) (Real.exp_nonneg _)).trans_eq (Real.exp_add ..).symm
  have hlog := Real.exp_le_exp.mp h4
  rw [abs_mul, abs_of_pos hpos, hsq] at hlog
  have hroot : (m:ℝ)*lam = Real.sqrt ((m:ℝ)*((v:ℝ)+1)) := by
    have hc : ((m:ℝ)*lam)^2 = (m:ℝ)*((v:ℝ)+1) := by
      rw [mul_pow,hsq]
      field_simp
    rw [← hc, Real.sqrt_sq (mul_nonneg hmp.le hpos.le)]
  change |P s| ≤ _
  rw [← hroot]
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  have hvp : (m:ℝ) * lam^2 = (v:ℝ)+1 := by rw [hsq]; field_simp
  have hd : (m:ℝ) * ((((v:ℝ)+1)/(m:ℝ))/2) = ((v:ℝ)+1)/2 := by field_simp
  nlinarith only [hlog, hd, hvp, show (0:ℝ) ≤ (v:ℝ)+1 by positivity]

/-- On each nonempty prescribed support there is a simultaneous signing controlled by
only its used vertices. The coefficient setting is independent of the inputs. -/
public theorem support_signing {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty) :
    ∃ z : Finset (Fin n) → ℝ, (∀ e ∈ F, z e = 1 ∨ z e = -1) ∧
    ∀ s : Word n, |multilinear F id z (fun i => fairSign (s i))| ≤
      2 * Real.sqrt ((F.card:ℝ) * (((F.biUnion id).card:ℝ)+1)) := by
  classical
  let U := F.biUnion id
  let ei : ↑F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let vi : ↑U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let lift (t : Word U.card) (i : Fin n) := if hi : i ∈ U then t (vi ⟨i,hi⟩) else false
  let H (j : Fin F.card) (t : Word U.card) := ∏ i ∈ (ei.symm j).val, fairSign (lift t i)
  have hH (j : Fin F.card) (t : Word U.card) : H j t = 1 ∨ H j t = -1 := by
    have h (i : Fin n) : |fairSign (lift t i)| = 1 := by cases lift t i <;> simp [fairSign]
    have hc : |H j t| = 1 := by simp [H, Finset.abs_prod, h]
    by_cases hpos : 0 ≤ H j t
    · exact Or.inl ((abs_of_nonneg hpos).symm.trans hc)
    · right
      rw [abs_of_neg (lt_of_not_ge hpos)] at hc
      linarith
  obtain ⟨eta,hs⟩ := simultaneous_signing F.card U.card (Finset.card_pos.mpr hF) H hH
  let z (e : Finset (Fin n)) := if he : e ∈ F then fairSign (eta (ei ⟨e,he⟩)) else 0
  refine ⟨z, ?_, ?_⟩
  · intro e he
    cases h : eta (ei ⟨e,he⟩) <;> simp [z, he, fairSign, h]
  · intro s
    let t (j : Fin U.card) := s (vi.symm j).val
    have hrow (e : ↑F) : H (ei e) t = ∏ i ∈ e.val, fairSign (s i) := by
      unfold H
      rw [Equiv.symm_apply_apply]
      apply Finset.prod_congr rfl
      intro i hi
      have hiU : i ∈ U := Finset.mem_biUnion.mpr ⟨e.val, e.2,hi⟩
      simp [lift,hiU,t]
    have hsum : (∑ i, fairSign (eta i) * H i t) = multilinear F id z (fun i => fairSign (s i)) := by
      rw [← ei.sum_comp (fun j => fairSign (eta j) * H j t)]
      simp_rw [hrow]
      calc
        _ = ∑ e : ↑F, z e.val * ∏ j ∈ e.val, fairSign (s j) := by
          apply Finset.sum_congr rfl
          intro e _
          simp [z,e.2]
        _ = _ := Finset.sum_coe_sort F (fun e => z e * ∏ i ∈ e, fairSign (s i))
    simpa only [hsum] using hs t

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
