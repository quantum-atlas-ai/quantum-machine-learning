module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.GlobalWindowPrefix
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.DyadicRateAlgebra
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting the critical windows under a single reference law

All qualifying scales at one terminal leaf are integers in one interval. A
linear bound in the normalized mean is sufficient after exponential transport.
No stopping schedule is prescribed.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

private theorem card_within_diameter {K : Type} (s : Finset K) (idx : K → ℕ)
    (hinj : Function.Injective idx) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ a ∈ s, ∀ b ∈ s, idx a ≤ idx b → ((idx b-idx a : ℕ) : ℝ) ≤ M) :
    (s.card:ℝ) ≤ M+1 := by
  by_cases hs : s.Nonempty
  · let S := s.image idx
    have hS : S.Nonempty := hs.image _
    let l := S.min' hS
    let r := S.max' hS
    have hmin : l ∈ S := S.min'_mem hS
    have hmax : r ∈ S := S.max'_mem hS
    have hlr : l ≤ r := S.min'_le _ hmax
    have ha := Finset.mem_image.mp hmin
    have hb := Finset.mem_image.mp hmax
    obtain ⟨a,ha,ea⟩ := ha
    obtain ⟨b,hb,eb⟩ := hb
    have hrd : ((r-l : ℕ):ℝ) ≤ M := by
      simpa only [ea,eb] using hd a ha b hb (by simpa only [ea,eb] using hlr)
    have hcnt : S.card ≤ (Finset.Icc l r).card := Finset.card_le_card fun x hx =>
      Finset.mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
    rw [Nat.card_Icc] at hcnt
    change (s.image idx).card ≤ _ at hcnt
    rw [Finset.card_image_of_injective _ hinj,show r+1-l=(r-l)+1 by omega] at hcnt
    exact (by exact_mod_cast hcnt : (s.card:ℝ) ≤ ((r-l:ℕ):ℝ)+1).trans (by linarith)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]; linarith

/-- Counts any subset of the hidden dyadic scales whose integer windows contain
the actual number n of visits. The bound is independent of the terminal depth. -/
public theorem dyadic_window_count {K : Type} (s : Finset K) (idx : K → ℕ)
    (hinj : Function.Injective idx) (n : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hw : ∀ j ∈ s, ⌊1/(4096*marginThreshold (idx j)^2)⌋₊ < n ∧
      n ≤ ⌊16*(H+1)/marginThreshold (idx j)^2⌋₊) :
    (s.card : ℝ) ≤ 65536*(H+1)+1 := by
  apply card_within_diameter s idx hinj _ (by positivity)
  intro a ha b hb hab
  let u := marginThreshold (idx a)
  let v := marginThreshold (idx b)
  have hu : 0 < u := marginThreshold_pos _
  have hv : 0 < v := marginThreshold_pos _
  have hlo : 1/(4096*v^2) < (n:ℝ) := (Nat.lt_of_floor_lt (hw b hb).1)
  have hhi : (n:ℝ) ≤ 16*(H+1)/u^2 := (by exact_mod_cast (hw a ha).2 : (n:ℝ) ≤ _) |>.trans (Nat.floor_le (by positivity))
  have hc := hlo.trans_le hhi
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hc
  have he := marginThreshold_eq_terminal_mul (idx b) (idx a) hab
  have he2 : u^2=v^2*(4:ℝ)^(idx b-idx a) := by
    dsimp [u,v]; rw [he,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [he2] at hc
  have hpow : (4:ℝ)^(idx b-idx a) < 65536*(H+1) := by
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hv)).mp
    nlinarith
  have hn (k : ℕ) : (k:ℝ) ≤ (4:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ,Nat.cast_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=k)]
  exact (hn _).trans hpow.le

/-- At least half the indices have scaled charge at most twice one plus the common mean. -/
public theorem cheap_card {J : Type} [Fintype J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (H : ℝ) (hH : 0 ≤ H) (hsum : ∑ j, x j = (Fintype.card J:ℝ)*H) :
    (Fintype.card J:ℝ) ≤ 2*(Finset.univ.filter (fun j => x j ≤ 2*(H+1))).card := by
  let C := Finset.univ.filter (fun j => x j ≤ 2*(H+1))
  have hbound : (∑ j : J, if j ∈ C then (0:ℝ) else 2*(H+1)) ≤ ∑ j, x j :=
    Finset.sum_le_sum fun j _ => by
      by_cases h : j ∈ C
      · simpa only [h,ite_true] using hx j
      · have hbig : ¬x j ≤ 2*(H+1) := by simpa [C] using h
        simpa only [h,ite_false] using (le_of_not_ge hbig)
  have hcalc : (∑ j : J, if j ∈ C then (0:ℝ) else 2*(H+1)) =
      ((Fintype.card J:ℝ)-C.card)*(2*(H+1)) := by
    have ht (j : J) : (if j ∈ C then (0:ℝ) else 2*(H+1)) =
        2*(H+1)-(if j ∈ C then 2*(H+1) else 0) := by split <;> ring
    simp_rw [ht,Finset.sum_sub_distrib]
    simp; ring
  rw [hcalc,hsum] at hbound
  change _ ≤ 2*(C.card:ℝ)
  by_contra! hf
  nlinarith [mul_lt_mul_of_pos_right hf (by linarith : 0 < H+1),show 0 ≤ (Fintype.card J:ℝ) by positivity]

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
