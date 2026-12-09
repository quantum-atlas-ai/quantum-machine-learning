module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreeGroupedFourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithmic estimates in Tal's interval induction

At the threshold p/m, the sum of the reciprocals of the shifted
logarithms is at most two. This controls the smaller group masses by
an exponential comparison. The larger groups use monotonicity of
each logarithmic factor.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped Classical

noncomputable section
@[expose] public section

/-- The logarithm at one position of Tal's Fourier bound. -/
def forrelationTalLog (m i : ℕ) (p : ℝ) : ℝ :=
  1 + (i : ℝ) * Real.log m - Real.log p

/-- The square-root logarithmic factors at a specified shift. -/
def forrelationTalLogProduct (m l shift : ℕ) (p : ℝ) : ℝ :=
  ∏ i ∈ Finset.range l, Real.sqrt (forrelationTalLog m (i + shift) p)

/-- The square-root factors give a nonnegative product. -/
theorem forrelation_tal_log_product_nonneg (m l shift : ℕ) (p : ℝ) :
    0 ≤ forrelationTalLogProduct m l shift p :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem harmonic_le (l : ℕ) (hl : 0 < l) :
    (∑ i ∈ Finset.range l, ((i : ℝ) + 1)⁻¹) ≤ 1 + Real.log l := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hpos' : 0 < (n : ℝ) + 2 := by positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hpos' hpos)
    rw [Real.log_div hpos'.ne' hpos.ne'] at h
    have he : 1 - (((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹ = (((n : ℝ) + 2))⁻¹ := by
      rw [inv_div]
      field_simp
      ring
    rw [he] at h
    push_cast at ih ⊢
    simp only [add_assoc] at ih ⊢
    norm_num at ih ⊢
    linarith only [h, ih]

/-- At the small-mass threshold the reciprocal sum is at most two. -/
theorem forrelation_tal_shifted_reciprocal_sum_le_two {m l : ℕ}
    (hm : 0 < m) (hl : l ≤ m) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∑ i ∈ Finset.range l, (forrelationTalLog m (i + 1) p)⁻¹) ≤ 2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have hlogm := Real.log_nonneg hm1
  have hlogp := Real.log_nonpos hp hp'
  let a := Real.log (m : ℝ) + (m : ℝ)⁻¹
  have ha : 0 < a := add_pos_of_nonneg_of_pos hlogm (inv_pos.mpr hm')
  have hh := harmonic_le m hm
  have hmono : (∑ i ∈ Finset.range l, ((i : ℝ) + 1)⁻¹) ≤ 1 + Real.log m :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) (fun _ _ _ => by positivity)).trans hh
  calc
    _ ≤ ∑ i ∈ Finset.range l, (((i : ℝ) + 1)⁻¹) * a⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : (i : ℝ) + 1 ≤ m := by
        exact_mod_cast (Nat.succ_le_of_lt ((Finset.mem_range.mp hi).trans_le hl))
      have hb : ((i : ℝ) + 1) * (m : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hm']
        exact hi'
      have hden : ((i : ℝ) + 1) * a ≤ forrelationTalLog m (i + 1) p := by
        unfold a forrelationTalLog
        push_cast
        linarith only [hb, hlogp]
      simpa only [mul_inv_rev, mul_comm] using
        (inv_anti₀ (mul_pos (by positivity) ha) hden)
    _ = (∑ i ∈ Finset.range l, ((i : ℝ) + 1)⁻¹) * a⁻¹ := (Finset.sum_mul ..).symm
    _ ≤ (1 + Real.log m) * a⁻¹ := mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr ha.le)
    _ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ ha]
      have h := Real.one_sub_inv_le_log_of_pos hm'
      dsimp only [a]
      linarith only [h, inv_nonneg.mpr hm'.le]

private theorem sqrt_add_le_sqrt_mul_exp {a z : ℝ} (ha : 0 < a) :
    Real.sqrt (a + z) ≤ Real.sqrt a * Real.exp (z / (2 * a)) := by
  have he : a + z = a * (1 + z / a) := by field_simp
  have hexp : 1 + z / a ≤ Real.exp (z / a) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hsquare : Real.exp (z / a) = Real.exp (z / (2 * a)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc
    _ = Real.sqrt a * Real.sqrt (1 + z / a) := by rw [he, Real.sqrt_mul ha.le]
    _ ≤ Real.sqrt a * Real.sqrt (Real.exp (z / a)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp) (Real.sqrt_nonneg _)
    _ = _ := by rw [hsquare, Real.sqrt_sq (Real.exp_nonneg _)]

private theorem sqrt_prod_add_le {l : ℕ} (L : ℕ → ℝ) (hL : ∀ i, 0 < L i)
    (hrecip : (∑ i ∈ Finset.range l, (L i)⁻¹) ≤ 2) {z : ℝ} (hz : 0 ≤ z) :
    (∏ i ∈ Finset.range l, Real.sqrt (L i + z)) ≤
      (∏ i ∈ Finset.range l, Real.sqrt (L i)) * Real.exp z := by
  have hsum : (∑ i ∈ Finset.range l, z / (2 * L i)) ≤ z := by
    calc
      _ = (z / 2) * ∑ i ∈ Finset.range l, (L i)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (z / 2) * 2 := mul_le_mul_of_nonneg_left hrecip (by positivity)
      _ = z := by ring
  calc
    _ ≤ ∏ i ∈ Finset.range l, Real.sqrt (L i) * Real.exp (z / (2 * L i)) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => sqrt_add_le_sqrt_mul_exp (hL i))
    _ = (∏ i ∈ Finset.range l, Real.sqrt (L i)) * Real.exp (∑ i ∈ Finset.range l, z / (2 * L i)) := by
      rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)

private theorem tal_log_at_threshold {m i : ℕ} (hm : 0 < m) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    forrelationTalLog m i q = forrelationTalLog m (i + 1) p + Real.log ((p / m) / q) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Real.log_div (div_ne_zero hp.ne' hm') hq.ne', Real.log_div hp.ne' hm']
  simp only [forrelationTalLog, Nat.cast_add, Nat.cast_one]
  ring

/-- A group at or below p/m obeys the small-mass bound needed in the
induction. The comparison is local to the relevant mass interval. -/
theorem forrelation_tal_log_small_mass_le {m l : ℕ} (hm : 0 < m) (hl : l ≤ m)
    {p q : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hqp : q ≤ p / m) :
    q * forrelationTalLogProduct m l 0 q ≤ (p / m) * forrelationTalLogProduct m l 1 p := by
  by_cases hq₀ : q = 0
  · rw [hq₀, zero_mul]
    exact mul_nonneg (div_nonneg hp.le (by positivity)) (forrelation_tal_log_product_nonneg ..)
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq₀)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  let z := Real.log ((p / m) / q)
  have hz : 0 ≤ z := Real.log_nonneg ((one_le_div hq').mpr hqp)
  let L (i : ℕ) := forrelationTalLog m (i + 1) p
  have hL (i : ℕ) : 0 < L i := by
    unfold L forrelationTalLog
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i + 1)) (Real.log_nonneg hm1), Real.log_nonpos hp.le hp']
  have he : q * Real.exp z = p / m := by
    unfold z
    rw [Real.exp_log (by positivity), mul_comm, div_mul_cancel₀ _ hq₀]
  have hprod : forrelationTalLogProduct m l 0 q ≤
      forrelationTalLogProduct m l 1 p * Real.exp z := by
    simp only [forrelationTalLogProduct, Nat.add_zero, tal_log_at_threshold hm hp hq']
    exact sqrt_prod_add_le L hL (forrelation_tal_shifted_reciprocal_sum_le_two hm hl hp.le hp') hz
  calc
    _ ≤ q * (forrelationTalLogProduct m l 1 p * Real.exp z) := mul_le_mul_of_nonneg_left hprod hq
    _ = (q * Real.exp z) * forrelationTalLogProduct m l 1 p := by ring
    _ = _ := by rw [he]

/-- Above p/m every logarithmic factor is bounded by the corresponding
factor at the shifted index and reference mass p. -/
theorem forrelation_tal_log_large_mass_le {m l : ℕ} (hm : 0 < m)
    {p q : ℝ} (hp : 0 < p) (hqp : p / m ≤ q) :
    forrelationTalLogProduct m l 0 q ≤ forrelationTalLogProduct m l 1 p := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq := (div_pos hp hm').trans_le hqp
  unfold forrelationTalLogProduct
  refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => Real.sqrt_le_sqrt ?_)
  rw [Nat.add_zero, tal_log_at_threshold hm hp hq]
  exact add_le_of_nonpos_right (Real.log_nonpos (by positivity) ((div_le_one hq).mpr hqp))

private theorem tal_reference_reciprocal_sum_le_two {m l : ℕ} (hm : 0 < m) (hl : l ≤ m) :
    (∑ i ∈ Finset.range l, (4 + (i : ℝ) * Real.log m)⁻¹) ≤ 2 := by
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))
  by_cases hsmall : m ≤ 7
  · calc
      _ ≤ ∑ i ∈ Finset.range l, (4 : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => inv_anti₀ (by norm_num) ?_
        have hi : 0 ≤ (i : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg _) hlog
        linarith only [hi]
      _ ≤ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hl' : (l : ℝ) ≤ 7 := by exact_mod_cast hl.trans hsmall
        linarith only [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, hl']
  have hm8 : (8 : ℝ) ≤ m := by exact_mod_cast (show 8 ≤ m by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at h
    exact h
  have hlog8 : (3 / 2 : ℝ) ≤ Real.log m := by
    have he : Real.log 8 = 3 * Real.log 2 := by
      calc
        Real.log 8 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by norm_num
        _ = 3 * Real.log 2 := Real.log_pow 2 3
    have h := Real.log_le_log (by norm_num : 0 < (8 : ℝ)) hm8
    linarith only [he, h, hlog2]
  obtain ⟨n, rfl⟩ | rfl : (∃ n, l = n + 1) ∨ l = 0 := by
    cases l with
    | zero => exact Or.inr rfl
    | succ n => exact Or.inl ⟨n, rfl⟩
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hd : 0 < Real.log (m : ℝ) := by linarith only [hlog8]
    have htail : (∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹) ≤ 1 + Real.log m := by
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ m))
        (fun _ _ _ => by positivity)).trans (harmonic_le m hm)
    have hs : (∑ i ∈ Finset.range n, (4 + ((i + 1 : ℕ) : ℝ) * Real.log m)⁻¹) ≤
        (1 + Real.log m) * (Real.log m)⁻¹ := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, (((i : ℝ) + 1)⁻¹) * (Real.log m)⁻¹ := by
          apply Finset.sum_le_sum
          intro i _
          rw [← mul_inv, Nat.cast_add, Nat.cast_one]
          exact inv_anti₀ (mul_pos (by positivity) hd) (by linarith)
        _ = _ * (Real.log m)⁻¹ := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right htail (inv_nonneg.mpr hd.le)
    have hbound : (1 + Real.log (m : ℝ)) * (Real.log m)⁻¹ ≤ 7 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hd]
      linarith only [hlog8]
    have h := hs.trans hbound
    linarith only [h, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  · norm_num

/-- A fixed positive reference mass bounds the original, unshifted
profile uniformly. Its first factor is then independent of the dimension. -/
theorem forrelation_tal_mass_profile_le_reference {m l : ℕ} (hm : 0 < m) (hl : l ≤ m)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * forrelationTalLogProduct m l 0 q ≤ forrelationTalLogProduct m l 0 (Real.exp (-3)) := by
  let p := Real.exp (-3)
  have hp : 0 < p := Real.exp_pos _
  have hp' : p ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hP := forrelation_tal_log_product_nonneg m l 0 p
  by_cases hq₀ : q = 0
  · rw [hq₀, zero_mul]
    exact hP
  have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq₀)
  by_cases ht : q ≤ p
  · let L (i : ℕ) : ℝ := 4 + (i : ℝ) * Real.log m
    let z := Real.log (p / q)
    have hz : 0 ≤ z := Real.log_nonneg ((one_le_div hqpos).mpr ht)
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm))
    have hL (i : ℕ) : 0 < L i := by
      unfold L
      exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hlog)
    have hrefl (i : ℕ) : forrelationTalLog m i p = L i := by
      simp only [forrelationTalLog, p, Real.log_exp, L]
      ring
    have hshift (i : ℕ) : forrelationTalLog m i q = L i + z := by
      simp only [forrelationTalLog, z, Real.log_div hp.ne' hq₀, p, Real.log_exp, L]
      ring
    have hprod : forrelationTalLogProduct m l 0 q ≤ forrelationTalLogProduct m l 0 p * Real.exp z := by
      simp only [forrelationTalLogProduct, Nat.add_zero, hshift, hrefl]
      exact sqrt_prod_add_le L hL (tal_reference_reciprocal_sum_le_two hm hl) hz
    have he : q * Real.exp z = p := by
      unfold z
      rw [Real.exp_log (div_pos hp hqpos), mul_comm, div_mul_cancel₀ _ hq₀]
    calc
      _ ≤ q * (forrelationTalLogProduct m l 0 p * Real.exp z) := mul_le_mul_of_nonneg_left hprod hq
      _ = p * forrelationTalLogProduct m l 0 p := by
        rw [← he]
        ring
      _ ≤ _ := mul_le_of_le_one_left hP hp'
  · have hprod : forrelationTalLogProduct m l 0 q ≤ forrelationTalLogProduct m l 0 p := by
      unfold forrelationTalLogProduct
      refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_le_sqrt ?_)
      unfold forrelationTalLog
      exact sub_le_sub_left (Real.log_le_log hp (le_of_not_ge ht)) _
    exact (mul_le_mul_of_nonneg_left hprod hq).trans (mul_le_of_le_one_left hP hq')

/-- Moving from the shifted product to the next level adds the first
factor at the original acceptance mass. -/
theorem forrelation_tal_log_product_succ (m l : ℕ) (p : ℝ) :
    forrelationTalLogProduct m (l + 1) 0 p =
      Real.sqrt (1 - Real.log p) * forrelationTalLogProduct m l 1 p := by
  unfold forrelationTalLogProduct
  rw [Finset.prod_range_succ']
  simp [forrelationTalLog, mul_comm]

/-- The mass-dependent estimate for the shorter group trees bounds a
full interval at the next Fourier degree. The constant may include the
depth and degree factors supplied by the induction hypothesis. -/
theorem forrelation_interval_fourier_weight_of_tal_profile {m r d : ℕ}
    (hm : 0 < m) (A : RandDecisionTree (Fin m) r d) (s : Fin r) (l start width : ℕ)
    (hl : l ≤ m) (hw : 0 < width) (M : ℝ) (hM : 0 ≤ M)
    (hp : 0 < (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s))
    (hind : ∀ T : RandDecisionTree (Fin m) 1 (start + (width - 1)),
      let q := (uniformLaw (Fin m → Bool)).expect T.acceptProb
      forrelationFourierWeight (fun _ => 0) (fun _ => by simp) T.acceptProb l ≤
        M * q * forrelationTalLogProduct m l 0 q) :
    let p := (uniformLaw (Fin m → Bool)).expect (forrelationSeedAccept A s)
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = l + 1),
        |forrelationIntervalFourierCoefficient A s S start width|) ≤
      6 * M * p * Real.sqrt width * forrelationTalLogProduct m (l + 1) 0 p := by
  dsimp only
  let U := uniformLaw (Fin m → Bool)
  let p := U.expect (forrelationSeedAccept A s)
  let q (key : Fin m × Bool × Fin (m + 1)) := U.expect (forrelationSeedDigitGroup A s start width key)
  let W (key : Fin m × Bool × Fin (m + 1)) :=
    forrelationFourierWeight (fun _ => 0) (fun _ => by simp) (forrelationSeedDigitGroup A s start width key) l
  let P := forrelationTalLogProduct m l 1 p
  have hp' : p ≤ 1 := by
    calc
      p ≤ U.expect (fun _ => 1) := by
        unfold p FinDist.expect
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (U.nonneg x)
        change forrelationSeedAccept A s x ≤ 1
        unfold forrelationSeedAccept
        split_ifs <;> norm_num
      _ = 1 := FinDist.expect_const U 1
  have hq (key : Fin m × Bool × Fin (m + 1)) : 0 ≤ q key := by
    unfold q FinDist.expect
    apply Finset.sum_nonneg
    intro x _
    refine mul_nonneg (U.nonneg x) ?_
    unfold forrelationSeedDigitGroup forrelationPrefixFlag
    split_ifs <;> norm_num
  have hbound (key : Fin m × Bool × Fin (m + 1)) :
      W key ≤ M * q key * forrelationTalLogProduct m l 0 (q key) := by
    let T := forrelationPrefixFlagTree A s start width
      (forrelationAddressGroupTest A s key.1 (forrelationNodeDigitMark A s key.2.1 key.2.2))
    have he : T.acceptProb = forrelationSeedDigitGroup A s start width key :=
      funext (forrelation_seed_digit_group_acceptProb A s start width key)
    have hh := hind T
    dsimp only at hh
    rw [he] at hh
    exact hh
  have hsmall (key : Fin m × Bool × Fin (m + 1)) (hk : q key ≤ p / m) :
      W key ≤ (M * P) * (p / m) := by
    calc
      _ ≤ M * q key * forrelationTalLogProduct m l 0 (q key) := hbound key
      _ = M * (q key * forrelationTalLogProduct m l 0 (q key)) := mul_assoc _ _ _
      _ ≤ M * ((p / m) * P) := mul_le_mul_of_nonneg_left
        (forrelation_tal_log_small_mass_le hm hl hp hp' (hq key) hk) hM
      _ = _ := by ring
  have hlarge (key : Fin m × Bool × Fin (m + 1)) (hk : p / m ≤ q key) :
      W key ≤ (M * P) * q key := by
    calc
      _ ≤ M * q key * forrelationTalLogProduct m l 0 (q key) := hbound key
      _ ≤ M * q key * P := mul_le_mul_of_nonneg_left
        (forrelation_tal_log_large_mass_le hm hp hk) (mul_nonneg hM (hq key))
      _ = _ := by ring
  have hP : 0 ≤ P := forrelation_tal_log_product_nonneg ..
  refine (forrelation_interval_fourier_weight_of_group_threshold hm A s l start width (M * P)
    (mul_nonneg hM hP) hsmall hlarge).trans ?_
  change (M * P) * (4 * p + p * Real.sqrt (2 * (width : ℝ) * (1 - Real.log p))) ≤ _
  let R := 1 - Real.log p
  have hR : 1 ≤ R := by unfold R; linarith [Real.log_nonpos hp.le hp']
  have hw' : (1 : ℝ) ≤ width := by exact_mod_cast Nat.succ_le_of_lt hw
  have hW : 1 ≤ Real.sqrt width := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hw'
  have hL : 1 ≤ Real.sqrt R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR
  have hprod : 1 ≤ Real.sqrt width * Real.sqrt R := one_le_mul_of_one_le_of_one_le hW hL
  have hs : Real.sqrt (2 * (width : ℝ) * R) ≤ 2 * Real.sqrt width * Real.sqrt R := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (width : ℝ)), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    calc
      Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by norm_num
  have hsum : 4 * p + p * Real.sqrt (2 * (width : ℝ) * R) ≤ 6 * p * Real.sqrt width * Real.sqrt R := by
    have h1 := mul_le_mul_of_nonneg_left hs hp.le
    have h2 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 4 * p)
    nlinarith only [h1, h2]
  change (M * P) * (4 * p + p * Real.sqrt (2 * (width : ℝ) * R)) ≤
    6 * M * p * Real.sqrt width * forrelationTalLogProduct m (l + 1) 0 p
  calc
    _ ≤ (M * P) * (6 * p * Real.sqrt width * Real.sqrt R) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hM hP)
    _ = _ := by rw [forrelation_tal_log_product_succ]; change _ = 6 * M * p * Real.sqrt width * (Real.sqrt R * P); ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
