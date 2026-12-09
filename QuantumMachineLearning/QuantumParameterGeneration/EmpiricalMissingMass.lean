module

public import QuantumMachineLearning.QuantumParameterGeneration.Estimation

/-!
# Exact empirical ℓ₁ error decomposition

On a realized nonempty sample the empirical distribution has total mass one.
Its unhalved ℓ₁ error is twice its total deficit: all true mass on unobserved
slots, plus any remaining deficit on observed slots. The theorem uses the
existing `empFreq` on an actual sequence, not an arbitrary histogram surrogate.
No iid or concentration hypothesis is needed for these pathwise claims.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

theorem empiricalFreq_sum_one {M T : ℕ} (shots : Fin T → Fin M) (hT : 0 < T) :
    ∑ i, empFreq shots i = 1 := by
  have h : (∑ i : Fin M, (Finset.univ.filter fun t => shots t = i).card) = T := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ shots
  unfold empFreq
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h]
  exact mul_inv_cancel₀ (by exact_mod_cast hT.ne')

private theorem zero_of_unseen {M T : ℕ} (shots : Fin T → Fin M) {i : Fin M}
    (hi : i ∈ (Finset.univ.image shots)ᶜ) : empFreq shots i = 0 := by
  have hn := Finset.mem_compl.mp hi
  have hf : (Finset.univ.filter fun t => shots t = i) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun t ht he => ?_
    exact hn (Finset.mem_image.mpr ⟨t,ht,he⟩)
  simp [empFreq,hf]

/-- Exact pointwise-in-samples decomposition, including repeated outcomes. -/
theorem empirical_l1_decomposition {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T)
    (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, |empFreq shots i - p i|) =
      2 * ((∑ i ∈ (Finset.univ.image shots)ᶜ, p i) +
           ∑ i ∈ Finset.univ.image shots, max (p i - empFreq shots i) 0) := by
  let S := Finset.univ.image shots
  let d := fun i => max (p i - empFreq shots i) 0
  have point (i) : |empFreq shots i - p i| = (empFreq shots i - p i) + 2*d i := by
    dsimp [d]
    by_cases h : p i ≤ empFreq shots i
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · have hh := le_of_not_ge h
      rw [abs_of_nonpos (sub_nonpos.mpr hh), max_eq_left (sub_nonneg.mpr hh)]
      ring
  have hzero : (∑ i ∈ Sᶜ, d i) = ∑ i ∈ Sᶜ, p i := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [d]
    rw [zero_of_unseen shots hi, sub_zero, max_eq_left (hp i)]
  have hsplit : (∑ i, d i) = (∑ i ∈ Sᶜ, p i) + ∑ i ∈ S, d i := by
    calc
      _ = ∑ i ∈ S ∪ Sᶜ, d i := by rw [Finset.union_compl]
      _ = _ := by
        rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_compl.mp hb) ha), hzero, add_comm]
  calc
    _ = ∑ i, ((empFreq shots i - p i) + 2*d i) := Finset.sum_congr rfl fun i _ => point i
    _ = 2 * ∑ i, d i := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, empiricalFreq_sum_one shots hT, hs,
        sub_self, zero_add, Finset.mul_sum]
    _ = _ := by rw [hsplit]

/-- General factor-two lower bound. Strict excess is possible on an observed slot. -/
theorem empirical_l1_ge_two_missing {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T)
    (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    2 * (∑ i ∈ (Finset.univ.image shots)ᶜ, p i) ≤ ∑ i, |empFreq shots i - p i| := by
  rw [empirical_l1_decomposition shots hT p hp hs]
  have h := Finset.sum_nonneg (s := Finset.univ.image shots) (fun i _ => le_max_right (p i - empFreq shots i) 0)
  linarith

/-- Equality if the empirical mass dominates p on every observed coordinate. -/
theorem empirical_l1_eq_two_missing_of_observed {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T)
    (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hobs : ∀ i ∈ Finset.univ.image shots, p i ≤ empFreq shots i) :
    (∑ i, |empFreq shots i - p i|) = 2 * (∑ i ∈ (Finset.univ.image shots)ᶜ, p i) := by
  rw [empirical_l1_decomposition shots hT p hp hs,
    Finset.sum_eq_zero (fun i hi => max_eq_right (sub_nonpos.mpr (hobs i hi))), add_zero]

/-- Sparse regime: Tp_i≤1 for all i suffices, including equality. -/
theorem empirical_l1_eq_two_missing_sparse {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T)
    (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hsmall : ∀ i, (T:ℝ)*p i ≤ 1) :
    (∑ i, |empFreq shots i - p i|) = 2 * (∑ i ∈ (Finset.univ.image shots)ᶜ, p i) := by
  apply empirical_l1_eq_two_missing_of_observed shots hT p hp hs
  intro i hi
  obtain ⟨t,ht,hit⟩ := Finset.mem_image.mp hi
  have hf : 1 ≤ (Finset.univ.filter fun u => shots u = i).card :=
    Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hit⟩⟩
  apply (le_div_iff₀ (show 0 < (T:ℝ) by exact_mod_cast hT)).mpr
  rw [mul_comm]
  exact (hsmall i).trans (by exact_mod_cast hf)

/-- Uniform M-outcome specialization, valid on every nonempty record with T≤M. -/
theorem empirical_uniform_l1_eq_two_missing {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) (hTM : T≤M) :
    (∑ i, |empFreq shots i - 1/(M:ℝ)|) = 2 * ((Finset.univ.image shots)ᶜ.card : ℝ)/M := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast (lt_of_lt_of_le hT hTM)
  have hs : (∑ _ : Fin M, 1/(M:ℝ)) = 1 := by simp [hM.ne']
  have hb (i : Fin M) : (T:ℝ) * (1/(M:ℝ)) ≤ 1 := by
    rw [mul_one_div]
    apply (div_le_one hM).mpr
    exact_mod_cast hTM
  rw [empirical_l1_eq_two_missing_sparse shots hT _ (fun _ => by positivity) hs hb]
  simp
  ring

/-- Zero-vector convention for no records, stated separately for every law. -/
theorem empirical_l1_zero_shots_law {M : ℕ} (shots : Fin 0 → Fin M)
    (p : Fin M → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∑ i, |empFreq shots i - p i|) = 1 := by
  simpa [empFreq, abs_of_nonneg (hp _)] using hs

end Qatlib.QuantumParameterGeneration
