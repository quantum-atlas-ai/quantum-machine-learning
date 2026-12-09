import QuantumMachineLearning.QuantumParameterGeneration.EmpiricalMissingMass

/-! Full-type consumers of the pathwise G5 identities for actual record sequences. -/
set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

example {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) :
    (∑ i : Fin M, ((Finset.univ.filter fun t => shots t = i).card:ℝ)/T) = 1 :=
  empiricalFreq_sum_one shots hT

example {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) (p : Fin M → ℝ)
    (hp : ∀ i, 0≤p i) (hs : ∑ i, p i = 1) :
    (∑ i, |empFreq shots i - p i|) =
      2*((∑ i ∈ (Finset.univ.image shots)ᶜ, p i) +
        ∑ i ∈ Finset.univ.image shots, max (p i - empFreq shots i) 0) :=
  empirical_l1_decomposition shots hT p hp hs

example {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) (p : Fin M → ℝ)
    (hp : ∀ i, 0≤p i) (hs : ∑ i, p i = 1) :
    2*(∑ i ∈ (Finset.univ.image shots)ᶜ, p i) ≤ ∑ i, |empFreq shots i - p i| :=
  empirical_l1_ge_two_missing shots hT p hp hs

example {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) (p : Fin M → ℝ)
    (hp : ∀ i, 0≤p i) (hs : ∑ i, p i = 1) (dom : ∀ i ∈ Finset.univ.image shots, p i ≤ empFreq shots i) :
    (∑ i, |empFreq shots i - p i|) = 2*(∑ i ∈ (Finset.univ.image shots)ᶜ, p i) :=
  empirical_l1_eq_two_missing_of_observed shots hT p hp hs dom

example {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) (p : Fin M → ℝ)
    (hp : ∀ i, 0≤p i) (hs : ∑ i, p i = 1) (hmax : ∀ i, (T:ℝ)*p i ≤ 1) :
    (∑ i, |empFreq shots i - p i|) = 2*(∑ i ∈ (Finset.univ.image shots)ᶜ, p i) :=
  empirical_l1_eq_two_missing_sparse shots hT p hp hs hmax

example {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) (hTM : T ≤ M) :
    (∑ i, |empFreq shots i - 1/(M:ℝ)|) = 2*((Finset.univ.image shots)ᶜ.card : ℝ)/M :=
  empirical_uniform_l1_eq_two_missing shots hT hTM

-- Occupancy-state interface: K is the number of distinct observed outcomes.
example {M T : ℕ} (shots : Fin T → Fin M) (hT : 0<T) (hTM : T ≤ M) :
    (∑ i, |empFreq shots i - 1/(M:ℝ)|) =
      2*((M - (Finset.univ.image shots).card : ℕ) : ℝ)/M := by
  simpa only [Finset.card_compl, Fintype.card_fin] using
    empirical_uniform_l1_eq_two_missing shots hT hTM

example {M : ℕ} (shots : Fin 0 → Fin M) (p : Fin M → ℝ)
    (hp : ∀ i, 0≤p i) (hs : ∑ i, p i = 1) : (∑ i, |empFreq shots i - p i|) = 1 :=
  empirical_l1_zero_shots_law shots p hp hs

-- A repeated shot means only one of the three possible slots is observed:
-- missing mass is 2/3, not (M−T)/M = 1/3.
example : (∑ i, |empFreq (fun _ : Fin 2 => (0:Fin 3)) i - 1/(3:ℝ)|) = 4/3 := by
  have h := empirical_uniform_l1_eq_two_missing (fun _ : Fin 2 => (0:Fin 3)) (by decide) (by decide)
  have hc : ((Finset.univ.image (fun _ : Fin 2 => (0:Fin 3)))ᶜ).card = 2 := by decide
  norm_num [hc] at h ⊢
  exact h

-- All slots observed does not imply zero error when Tp_i exceeds one:
-- on the record (0,1), p=(3/4,1/4), the empirical error is 1/2.
example : (∑ i : Fin 2, |empFreq (fun t : Fin 2 => t) i -
    (if i=0 then 3/(4:ℝ) else 1/4)|) = 1/2 := by
  have hz : (Finset.univ.filter fun t : Fin 2 => t=0).card = 1 := by decide
  have ho : (Finset.univ.filter fun t : Fin 2 => t=1).card = 1 := by decide
  norm_num [Fin.sum_univ_two,empFreq,hz,ho]

#print axioms empiricalFreq_sum_one
#print axioms empirical_l1_decomposition
#print axioms empirical_l1_ge_two_missing
#print axioms empirical_l1_eq_two_missing_of_observed
#print axioms empirical_l1_eq_two_missing_sparse
#print axioms empirical_uniform_l1_eq_two_missing
#print axioms empirical_l1_zero_shots_law

end Qatlib.QuantumParameterGeneration
