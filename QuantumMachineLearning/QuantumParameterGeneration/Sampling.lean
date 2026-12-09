module

public import QuantumMachineLearning.QuantumParameterGeneration.ShotComplexity
public import QuantumMachineLearning.QuantumParameterGeneration.Incompressibility
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
/-! G5 probability layer and the G10 success-probability cap.

The iid sample model of G5: `T` independent uniform samples on `Fin M` are
the uniform distribution on the finite record space `Fin T → Fin M`
(`PMF.uniformOfFintype`). We measure events under the discrete measurable
structure (the local `⊤` instance below: every set is measurable), which is
the faithful one for a finite record space; probabilities are counting
ratios.

* `card_unobservedEvent` / `card_recordSpace`: the pure counting core —
  exactly `(M-1)^T` records never hit a fixed coordinate `i`, out of `M^T`.
* `toMeasure_unobservedEvent_eq`: the exact probability that coordinate `i`
  is unobserved: `((M-1)/M)^T`.
* `toMeasure_existsUnobserved_le`: union bound over the `M` coordinates.
* `sufficient_shots`: the coupon-style sufficient sample budget —
  `M * log (M/δ) ≤ T` makes the probability of an unobserved coordinate at
  most `δ`.
* `toMeasure_allObserved_eq_zero`: with `T < M` full coverage is impossible,
  so the deterministic pigeonhole of `ShotComplexity.exists_unobserved`
  becomes: full coverage has probability `0`.
* `card_hitCorners_le` / `success_prob_le` (G10 δ quantification): under a
  uniform random Boolean-cube target, an ℓ₁ ε-covering attempt with `2ε<1`
  succeeds with probability at most `card ι / 2^M` — with polylog parameter
  bits the success probability on this family is exponentially small in `M`.

Scope: these are statements about the uniform record law and the covering
event; no independence beyond the product structure of the record space is
used, no concentration bound appears, and the ℓ₁ error of an estimator is
handled by `Estimation` deterministically. -/

@[expose] public section

set_option autoImplicit false

private theorem uniformFintype_toMeasure_apply {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Set α) [Fintype s] :
    (PMF.uniformOfFintype' α).toMeasure s = Fintype.card s / Fintype.card α := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_uniformOfFintype'_apply]

namespace Qatlib.QuantumParameterGeneration

section Record

variable (M T : ℕ)

local instance : MeasurableSpace (Fin T → Fin M) := ⊤

/-- Probability of a record event under `T` iid uniform samples on `Fin M`:
the `PMF.uniformOfFintype` measure of the record space `Fin T → Fin M`,
evaluated under the discrete measurable structure (`⊤`: every set is
measurable — the faithful σ-algebra for a finite space). -/
noncomputable def recordProb [NeZero M] (s : Set (Fin T → Fin M)) : ℝ :=
  ((PMF.uniformOfFintype' (Fin T → Fin M)).toMeasure s).toReal

/-- Counting core: exactly `(M-1)^T` records never hit the fixed
coordinate `i`. -/
theorem card_unobservedEvent [_neZeroM : NeZero M] (i : Fin M) :
    Fintype.card {f : Fin T → Fin M // ∀ t, f t ≠ i} = (M - 1) ^ T := by
  have h1 : Fintype.card {j : Fin M // j ≠ i} = M - 1 := by
    rw [Fintype.card_subtype_compl (p := fun j => j = i), Fintype.card_subtype_eq,
      Fintype.card_fin]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : Fin T) j => j ≠ i)),
    Fintype.card_fun, h1, Fintype.card_fin]

/-- Counting core: the record space has `M^T` elements. -/
theorem card_recordSpace : Fintype.card (Fin T → Fin M) = M ^ T := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Exact probability that the fixed coordinate `i` is unobserved after `T`
iid uniform samples: `((M-1)/M)^T`. -/
theorem prob_unobservedEvent_eq [NeZero M] (i : Fin M) :
    recordProb M T {f | ∀ t, f t ≠ i} =
      (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ T := by
    unfold recordProb
    have h1 := uniformFintype_toMeasure_apply
      (α := Fin T → Fin M) (s := {f | ∀ t, f t ≠ i})
    rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, card_recordSpace, Nat.cast_pow]
    have hc : Fintype.card {f : Fin T → Fin M // f ∈ {f | ∀ t, f t ≠ i}} =
        (M - 1) ^ T := by
      simp only [Set.mem_setOf_eq]
      exact card_unobservedEvent M T i
    rw [hc, Nat.cast_pow, div_pow]

/-- Union bound over the `M` coordinates: the probability of some unobserved
coordinate is at most `M * ((M-1)/M)^T`. -/
theorem prob_existsUnobserved_le [NeZero M] :
    recordProb M T {f | ∃ i, ∀ t, f t ≠ i} ≤
      (M : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ T := by
    unfold recordProb
    classical
    have hcardS : ∀ i : Fin M,
        (Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i)).card =
          (M - 1) ^ T := by
      intro i
      have h2 : (Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i)).card =
          Fintype.card {f : Fin T → Fin M // ∀ t, f t ≠ i} := by
        symm
        exact Fintype.card_of_subtype _
          (fun f => by simp [Finset.mem_filter, Finset.mem_univ])
      rw [h2, card_unobservedEvent M T i]
    have hbridge : ∀ S' : Finset (Fin T → Fin M),
        ((PMF.uniformOfFintype' (Fin T → Fin M)).toMeasure
            (↑S' : Set (Fin T → Fin M))).toReal =
          ((S'.card : ℕ) : ℝ) / (M : ℝ) ^ T := by
      intro S'
      have h1 := uniformFintype_toMeasure_apply
        (α := Fin T → Fin M) (s := (↑S' : Set _))
      rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ← Set.toFinset_card, Finset.toFinset_coe,
        card_recordSpace, Nat.cast_pow]
    have hev : (↑(Finset.biUnion (Finset.univ : Finset (Fin M))
        (fun i => Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i)) :
        Set (Fin T → Fin M))) = {f | ∃ i, ∀ t, f t ≠ i} := by
      ext f
      simp
    rw [← hev, hbridge]
    have hle : (Finset.biUnion (Finset.univ : Finset (Fin M))
        (fun i => Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i))).card ≤
        ∑ i ∈ (Finset.univ : Finset (Fin M)),
          (Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i)).card :=
      Finset.card_biUnion_le
    rw [Finset.sum_congr rfl (fun i _ => hcardS i), Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul] at hle
    have hstep : (((M * (M - 1) ^ T : ℕ) : ℝ)) / ((M : ℝ) ^ T) =
        (M : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ T := by
      push_cast
      rw [div_pow]
      ring
    calc ((Finset.biUnion (Finset.univ : Finset (Fin M))
          (fun i => Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i))).card : ℕ) /
        (M : ℝ) ^ T ≤ (((M * (M - 1) ^ T : ℕ) : ℝ)) / ((M : ℝ) ^ T) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
      _ = (M : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ T := hstep

/-- Coupon-style sufficient budget: `M * log (M/δ) ≤ T` makes the
probability of an unobserved coordinate at most `δ`. -/
theorem sufficient_shots (M : ℕ) [NeZero M] {δ : ℝ} (hδ : 0 < δ) {T : ℕ}
    (hT : (M : ℝ) * Real.log ((M : ℝ) / δ) ≤ (T : ℝ)) :
    recordProb M T {f | ∃ i, ∀ t, f t ≠ i} ≤ δ := by
  have hMn : (0 : ℕ) < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMn
  have hexp1 : (1 : ℝ) - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (M : ℝ)))
    linarith
  have hc : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub hMn]
    norm_num
  have hrw : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) = 1 - 1 / (M : ℝ) := by
    rw [hc, sub_div, div_self (ne_of_gt hM)]
  have hbase : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ≤ Real.exp (-(1 / (M : ℝ))) := by
    rw [hrw]
    exact hexp1
  have hnn : (0 : ℝ) ≤ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) :=
    div_nonneg (by positivity) (by positivity)
  have hpow : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (T : ℕ) ≤
      Real.exp (-(1 / (M : ℝ))) ^ (T : ℕ) :=
    pow_le_pow_left₀ hnn hbase T
  have hexpT : Real.exp (-(1 / (M : ℝ))) ^ (T : ℕ) =
      Real.exp (-((T : ℝ) / (M : ℝ))) := by
    have hrw2 : (-((T : ℝ) / (M : ℝ))) = (T : ℝ) * (-(1 / (M : ℝ))) := by ring
    rw [hrw2, Real.exp_nat_mul]
  have hdecay : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (T : ℕ) ≤
      Real.exp (-((T : ℝ) / (M : ℝ))) := hpow.trans (le_of_eq hexpT)
  have h1 : Real.log ((M : ℝ) / δ) ≤ (T : ℝ) / (M : ℝ) := by
    have hpre := (div_le_div_iff₀ hM hM).mpr (mul_le_mul_of_nonneg_right hT hM.le)
    rwa [mul_div_cancel_left₀ _ (ne_of_gt hM)] at hpre
  have h2 : Real.log (δ / (M : ℝ)) = -Real.log ((M : ℝ) / δ) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  have hdelta : Real.exp (-((T : ℝ) / (M : ℝ))) ≤ δ / (M : ℝ) := by
    have hpos : (0 : ℝ) < δ / (M : ℝ) := div_pos hδ hM
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)
  calc recordProb M T {f | ∃ i, ∀ t, f t ≠ i} ≤
        (M : ℝ) * (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (T : ℕ) :=
      prob_existsUnobserved_le M T
    _ ≤ (M : ℝ) * Real.exp (-((T : ℝ) / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ ≤ (M : ℝ) * (δ / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hdelta (by positivity)
    _ = δ := by field_simp

/-- Bernoulli-type lower bound: the probability that a fixed coordinate is
unobserved is at least `1 - T/M` (constant for `T <= M/2`). Together with
`sufficient_shots` this brackets the unobserved-coordinate event from both
sides; the remaining `log M` gap to the true coupon threshold is left
explicit. -/
theorem prob_unobserved_ge [NeZero M] (i : Fin M) :
    (1 : ℝ) - (T : ℝ) / (M : ℝ) ≤ recordProb M T {f | ∀ t, f t ≠ i} := by
  have hMn : (0 : ℕ) < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMn
  have hbern : (1 : ℝ) - (T : ℝ) / (M : ℝ) ≤
      (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ T := by
    have hle : -2 ≤ -((1 : ℝ) / (M : ℝ)) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMn
      have hup : (1 : ℝ) / (M : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hM]
        nlinarith
      linarith
    have h2 := one_add_mul_le_pow (a := -((1 : ℝ) / (M : ℝ))) hle T
    have hconv : (((M - 1 : ℕ) : ℝ) / (M : ℝ)) = 1 - 1 / (M : ℝ) := by
      have hc : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hMn]
        norm_num
      rw [hc, sub_div, div_self (ne_of_gt hM)]
    rw [hconv]
    calc (1 : ℝ) - (T : ℝ) / (M : ℝ) = 1 + (T : ℝ) * (-((1 : ℝ) / (M : ℝ))) := by
          field_simp
          ring
      _ ≤ (1 + (-((1 : ℝ) / (M : ℝ)))) ^ T := h2
      _ = (1 - 1 / (M : ℝ)) ^ T := by ring
  calc (1 : ℝ) - (T : ℝ) / (M : ℝ) ≤ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) ^ T := hbern
    _ = recordProb M T {f | ∀ t, f t ≠ i} := (prob_unobservedEvent_eq M T i).symm

/-- Matching-flavored failure lower bound: with `2 * T <= M` the probability
of an unobserved coordinate is at least `1/2` (failure is likely). Paired
with `sufficient_shots`, the constant-failure threshold lies in
`[M/2, M * log (2M)]` in this two-sided bracket. -/
theorem failure_prob_ge [NeZero M] (hT : 2 * T ≤ M) :
    (1 : ℝ) / 2 ≤ recordProb M T {f | ∃ i, ∀ t, f t ≠ i} := by
  have hMn : (0 : ℕ) < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMn
  have hmono : recordProb M T {f | ∀ t, f t ≠ 0} ≤
      recordProb M T {f | ∃ i, ∀ t, f t ≠ i} := by
    classical
    unfold recordProb
    have hval : ∀ S' : Finset (Fin T → Fin M),
        ((PMF.uniformOfFintype' (Fin T → Fin M)).toMeasure (↑S' : Set _)).toReal =
          ((S'.card : ℕ) : ℝ) / (M : ℝ) ^ T := by
      intro S'
      have h1 := uniformFintype_toMeasure_apply
        (α := Fin T → Fin M) (s := (↑S' : Set _))
      rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ← Set.toFinset_card, Finset.toFinset_coe,
        card_recordSpace, Nat.cast_pow]
    have hsub : (Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ 0)) ⊆
        (Finset.biUnion (Finset.univ : Finset (Fin M))
          (fun i : Fin M => Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i))) := by
      intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.mem_biUnion]
      refine ⟨0, Finset.mem_univ 0, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ f, hf.2⟩
    rw [show ({f : Fin T → Fin M | ∀ t, f t ≠ 0} : Set (Fin T → Fin M)) =
        (↑(Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ 0)) :
          Set (Fin T → Fin M)) by
        ext f; simp,
      show ({f : Fin T → Fin M | ∃ i, ∀ t, f t ≠ i} : Set (Fin T → Fin M)) =
        (↑(Finset.biUnion (Finset.univ : Finset (Fin M))
          (fun i : Fin M => Finset.univ.filter (fun f : Fin T → Fin M => ∀ t, f t ≠ i))) :
          Set (Fin T → Fin M)) by
        ext f; simp,
      hval, hval]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (by positivity)
  have hfrac : (1 : ℝ) / 2 ≤ (1 : ℝ) - (T : ℝ) / (M : ℝ) := by
    have hTm : (T : ℝ) / (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM (by norm_num : (0 : ℝ) < 2)]
      have hcast : (2 : ℝ) * (T : ℝ) ≤ (M : ℝ) := by
        rw [show ((2 : ℝ) * (T : ℝ)) = ((2 * T : ℕ) : ℝ) from by norm_num]
        exact_mod_cast hT
      linarith
    linarith
  exact hfrac.trans ((prob_unobserved_ge M T 0).trans hmono)

/-- With fewer shots than outcomes, full coverage is impossible: the
deterministic pigeonhole `ShotComplexity.exists_unobserved` says the
full-coverage event is empty, hence has probability `0`. -/
theorem prob_allObserved_eq_zero [NeZero M] (h : T < M) :
    recordProb M T {f | ∀ i, ∃ t, f t = i} = 0 := by
  unfold recordProb
  have hempty : {f : Fin T → Fin M | ∀ i, ∃ t, f t = i} = ∅ := by
    by_contra hne
    obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hcard : T < Fintype.card (Fin M) := by simpa [Fintype.card_fin] using h
    obtain ⟨i, hi⟩ := exists_unobserved T f hcard
    obtain ⟨t, ht⟩ := hf i
    exact hi t ht
  rw [hempty]
  have h1 := uniformFintype_toMeasure_apply
    (α := Fin T → Fin M) (s := (∅ : Set (Fin T → Fin M)))
  rw [h1]
  simp

end Record

section BoolCube

variable {M : ℕ}

local instance : MeasurableSpace (Fin M → Bool) := ⊤

/-- Probability of a Boolean-cube event under a uniform random target
corner (the `PMF.uniformOfFintype` measure under the discrete structure). -/
noncomputable def cubeProb [_unusedInstance2 : Nonempty (Fin M)] (s : Set (Fin M → Bool)) : ℝ :=
  ((PMF.uniformOfFintype' (Fin M → Bool)).toMeasure s).toReal

/-- The ε-hit corners inject into the parameter space (same triangle-and-
separation argument as `card_le_of_hits_boolCube`, packaged for the
success-probability statement). -/
theorem card_hitCorners_le {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι]
    (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1) :
    Fintype.card {b : Fin M → Bool // ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε} ≤
      Fintype.card ι := by
  classical
  have hsep : ∀ b : {b : Fin M → Bool // ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε},
      ∃ i : ι, l1dist (A i) (boolCube b.1) ≤ ε := fun b => b.2
  choose f hf using hsep
  have hinj : Function.Injective f := by
    intro b c hab
    by_contra hne
    have hbc : (b : Fin M → Bool) ≠ (c : Fin M → Bool) := fun h => hne (Subtype.ext h)
    have h1 : 1 ≤ l1dist (boolCube (b : Fin M → Bool)) (boolCube (c : Fin M → Bool)) :=
      l1dist_boolCube_ge_one hbc
    have hb := hf b
    rw [l1dist_symm] at hb
    have hc := hf c
    rw [← hab] at hc
    have h2 : l1dist (boolCube (b : Fin M → Bool)) (boolCube (c : Fin M → Bool)) ≤
        l1dist (boolCube (b : Fin M → Bool)) (A (f b)) +
        l1dist (A (f b)) (boolCube (c : Fin M → Bool)) :=
      l1dist_triangle _ _ _
    have h3 := h2.trans (add_le_add hb hc)
    linarith
  exact Fintype.card_le_of_injective _ hinj

/-- G10 success-probability quantification: under a uniform random target
corner, an ℓ₁ ε-covering attempt (any family `A` indexed by `ι`, `2ε < 1`)
succeeds with probability at most `card ι / 2^M`. With polylog parameter
bits, `card ι ≤ 2 ^ polylog M` and the success probability on this family
is `2 ^ -(M - polylog M)` — exponentially small in `M`. -/
theorem success_prob_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty (Fin M)]
    (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1) :
    cubeProb {b | ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε} ≤
      (Fintype.card ι : ℝ) / 2 ^ M := by
  unfold cubeProb
  have h1 := uniformFintype_toMeasure_apply
    (α := Fin M → Bool) (s := {b | ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε})
  rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hspace : Fintype.card (Fin M → Bool) = 2 ^ M := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hspace]
  have hc : Fintype.card {b : Fin M → Bool // b ∈ {b | ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε}} ≤
      Fintype.card ι := by
    simp only [Set.mem_setOf_eq]
    exact card_hitCorners_le A hε
  simp only [Set.mem_setOf_eq] at hc
  push_cast
  refine div_le_div_of_nonneg_right (by exact_mod_cast hc) ?_
  positivity

end BoolCube

end Qatlib.QuantumParameterGeneration
