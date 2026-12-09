module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationBiasingProbability
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!

# Summing the biasing witnesses in E.22

For each nonempty set of parity coordinates, the conditioning witness
records only the fixed indices and their block values. A fixed-length
record with unused positions padded by none counts these witnesses,
including empty conditioning. We then sum over the parity sets.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private theorem union_mass_le {ι X : Type*} [Fintype X] (p : FinDist X)
    (U : Finset ι) (E : ι → X → Prop)
    [∀ i, DecidablePred (E i)] [DecidablePred (fun x => ∃ i ∈ U, E i x)] :
    eventMass p (fun x => ∃ i ∈ U, E i x) ≤ ∑ i ∈ U, eventMass p (E i) := by
  simp only [eventMass, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hnonneg (i : ι) : 0 ≤ (if E i x then p.prob x else 0) := by
    split
    · exact p.nonneg x
    · exact le_rfl
  by_cases h : ∃ i ∈ U, E i x
  · rw [ite_eq_left h]
    obtain ⟨i, hi, hix⟩ := h
    calc
      _ = (if E i x then p.prob x else 0) := (ite_eq_left hix).symm
      _ ≤ _ := Finset.single_le_sum (fun j _ => hnonneg j) hi
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun j _ => hnonneg j)

private abbrev BoundedTableAssignment (N b m : ℕ) :=
  Σ J : {J : Finset (Fin N) // J.card ≤ m}, ↥J.val → BitString b

private def packedAssignment {N b m : ℕ} (w : BoundedTableAssignment N b m) (i : Fin m) :
    Option (Fin N × BitString b) :=
  if hi : i.val < w.1.val.card then
    let j := queryEnumeration w.1.val ⟨i.val, hi⟩
    some (j.val, w.2 j)
  else none

private theorem packedAssignment_has {N b m : ℕ} (w : BoundedTableAssignment N b m)
    (j : ↥w.1.val) : ∃ i, packedAssignment w i = some (j.val, w.2 j) := by
  let k := (queryEnumeration w.1.val).symm j
  refine ⟨⟨k.val, k.isLt.trans_le w.1.property⟩, ?_⟩
  unfold packedAssignment
  rw [dite_eq_left k.isLt]
  change some ((queryEnumeration w.1.val k).val, w.2 (queryEnumeration w.1.val k)) = _
  simp [k]

private theorem packedAssignment_get {N b m : ℕ} (w : BoundedTableAssignment N b m)
    (i : Fin m) (x : Fin N) (a : BitString b) (h : packedAssignment w i = some (x, a)) :
    ∃ hx : x ∈ w.1.val, w.2 ⟨x, hx⟩ = a := by
  unfold packedAssignment at h
  split at h
  · rename_i hi
    let j := queryEnumeration w.1.val ⟨i.val, hi⟩
    change some (j.val, w.2 j) = some (x, a) at h
    have hp := Option.some.inj h
    have hjx : j.val = x := congrArg Prod.fst hp
    have hx : x ∈ w.1.val := hjx ▸ j.property
    refine ⟨hx, ?_⟩
    have hj : (⟨x, hx⟩ : ↥w.1.val) = j := Subtype.ext hjx.symm
    rw [hj]
    exact congrArg Prod.snd hp
  · cases h

private theorem packedAssignment_injective (N b m : ℕ) :
    Function.Injective (packedAssignment : BoundedTableAssignment N b m → _) := by
  intro w v h
  have subset_of_eq (u u' : BoundedTableAssignment N b m)
      (he : packedAssignment u = packedAssignment u') : u.1.val ⊆ u'.1.val := by
    intro x hx
    obtain ⟨i, hi⟩ := packedAssignment_has u ⟨x, hx⟩
    rw [he] at hi
    exact (packedAssignment_get u' i x (u.2 ⟨x, hx⟩) hi).choose
  have hsets : w.1 = v.1 := Subtype.ext
    (Finset.Subset.antisymm (subset_of_eq w v h) (subset_of_eq v w h.symm))
  rcases w with ⟨J, f⟩
  rcases v with ⟨K, g⟩
  change J = K at hsets
  subst K
  have hfg : f = g := by
    funext j
    obtain ⟨i, hi⟩ := packedAssignment_has (⟨J, f⟩ : BoundedTableAssignment N b m) j
    rw [h] at hi
    obtain ⟨_, hval⟩ := packedAssignment_get
      (⟨J, g⟩ : BoundedTableAssignment N b m) i j.val (f j) hi
    exact hval.symm
  rw [hfg]

private theorem log2_nat_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ Real.logb 2 (N : ℝ) := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast hN)
  simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

private theorem assignment_count_le {N b s m : ℕ} {c ε : ℝ} (hN : 2 ≤ N) (hc : 4 ≤ c)
    (hb : c * Real.logb 2 N ≤ b) (hm : (m : ℝ) ≤ 2 * s / (c * ε)) :
    (Fintype.card (BoundedTableAssignment N b m) : ℝ) ≤
      (2 : ℝ) ^ (3 * b * s / (c * ε)) := by
  let L := Real.logb 2 (N : ℝ)
  have hL : 1 ≤ L := log2_nat_ge_one hN
  have hcard : Fintype.card (BoundedTableAssignment N b m) ≤ (N * 2 ^ b + 1) ^ m := by
    have h := Fintype.card_le_of_injective _ (packedAssignment_injective N b m)
    simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Nat.add_comm] using h
  have hcard' : (Fintype.card (BoundedTableAssignment N b m) : ℝ) ≤
      ((N : ℝ) * 2 ^ b + 1) ^ m := by exact_mod_cast hcard
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNpow : (2 : ℝ) ^ L = N := Real.rpow_logb (by norm_num) (by norm_num) hNpos
  have hbase : (N : ℝ) * 2 ^ b + 1 ≤ (2 : ℝ) ^ (1 + L + b) := by
    have hx : (1 : ℝ) ≤ (N : ℝ) * 2 ^ b := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (one_le_pow₀ (by norm_num))
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, hNpow, Real.rpow_natCast]
    linarith
  have hfactor : (1 + L + (b : ℝ)) ≤ (3 / 2 : ℝ) * b := by
    change c * L ≤ (b : ℝ) at hb
    have hL₄ := mul_le_mul_of_nonneg_right hc (show 0 ≤ L by linarith)
    linarith
  refine hcard'.trans ((pow_le_pow_left₀ (by positivity) hbase m).trans ?_)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + L + b)) m,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ (3 / 2 * (b : ℝ)) * m := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg m)
    _ ≤ (3 / 2 * (b : ℝ)) * (2 * s / (c * ε)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

namespace NOPE

variable {N T b : ℕ} (task : NOPE N T b)

/-- A parity set witnesses bias under some admissible conditioning assignment. -/
def BiasOnSet (situation : Bool) (F S : Finset (Fin N)) (R : Finset task.SideTable)
    (δ ε : ℝ) (x : task.SideTable) : Prop :=
  ∃ J ⊆ F \ S, ∃ values : task.SideTable, ∃ hJ : (densityFiber R J values).Nonempty,
    (ε * b * J.card + tableFiberExcess δ R J values - 2) / Real.logb 2 N ≤ (S.card : ℝ) ∧
    (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card <
      bitBias (uniformOnSupport (densityFiber R J values) hJ)
        (fun y => xorRecord (task.queryRecord situation S x y))

private theorem fill_assignment_fiber (R : Finset task.SideTable) (J : Finset (Fin N))
    (values : task.SideTable) :
    densityFiber R J (fillFreeTable J (freeTable J values) (fun _ _ => false)) =
      densityFiber R J values := by
  ext x
  simp only [mem_densityFiber]
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun i hi => by simpa [fillFreeTable, freeTable, hi] using he i hi⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun i hi => by simpa [fillFreeTable, freeTable, hi] using he i hi⟩

private def AssignmentBias (situation : Bool) (F S : Finset (Fin N))
    (R : Finset task.SideTable) (δ ε : ℝ) (J : Finset (Fin N))
    (values x : task.SideTable) : Prop :=
  J ⊆ F \ S ∧ ∃ hJ : (densityFiber R J values).Nonempty,
    (ε * b * J.card + tableFiberExcess δ R J values - 2) / Real.logb 2 N ≤ (S.card : ℝ) ∧
    (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card <
      bitBias (uniformOnSupport (densityFiber R J values) hJ)
        (fun y => xorRecord (task.queryRecord situation S x y))

private theorem assignmentBias_mass_le_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : κ + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F S : Finset (Fin N)} (hSF : S ⊆ F) (hS : S.Nonempty)
    {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R)
    (J : Finset (Fin N)) (values : task.SideTable) :
    eventMass (uniformOnSupport A hA) (task.AssignmentBias situation F S R δ₁ ε J values) ≤
      (2 : ℝ) ^ (-(γ + 5 / (c * ε)) * b * S.card) := by
  let p := uniformOnSupport A hA
  let P := task.AssignmentBias situation F S R δ₁ ε J values
  by_cases hgood : J ⊆ F \ S ∧ ∃ hJ : (densityFiber R J values).Nonempty,
      (ε * b * J.card + tableFiberExcess δ₁ R J values - 2) / Real.logb 2 N ≤ (S.card : ℝ)
  · obtain ⟨hJF, hJ, hdeg⟩ := hgood
    let E (x : task.SideTable) := (1 / 2 : ℝ) * (((2 : ℝ) * N)⁻¹) ^ S.card <
      bitBias (uniformOnSupport (densityFiber R J values) hJ)
        (fun y => xorRecord (task.queryRecord situation S x y))
    have he : ∀ x, P x → E x := by
      rintro x ⟨_, _, _, hx⟩
      exact hx
    exact (eventMass_mono p P E he).trans
      (task.fixed_biasingWitness_mass_le_of_parityBound henc hN situation hc hε hε₁ hεb hb hδ₁ hτ hSF hS
        (hJF.trans Finset.sdiff_subset) hA hR hdA hdR values hJ hdeg)
  · have hempty : ∀ x, P x → False := by
      rintro x ⟨hJF, hJ, hdeg, _⟩
      exact hgood ⟨hJF, hJ, hdeg⟩
    refine (eventMass_mono p P (fun _ => False) hempty).trans ?_
    simp only [eventMass, Finset.sum_filter, ↓reduceIte, Finset.sum_const_zero]
    positivity

/-- Union over all coordinate restrictions and their values for one nonempty
parity set. The conditional assignment is represented only on its own coordinates. -/
theorem biasOnSet_mass_le_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : κ + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F S : Finset (Fin N)} (hSF : S ⊆ F) (hS : S.Nonempty)
    {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    eventMass (uniformOnSupport A hA) (task.BiasOnSet situation F S R δ₁ ε) ≤
      (2 : ℝ) ^ (-(γ + 2 / (c * ε)) * b * S.card) := by
  let M : ℝ := 2 * (S.card : ℝ) / (c * ε)
  let m := ⌊M⌋₊
  let p := uniformOnSupport A hA
  let values (w : BoundedTableAssignment N b m) : task.SideTable :=
    fillFreeTable w.1.val w.2 (fun _ _ => false)
  let E (w : BoundedTableAssignment N b m) :=
    task.AssignmentBias situation F S R δ₁ ε w.1.val (values w)
  let B := (2 : ℝ) ^ (-(γ + 5 / (c * ε)) * b * S.card)
  have hc0 : 0 < c := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcover : ∀ x, task.BiasOnSet situation F S R δ₁ ε x →
      ∃ w ∈ (Finset.univ : Finset (BoundedTableAssignment N b m)), E w x := by
    rintro x ⟨J, hJFS, y, hJ, hdeg, hbias⟩
    have hJF : J ⊆ F := hJFS.trans Finset.sdiff_subset
    have hsize : J.card ≤ m := Nat.le_floor
      (biasingWitness_conditioning_bounds hN hc0 hε hε₁ hεb hb hδ₁ hJF hdR y hJ hdeg).2
    let w : BoundedTableAssignment N b m := ⟨⟨J, hsize⟩, freeTable J y⟩
    have hf : densityFiber R J (values w) = densityFiber R J y := task.fill_assignment_fiber R J y
    have hx : tableFiberExcess δ₁ R J (values w) = tableFiberExcess δ₁ R J y := by
      simp only [tableFiberExcess, hf]
    have hJ' : (densityFiber R J (values w)).Nonempty := hf ▸ hJ
    refine ⟨w, Finset.mem_univ _, ?_⟩
    change task.AssignmentBias situation F S R δ₁ ε J (values w) x
    refine ⟨hJFS, hJ', ?_, ?_⟩
    · simpa only [hx] using hdeg
    · simpa only [hf] using hbias
  have hpoint (w : BoundedTableAssignment N b m) : eventMass p (E w) ≤ B :=
    task.assignmentBias_mass_le_of_parityBound henc hN situation hc0 hε hε₁ hεb hb hδ₁ hτ hSF hS
      hA hR hdA hdR w.1.val (values w)
  have hcount := assignment_count_le (b := b) hN hc hb (Nat.floor_le hM)
  calc
    _ ≤ eventMass p (fun x => ∃ w ∈ (Finset.univ : Finset (BoundedTableAssignment N b m)), E w x) :=
      eventMass_mono p _ _ hcover
    _ ≤ ∑ w, eventMass p (E w) := union_mass_le p Finset.univ E
    _ ≤ ∑ _ : BoundedTableAssignment N b m, B := Finset.sum_le_sum (fun w _ => hpoint w)
    _ = (Fintype.card (BoundedTableAssignment N b m) : ℝ) * B := by simp
    _ ≤ (2 : ℝ) ^ (3 * b * S.card / (c * ε)) * B :=
      mul_le_mul_of_nonneg_right hcount (by dsimp [B]; positivity)
    _ = _ := by
      dsimp only [B]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

end NOPE

private theorem nonempty_parity_sets_sum_le {N b : ℕ} {c ε γ : ℝ}
    (hN : 2 ≤ N) (hc : 0 < c) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 ≤ γ)
    (hb : c * Real.logb 2 N ≤ b) :
    (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => S.Nonempty),
      (2 : ℝ) ^ (-(γ + 2 / (c * ε)) * b * S.card)) ≤ (2 : ℝ) ^ (-γ * b) := by
  let sets := Finset.univ.filter fun S : Finset (Fin N) => S.Nonempty
  let L := Real.logb 2 (N : ℝ)
  let d := c * ε
  let a := γ * (b : ℝ) + (b : ℝ) / d
  let q := (2 : ℝ) ^ (-a)
  let f (k : ℕ) := (2 : ℝ) ^ (-(γ + 2 / d) * b * k)
  have hL : 1 ≤ L := log2_nat_ge_one hN
  have hd : 0 < d := mul_pos hc hε
  have hLbudget : L ≤ (b : ℝ) / d := by
    apply (le_div_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hc.le (show 0 ≤ L by linarith))
    calc
      _ = ε * (c * L) := by dsimp [d]; ring
      _ ≤ c * L := by simpa only [one_mul] using h
      _ ≤ b := hb
  have ha : 1 ≤ a := by
    dsimp only [a]
    linarith only [hL, hLbudget, mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) b)]
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hqh : q ≤ 1 / 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_neg_one, one_div]
  have hqk (k : ℕ) : q ^ k = (2 : ℝ) ^ (-a * k) := by
    change ((2 : ℝ) ^ (-a)) ^ k = _
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hNpow : (2 : ℝ) ^ L = N := Real.rpow_logb (by norm_num) (by norm_num)
    (by exact_mod_cast (show 0 < N by omega))
  have hmaps : ∀ S ∈ sets, S.card ∈ Finset.Ico 1 (N + 1) := by
    intro S hS
    have hne := (Finset.mem_filter.mp hS).2
    have hsN : S.card ≤ N := by simpa only [Fintype.card_fin] using S.card_le_univ
    exact Finset.mem_Ico.mpr ⟨hne.card_pos, Nat.lt_succ_of_le hsN⟩
  have hcount (k : ℕ) : (sets.filter fun S => S.card = k).card ≤ N ^ k := by
    calc
      _ ≤ ((Finset.univ : Finset (Fin N)).powersetCard k).card := by
        apply Finset.card_le_card
        intro S hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
      _ = N.choose k := by rw [Finset.card_powersetCard, Finset.card_fin]
      _ ≤ _ := Nat.choose_le_pow _ _
  have hweight (k : ℕ) : ((N : ℝ) ^ k) * f k ≤ q ^ k := by
    rw [hqk, ← hNpow, ← Real.rpow_natCast ((2 : ℝ) ^ L) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [f]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp only [a]
    nlinarith only [mul_le_mul_of_nonneg_right hLbudget (Nat.cast_nonneg (α := ℝ) k),
      show (2 / d) * (b : ℝ) * k = 2 * ((b : ℝ) / d) * k by ring]
  have hgeom : (∑ k ∈ Finset.Ico 1 (N + 1), q ^ k) ≤ 2 * q := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, pow_add, pow_one, ← Finset.mul_sum]
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range N, q ^ k := Finset.sum_nonneg fun k _ => pow_nonneg hq0 k
    have hsum := geom_sum_mul_of_le_one (hqh.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) N
    have hhalf : (1 / 2 : ℝ) ≤ 1 - q := by linarith
    have htwo : (∑ k ∈ Finset.range N, q ^ k) ≤ 2 := by
      nlinarith only [hsum, mul_le_mul_of_nonneg_left hhalf hsum0, pow_nonneg hq0 N]
    exact (mul_le_mul_of_nonneg_left htwo hq0).trans_eq (mul_comm q 2)
  change (∑ S ∈ sets, f S.card) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps f]
  calc
    _ ≤ ∑ k ∈ Finset.Ico 1 (N + 1), q ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hcount' : ((sets.filter fun S => S.card = k).card : ℝ) ≤ (N : ℝ) ^ k := by
        exact_mod_cast hcount k
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcount' (by dsimp [f]; positivity)).trans (hweight k)
    _ ≤ 2 * q := hgeom
    _ = (2 : ℝ) ^ (1 - a) := by rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      dsimp only [a]
      linarith only [hL, hLbudget])

namespace NOPE

variable {N T b : ℕ} (task : NOPE N T b)

/-- The E.22 bound on failure of (437) under a parity rectangle bound.
The current free coordinates may be a proper subset of the ambient addresses. -/
theorem biasingTable_mass_le_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 ≤ γ) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : κ + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F : Finset (Fin N)} {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    eventMass (uniformOnSupport A hA) (fun x => ¬ task.NonbiasingTable situation F x R δ₁ ε) ≤
      (2 : ℝ) ^ (-γ * b) := by
  let sets := Finset.univ.filter fun S : Finset (Fin N) => S.Nonempty
  let p := uniformOnSupport A hA
  let E (S : Finset (Fin N)) (x : task.SideTable) := S ⊆ F ∧ task.BiasOnSet situation F S R δ₁ ε x
  have hcover : ∀ x, ¬ task.NonbiasingTable situation F x R δ₁ ε → ∃ S ∈ sets, E S x := by
    intro x hx
    by_contra h
    apply hx
    intro S hSF hS J hJF y hJ hdeg
    apply not_lt.mp
    intro hbias
    exact h ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩,
      hSF, J, hJF, y, hJ, hdeg, hbias⟩
  have hpoint (S : Finset (Fin N)) (hS : S ∈ sets) :
      eventMass p (E S) ≤ (2 : ℝ) ^ (-(γ + 2 / (c * ε)) * b * S.card) := by
    by_cases hSF : S ⊆ F
    · exact (eventMass_mono p (E S) _ (fun _ h => h.2)).trans
        (task.biasOnSet_mass_le_of_parityBound henc hN situation hc hε hε₁ hεb hb hδ₁ hτ hSF
          (Finset.mem_filter.mp hS).2 hA hR hdA hdR)
    · simp only [E, hSF, false_and, eventMass, Finset.sum_filter, ↓reduceIte, Finset.sum_const_zero]
      positivity
  calc
    _ ≤ eventMass p (fun x => ∃ S ∈ sets, E S x) := eventMass_mono p _ _ hcover
    _ ≤ ∑ S ∈ sets, eventMass p (E S) := union_mass_le p sets E
    _ ≤ ∑ S ∈ sets, (2 : ℝ) ^ (-(γ + 2 / (c * ε)) * b * S.card) := Finset.sum_le_sum hpoint
    _ ≤ _ := nonempty_parity_sets_sum_le hN (by linarith) hε hε₁ hγ hb

/-- The two dangerous conditions in Definition E.21, evaluated in the
simulator's actual full-table support. Each answer restriction defines one fiber. -/
def DangerousTable (situation : Bool) (F : Finset (Fin N)) (x : task.SideTable)
    (R : Finset task.SideTable) (δ ε : ℝ) : Prop :=
  ∃ I ⊆ F, ∃ answers : Fin N → Bool,
    let out := task.restrictQueriedValues situation I x answers R
    (out.card : ℝ) < (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ∨
      ¬ denseOnTables (δ - ε) (F \ I) out

/-- Lemma E.22 under a parity rectangle bound, for independent uniform draws
from the simulator's two full-table supports. -/
theorem dangerousTable_mass_le_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 ≤ γ) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : κ + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F : Finset (Fin N)} {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    eventMass (uniformOnSupport A hA) (fun x => task.DangerousTable situation F x R δ₁ ε) ≤
      (2 : ℝ) ^ (-γ * b) := by
  refine (eventMass_mono _ _ _ ?_).trans
    (task.biasingTable_mass_le_of_parityBound henc hN situation hc hε hε₁ hγ hεb hb hδ₁ hτ hA hR hdA hdR)
  rintro x ⟨I, hIF, answers, hd⟩ hn
  obtain ⟨hmass, _, hdense⟩ :=
    task.queried_density_of_nonbiasing hN situation F I hIF x R hR answers hεb hdR hn
  exact hd.elim (not_lt.mpr hmass) (fun h => h hdense)

/-- The active support at line 12 of Algorithm 3, after discarding every
table that fails either of the conditions required for a later query update. -/
def removeDangerousTables (situation : Bool) (F : Finset (Fin N))
    (A R : Finset task.SideTable) (δ ε : ℝ) : Finset task.SideTable :=
  A.filter fun x => ¬ task.DangerousTable situation F x R δ ε

/-- The line-12 support is nonempty, loses only the E.22 fraction, and
every retained table has the answer and density bounds needed at line 33. -/
theorem removeDangerousTables_spec_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 < γ) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : κ + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F : Finset (Fin N)} {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    let kept := task.removeDangerousTables situation F A R δ₁ ε
    kept.Nonempty ∧ (1 - (2 : ℝ) ^ (-γ * b)) * A.card ≤ (kept.card : ℝ) ∧
      ∀ x ∈ kept, ∀ I ⊆ F, ∀ answers : Fin N → Bool,
        let out := task.restrictQueriedValues situation I x answers R
        (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ≤ out.card ∧
          out.Nonempty ∧ denseOnTables (δ₁ - ε) (F \ I) out := by
  let E (x : task.SideTable) := task.DangerousTable situation F x R δ₁ ε
  let kept := task.removeDangerousTables situation F A R δ₁ ε
  let loss := (2 : ℝ) ^ (-γ * b)
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hRpos : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have hsum : ((A.filter E).card : ℝ) + kept.card = A.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) E
  have hloss : ((A.filter E).card : ℝ) ≤ loss * A.card := by
    have h := task.dangerousTable_mass_le_of_parityBound henc hN situation hc hε hε₁ hγ.le hεb hb hδ₁ hτ hA hR hdA hdR
    change eventMass (uniformOnSupport A hA) E ≤ loss at h
    rw [uniformOnSupport_event, div_le_iff₀ hApos] at h
    exact h
  have hkept : (1 - loss) * A.card ≤ (kept.card : ℝ) := by linarith [hsum, hloss]
  have hloss₁ : loss < 1 := by
    have hbpos : (0 : ℝ) < b := by exact_mod_cast task.bpos
    have hneg : -γ * (b : ℝ) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) hbpos
    simpa only [loss, Real.rpow_zero] using
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hneg)
  have hkeptpos : (0 : ℝ) < kept.card := (mul_pos (sub_pos.mpr hloss₁) hApos).trans_le hkept
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hkeptpos), hkept, ?_⟩
  intro x hx I hIF answers
  have hs : ¬ task.DangerousTable situation F x R δ₁ ε := (Finset.mem_filter.mp hx).2
  let out := task.restrictQueriedValues situation I x answers R
  have hm : (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ≤ out.card :=
    le_of_not_gt (fun h => hs ⟨I, hIF, answers, Or.inl h⟩)
  have hout : (0 : ℝ) < out.card := (mul_pos (by positivity) hRpos).trans_le hm
  exact ⟨hm, Finset.card_pos.mp (by exact_mod_cast hout),
    not_not.mp (fun h => hs ⟨I, hIF, answers, Or.inr h⟩)⟩

/-- The union bound for a fixed parity support in the inner-product case. -/
theorem biasOnSet_mass_le (henc : task.encoding = innerProductNoise) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : 3 / 2 + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F S : Finset (Fin N)} (hSF : S ⊆ F) (hS : S.Nonempty)
    {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    eventMass (uniformOnSupport A hA) (task.BiasOnSet situation F S R δ₁ ε) ≤
      (2 : ℝ) ^ (-(γ + 2 / (c * ε)) * b * S.card) :=
  task.biasOnSet_mass_le_of_parityBound (henc.symm ▸ innerProduct_encodingParityBound b)
    hN situation hc hε hε₁ hεb hb hδ₁ hτ hSF hS hA hR hdA hdR

/-- The E.22 bound on failures of (437) for the inner-product gadget. -/
theorem biasingTable_mass_le (henc : task.encoding = innerProductNoise) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 ≤ γ) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : 3 / 2 + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F : Finset (Fin N)} {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    eventMass (uniformOnSupport A hA) (fun x => ¬ task.NonbiasingTable situation F x R δ₁ ε) ≤
      (2 : ℝ) ^ (-γ * b) :=
  task.biasingTable_mass_le_of_parityBound (henc.symm ▸ innerProduct_encodingParityBound b)
    hN situation hc hε hε₁ hγ hεb hb hδ₁ hτ hA hR hdA hdR

/-- Lemma E.22 specialized to the inner-product gadget. -/
theorem dangerousTable_mass_le (henc : task.encoding = innerProductNoise) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 ≤ γ) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : 3 / 2 + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F : Finset (Fin N)} {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    eventMass (uniformOnSupport A hA) (fun x => task.DangerousTable situation F x R δ₁ ε) ≤
      (2 : ℝ) ^ (-γ * b) :=
  task.dangerousTable_mass_le_of_parityBound (henc.symm ▸ innerProduct_encodingParityBound b)
    hN situation hc hε hε₁ hγ hεb hb hδ₁ hτ hA hR hdA hdR

/-- The inner-product case of the retained-support and answer bounds. -/
theorem removeDangerousTables_spec (henc : task.encoding = innerProductNoise) (hN : 2 ≤ N)
    (situation : Bool) {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 < γ) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b) (hδ₁ : δ₁ ≤ 1)
    (hτ : 3 / 2 + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    {F : Finset (Fin N)} {A R : Finset task.SideTable} (hA : A.Nonempty) (hR : R.Nonempty)
    (hdA : denseOnTables δ₀ F A) (hdR : denseOnTables δ₁ F R) :
    let kept := task.removeDangerousTables situation F A R δ₁ ε
    kept.Nonempty ∧ (1 - (2 : ℝ) ^ (-γ * b)) * A.card ≤ (kept.card : ℝ) ∧
      ∀ x ∈ kept, ∀ I ⊆ F, ∀ answers : Fin N → Bool,
        let out := task.restrictQueriedValues situation I x answers R
        (2 : ℝ) ^ (-(I.card : ℝ) - 1) * R.card ≤ out.card ∧
          out.Nonempty ∧ denseOnTables (δ₁ - ε) (F \ I) out :=
  task.removeDangerousTables_spec_of_parityBound (henc.symm ▸ innerProduct_encodingParityBound b)
    hN situation hc hε hε₁ hγ hεb hb hδ₁ hτ hA hR hdA hdR

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
