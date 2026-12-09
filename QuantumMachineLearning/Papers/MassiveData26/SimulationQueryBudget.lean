module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationDeficiency
public import QuantumMachineLearning.Papers.MassiveData26.SimulationPosterior
public import QuantumMachineLearning.Papers.MassiveData26.SimulationAccounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Charging queries to the encoding deficiency

The active side supplies the cell's fixed values. The inactive side is
filtered by the actual answers. Equation (479) charges both operations
to the same rectangle deficiency. The prefix and probability bounds
implement (485)–(489) once the per-query coefficient is available.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono eventMass_or_le)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {I : Type*} {b : ℕ}

/-- The surprisal of two successive support refinements is additive. -/
theorem supportSurprisal_add (A B C : Finset (I → BitString b))
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    supportSurprisal A B + supportSurprisal B C = supportSurprisal A C := by
  unfold supportSurprisal
  have ap : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have bp : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have cp : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  rw [Real.logb_div ap.ne' bp.ne', Real.logb_div bp.ne' cp.ne', Real.logb_div ap.ne' cp.ne']
  ring

/-- A lower bound on the retained fraction gives an upper bound on
the conditioning charge in bits. -/
theorem supportSurprisal_le_of_retained (A B : Finset (I → BitString b))
    (hA : A.Nonempty) (hB : B.Nonempty) (p : ℝ) (hp : 0 < p)
    (hm : p * A.card ≤ B.card) :
    supportSurprisal A B ≤ Real.logb 2 p⁻¹ := by
  have ap : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have bp : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hfrac : p ≤ (B.card : ℝ) / A.card := (le_div_iff₀ ap).2 hm
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hfrac
  rw [Real.logb_div bp.ne' ap.ne'] at hlog
  unfold supportSurprisal
  rw [Real.logb_div ap.ne' bp.ne', Real.logb_inv]
  linarith

/-- Equation (434) in full-table support counts. The cell and its
suffix are lifts of the corresponding free-coordinate supports. -/
theorem density_cell_surprisal_le {U : Finset (I → BitString b)} (hU : U.Nonempty)
    (J : Finset I) (values : I → BitString b) (δ : ℝ)
    (hm : ((2 : ℝ) ^ (-δ * (b : ℝ))) ^ J.card * U.card ≤
      (densityFiber U J values).card) :
    (densityFiber U J values).Nonempty ∧
      supportSurprisal U (densityFiber U J values) ≤ δ * (b : ℝ) * J.card := by
  let p := (2 : ℝ) ^ (-δ * (b : ℝ) * (J.card : ℝ))
  have hp : 0 < p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hpow : p = ((2 : ℝ) ^ (-δ * (b : ℝ))) ^ J.card :=
    Real.rpow_mul_natCast (by norm_num) _ _
  have hc : p * (U.card : ℝ) ≤ (densityFiber U J values).card := by
    rwa [hpow]
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hCpos := (mul_pos hp hUpos).trans_le hc
  have hCne : (densityFiber U J values).Nonempty := Finset.card_pos.mp (by exact_mod_cast hCpos)
  refine ⟨hCne, (supportSurprisal_le_of_retained U _ hU hCne p hp hc).trans_eq ?_⟩
  rw [Real.logb_inv, show Real.logb 2 p = -δ * (b : ℝ) * (J.card : ℝ) from
    Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- One complete iteration of Algorithm 3. `G` removes the dangerous
tables, `M` records the memory state, and `U` is the lift of the suffix
support before removing the selected cell. The inactive side is
filtered using the actual answers on the cell's coordinates. -/
theorem simulation_round_deficiency_le {N T : ℕ} (task : NOPE N T b)
    (situation : Bool) (oracle : Fin N → Bool)
    (F : Finset (Fin N)) (A B G M U : Finset task.SideTable)
    (hG : G ⊆ A) (hM : M ⊆ G) (hU : U ⊆ M) (hUne : U.Nonempty) (hB : B.Nonempty)
    (δ : ℝ) (J : Finset (Fin N)) (values : task.SideTable) (hF : J ⊆ F)
    (hcellMass : ((2 : ℝ) ^ (-δ * (b : ℝ))) ^ J.card * U.card ≤
      (densityFiber U J values).card)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hgood : (1 / 2 : ℝ) * A.card ≤ G.card) (hmessage : p * G.card ≤ M.card)
    (hsuffix : q * M.card ≤ U.card)
    (hanswer : ((2 : ℝ) ^ (-(J.card : ℝ) - 1)) * B.card ≤
      (task.restrictQueriedValues situation J values oracle B).card) :
    rectangleDeficiency (densityFiber U J values)
      (task.restrictQueriedValues situation J values oracle B) (F \ J) ≤
    rectangleDeficiency A B F + Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 2 -
      ((1 - δ) * b - 1) * J.card := by
  let C := densityFiber U J values
  let R := task.restrictQueriedValues situation J values oracle B
  have hMne := hUne.mono hU
  have hGne := hMne.mono hM
  have hAne := hGne.mono hG
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hRp : (0 : ℝ) < R.card := (mul_pos (by positivity) hBpos).trans_le hanswer
  have hRne : R.Nonempty := Finset.card_pos.mp (by exact_mod_cast hRp)
  have hRsub : R ⊆ B := fun _ hx => (Finset.mem_filter.mp hx).1
  have hCsub : C ⊆ A := fun _ hx => hG (hM (hU (mem_densityFiber.mp hx).1))
  obtain ⟨hCne, hcell⟩ := density_cell_surprisal_le hUne J values δ hcellMass
  have hC := tableDeficiency_select_fixed_le hCsub hCne hF values (fun _ hx => (mem_densityFiber.mp hx).2)
  have hproj := tableDeficiency_remove_le B hB hF
  have hcond := tableDeficiency_condition_le hRsub hRne (F \ J)
  have hgood' := supportSurprisal_le_of_retained A G hAne hGne (1 / 2 : ℝ) (by norm_num) hgood
  have hgoodBound : supportSurprisal A G ≤ 1 := by
    rw [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num,
      show Real.logb 2 2 = 1 by norm_num [Real.logb]] at hgood'
    exact hgood'
  have hp' := supportSurprisal_le_of_retained G M hGne hMne p hp hmessage
  have hq' := supportSurprisal_le_of_retained M U hMne hUne q hq hsuffix
  have hanswer' := supportSurprisal_le_of_retained B R hB hRne ((2 : ℝ) ^ (-(J.card : ℝ) - 1))
    (Real.rpow_pos_of_pos (by norm_num) _) hanswer
  rw [Real.logb_inv, Real.logb_rpow (by norm_num) (by norm_num)] at hanswer'
  have hactive : supportSurprisal A C =
      supportSurprisal A G + supportSurprisal G M + supportSurprisal M U + supportSurprisal U C := by
    rw [supportSurprisal_add A G M hAne hGne hMne, supportSurprisal_add A M U hAne hMne hUne,
      supportSurprisal_add A U C hAne hUne hCne]
  have hsur : supportSurprisal A C ≤ Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 1 +
      δ * (b : ℝ) * J.card := by
    rw [hactive]
    change supportSurprisal U C ≤ _ at hcell
    linarith only [hgoodBound, hp', hq', hcell]
  have hright : tableDeficiency R (F \ J) ≤ tableDeficiency B F + ((J.card : ℝ) + 1) := by
    exact hcond.trans (add_le_add hproj (by linarith only [hanswer']))
  change rectangleDeficiency C R (F \ J) ≤ _
  unfold rectangleDeficiency
  calc
    _ ≤ (tableDeficiency A F + (Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 1 +
        δ * (b : ℝ) * J.card) - (b : ℝ) * J.card) +
        (tableDeficiency B F + ((J.card : ℝ) + 1)) :=
      add_le_add (hC.trans (sub_le_sub_right (add_le_add (le_refl _) hsur) _)) hright
    _ = _ := by ring

/-- The elementary logarithm bound used in the parameter selection. -/
private theorem logTwo_le_self {x : ℝ} (hx : 2 ≤ x) : Real.logb 2 x ≤ x := by
  have hx0 : 0 < x := by linarith
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx0.ne' (by norm_num)] at ht
  unfold Real.logb
  apply (div_le_iff₀ (show 0 < Real.log 2 by linarith)).2
  nlinarith only [ht, mul_nonneg (show 0 ≤ x - 1 by linarith) (sub_nonneg.mpr hhalf)]

/-- The paper's scale choice in (481) supplies the coefficient needed
by the query cap. The proof uses the bound log₂(a log₂ a) ≤ 2 log₂ a
for a = 865/η². -/
theorem source_deficiency_query_coefficient (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (b : ℕ) (hb : (865 / η ^ 2) * Real.logb 2 (865 / η ^ 2) ≤ b) :
    let c := (865 / η ^ 2) * Real.logb 2 (865 / η ^ 2)
    let ε := (96 * Real.logb 2 c) / (c * η)
    let δ := 1 - η / 4 + ε / 2
    η / 6920 ≤ 1 - δ - 1 / (b : ℝ) := by
  let a := 865 / η ^ 2
  let c := a * Real.logb 2 a
  have htwo : (1 : ℝ) < 2 := by norm_num
  have ha : 2 ≤ a := by
    apply (le_div_iff₀ (sq_pos_of_pos hη)).2
    have hp := mul_nonneg (sub_nonneg.mpr hη₂) (show 0 ≤ 2 + η by positivity)
    nlinarith only [hp]
  have logtwo : Real.logb 2 2 = 1 := by norm_num [Real.logb]
  have hlog₁ : 1 ≤ Real.logb 2 a := by
    rw [← logtwo]
    exact Real.logb_le_logb_of_le htwo (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have hlog0 : 0 < Real.logb 2 a := by linarith
  have hac : a ≤ c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog₁ ha0.le
  have hc0 : 0 < c := ha0.trans_le hac
  have hlogc₁ : 1 ≤ Real.logb 2 c := hlog₁.trans
    (Real.logb_le_logb_of_le htwo ha0 hac)
  have hlogc₂ : Real.logb 2 c ≤ 2 * Real.logb 2 a := by
    change Real.logb 2 (a * Real.logb 2 a) ≤ _
    rw [Real.logb_mul ha0.ne' hlog0.ne']
    linarith [Real.logb_le_logb_of_le htwo hlog0 (logTwo_le_self ha)]
  have hcap_ratio : Real.logb 2 c / (c * η) ≤ 2 * η / 865 := by
    calc
      _ ≤ (2 * Real.logb 2 a) / (c * η) :=
        div_le_div_of_nonneg_right hlogc₂ (mul_pos hc0 hη).le
      _ = _ := by
        dsimp only [c, a]
        field_simp [hη.ne', show Real.logb 2 (865 / η ^ 2) ≠ 0 from hlog0.ne']
  have hinv : (1 : ℝ) / b ≤ 2 * (Real.logb 2 c / (c * η)) := by
    calc
      _ ≤ 1 / c := div_le_div_of_nonneg_left (by norm_num) hc0 hb
      _ = η / (c * η) := by field_simp [hη.ne', hc0.ne']
      _ ≤ (2 * Real.logb 2 c) / (c * η) :=
        div_le_div_of_nonneg_right (by linarith [hη₂, hlogc₁]) (mul_pos hc0 hη).le
      _ = _ := by ring
  change η / 6920 ≤ 1 - (1 - η / 4 + (96 * Real.logb 2 c / (c * η)) / 2) - 1 / (b : ℝ)
  rw [show 96 * Real.logb 2 c / (c * η) = 96 * (Real.logb 2 c / (c * η)) by ring]
  linarith only [hη, hcap_ratio, hinv]

/-- Query cap of Algorithm 3 for a fixed number of situation changes. -/
def simulationQueryCap (η : ℝ) (b r S : ℕ) : ℕ :=
  ⌈(6920 / η) * (((r : ℝ) * S + 4 * r + 3 * b) / b)⌉₊

/-- Telescoping the signed charge of every completed round preserves the
initial deficiency plus the accumulated charges. -/
private theorem deficiency_prefix {r : ℕ} (D K L : ℕ → ℝ) (queries : ℕ → ℕ) (κ : ℝ)
    (hD0 : D 0 ≤ 0)
    (hstep : ∀ i < r, D (i + 1) ≤ D i + K i + L i + 2 - κ * queries i)
    (s : ℕ) (hs : s ≤ r) :
    D s ≤ (∑ i ∈ Finset.range s, K i) + (∑ i ∈ Finset.range s, L i) + 2 * s -
      κ * (∑ i ∈ Finset.range s, (queries i : ℝ)) := by
  induction s with
  | zero => simpa using hD0
  | succ s ih =>
    have hlt : s < r := lt_of_lt_of_le (Nat.lt_succ_self s) hs
    have hi := ih hlt.le
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [hstep s hlt, hi]

/-- Equations (485)–(488) for every prefix on a record whose accumulated
state and suffix surprisals meet their two budget limits. -/
theorem query_prefix_le {b r S : ℕ} (η : ℝ) (hη : 0 < η) (hb : 0 < b)
    (D K L : ℕ → ℝ) (queries : ℕ → ℕ) (hD0 : D 0 ≤ 0)
    (hD : ∀ i ≤ r, 0 ≤ D i) (hK : ∀ i < r, 0 ≤ K i) (hL : ∀ i < r, 0 ≤ L i)
    (hstep : ∀ i < r, D (i + 1) ≤ D i + K i + L i + 2 - (η * b / 6920) * queries i)
    (hKcap : (∑ i ∈ Finset.range r, K i) ≤ (r : ℝ) * S + b)
    (hLcap : (∑ i ∈ Finset.range r, L i) ≤ 2 * (r : ℝ) + 2 * b)
    (s : ℕ) (hs : s ≤ r) :
    (∑ i ∈ Finset.range s, queries i) ≤ simulationQueryCap η b r S := by
  have hκ : 0 < η * (b : ℝ) / 6920 := by positivity
  have hprefix := deficiency_prefix D K L queries (η * (b : ℝ) / 6920) hD0 hstep s hs
  have hK' : (∑ i ∈ Finset.range s, K i) ≤ (r : ℝ) * S + b :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
      (fun i hi _ => hK i (Finset.mem_range.mp hi))).trans hKcap
  have hL' : (∑ i ∈ Finset.range s, L i) ≤ 2 * (r : ℝ) + 2 * b :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
      (fun i hi _ => hL i (Finset.mem_range.mp hi))).trans hLcap
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hsum : (∑ i ∈ Finset.range s, (queries i : ℝ)) ≤
      ((r : ℝ) * S + 4 * r + 3 * b) / (η * b / 6920) := by
    apply (le_div_iff₀ hκ).2
    linarith only [hprefix, hK', hL', hsr, hD s hs]
  have he : ((r : ℝ) * S + 4 * r + 3 * b) / (η * b / 6920) =
      (6920 / η) * (((r : ℝ) * S + 4 * r + 3 * b) / b) := by
    field_simp [hη.ne', show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne']
  rw [he] at hsum
  have hceil := hsum.trans (Nat.le_ceil ((6920 / η) * (((r : ℝ) * S + 4 * r + 3 * b) / b)))
  unfold simulationQueryCap
  exact_mod_cast hceil


/-- The deficiency, conditional state probability, and suffix
probability recorded along a positive-probability run. The two products
link these charges to the adaptive transcript law and its cell factors. -/
structure QueryChargeRecord (r : ℕ) (κ messageProduct partitionProduct : ℝ)
    (queries : ℕ → ℕ) (initialCap : ℝ := 0) where
  deficiency : ℕ → ℝ
  message : ℕ → ℝ
  suffix : ℕ → ℝ
  initial : deficiency 0 ≤ initialCap
  deficiency_nonneg : ∀ i ≤ r, 0 ≤ deficiency i
  message_pos : ∀ i < r, 0 < message i
  message_le_one : ∀ i < r, message i ≤ 1
  suffix_pos : ∀ i < r, 0 < suffix i
  suffix_le_one : ∀ i < r, suffix i ≤ 1
  message_prod : (∏ i ∈ Finset.range r, message i) = messageProduct
  suffix_prod : (∏ i ∈ Finset.range r, suffix i ^ (-(1 : ℝ) / 2)) = partitionProduct
  step : ∀ i < r, deficiency (i + 1) ≤ deficiency i +
    Real.logb 2 (message i)⁻¹ + Real.logb 2 (suffix i)⁻¹ + 2 - κ * queries i

/-- A path with no remaining rounds retains the current deficiency. -/
def QueryChargeRecord.empty (κ d : ℝ) (hd : 0 ≤ d) (Q : ℕ → ℕ) :
    QueryChargeRecord 0 κ 1 1 Q d where
  deficiency _ := d
  message _ := 1
  suffix _ := 1
  initial := le_rfl
  deficiency_nonneg _ _ := hd
  message_pos _ hi := (Nat.not_lt_zero _ hi).elim
  message_le_one _ _ := le_rfl
  suffix_pos _ hi := (Nat.not_lt_zero _ hi).elim
  suffix_le_one _ _ := le_rfl
  message_prod := by simp
  suffix_prod := by simp
  step _ hi := (Nat.not_lt_zero _ hi).elim

/-- Add the actual charge of a round in front of the certificate for
the remaining rounds. The intermediate deficiency need not be zero. -/
def QueryChargeRecord.prepend {r : ℕ} {κ m z d : ℝ} {Q : ℕ → ℕ}
    (tail : QueryChargeRecord r κ m z Q d) (d₀ p q : ℝ) (n : ℕ)
    (hd₀ : 0 ≤ d₀) (hp : 0 < p) (hp₁ : p ≤ 1) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hstep : d ≤ d₀ + Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 2 - κ * n) :
    QueryChargeRecord (r + 1) κ (p * m) (q ^ (-(1 : ℝ) / 2) * z)
      (fun i => Nat.casesOn i n Q) d₀ where
  deficiency i := Nat.casesOn i d₀ tail.deficiency
  message i := Nat.casesOn i p tail.message
  suffix i := Nat.casesOn i q tail.suffix
  initial := le_rfl
  deficiency_nonneg i hi := by
    cases i with
    | zero => exact hd₀
    | succ i => exact tail.deficiency_nonneg i (by omega)
  message_pos i hi := by
    cases i with
    | zero => exact hp
    | succ i => exact tail.message_pos i (by omega)
  message_le_one i hi := by
    cases i with
    | zero => exact hp₁
    | succ i => exact tail.message_le_one i (by omega)
  suffix_pos i hi := by
    cases i with
    | zero => exact hq
    | succ i => exact tail.suffix_pos i (by omega)
  suffix_le_one i hi := by
    cases i with
    | zero => exact hq₁
    | succ i => exact tail.suffix_le_one i (by omega)
  message_prod := by
    rw [Finset.prod_range_succ']
    change (∏ i ∈ Finset.range r, tail.message i) * p = p * m
    rw [tail.message_prod, mul_comm]
  suffix_prod := by
    rw [Finset.prod_range_succ']
    change (∏ i ∈ Finset.range r, tail.suffix i ^ (-(1 : ℝ) / 2)) * q ^ (-(1 : ℝ) / 2) =
      q ^ (-(1 : ℝ) / 2) * z
    rw [tail.suffix_prod, mul_comm]
  step i hi := by
    cases i with
    | zero => exact tail.initial.trans hstep
    | succ i => exact tail.step i (by omega)

/-- The log of the product of state probabilities is the negative
of the accumulated state surprisal. -/
theorem QueryChargeRecord.message_charge_eq {r : ℕ} {κ m z : ℝ} {Q : ℕ → ℕ}
    (T : QueryChargeRecord r κ m z Q) :
    ∑ i ∈ Finset.range r, Real.logb 2 (T.message i)⁻¹ = -Real.logb 2 m := by
  calc
    _ = -Real.logb 2 (∏ i ∈ Finset.range r, T.message i) := by
      rw [Real.logb_prod _ _ (fun i hi => (T.message_pos i (Finset.mem_range.mp hi)).ne')]
      simp only [Real.logb_inv, Finset.sum_neg_distrib]
    _ = _ := congrArg (fun x => -Real.logb 2 x) T.message_prod

/-- The log of the inverse-square-root product is half the accumulated
suffix surprisal. -/
theorem QueryChargeRecord.suffix_charge_eq {r : ℕ} {κ m z : ℝ} {Q : ℕ → ℕ}
    (T : QueryChargeRecord r κ m z Q) :
    ∑ i ∈ Finset.range r, Real.logb 2 (T.suffix i)⁻¹ = 2 * Real.logb 2 z := by
  calc
    _ = 2 * Real.logb 2 (∏ i ∈ Finset.range r, T.suffix i ^ (-(1 : ℝ) / 2)) := by
      rw [Real.logb_prod _ _ (fun i hi =>
        (Real.rpow_pos_of_pos (T.suffix_pos i (Finset.mem_range.mp hi)) _).ne'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Real.logb_inv, Real.logb_rpow_eq_mul_logb_of_pos (T.suffix_pos i (Finset.mem_range.mp hi))]
      ring
    _ = _ := congrArg (fun x => 2 * Real.logb 2 x) T.suffix_prod

/-- A run with both products in their good ranges stays below the
source query cap at every prefix. -/
theorem QueryChargeRecord.prefix_le_of_products {b r S : ℕ} {m z : ℝ} {Q : ℕ → ℕ}
    (η : ℝ) (hη : 0 < η) (hb : 0 < b)
    (T : QueryChargeRecord r (η * b / 6920) m z Q)
    (hm : ((2 : ℝ) ^ (r * S + b))⁻¹ ≤ m) (hz : z ≤ (2 : ℝ) ^ (r + b))
    (s : ℕ) (hs : s ≤ r) :
    (∑ i ∈ Finset.range s, Q i) ≤ simulationQueryCap η b r S := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have logtwo : Real.logb 2 2 = 1 := by norm_num [Real.logb]
  have hp := Real.logb_le_logb_of_le htwo (by positivity) hm
  rw [Real.logb_inv, Real.logb_pow, logtwo, mul_one, Nat.cast_add, Nat.cast_mul] at hp
  have hz0 : 0 < z := by
    rw [← T.suffix_prod]
    exact Finset.prod_pos (fun i hi => Real.rpow_pos_of_pos (T.suffix_pos i (Finset.mem_range.mp hi)) _)
  have hq := Real.logb_le_logb_of_le htwo hz0 hz
  rw [Real.logb_pow, logtwo, mul_one, Nat.cast_add] at hq
  have hn (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : 0 ≤ Real.logb 2 a⁻¹ := by
    apply Real.logb_nonneg htwo
    exact (one_le_inv₀ ha).2 ha1
  apply query_prefix_le η hη hb T.deficiency
    (fun i => Real.logb 2 (T.message i)⁻¹) (fun i => Real.logb 2 (T.suffix i)⁻¹)
    Q T.initial T.deficiency_nonneg
    (fun i hi => hn _ (T.message_pos i hi) (T.message_le_one i hi))
    (fun i hi => hn _ (T.suffix_pos i hi) (T.suffix_le_one i hi)) T.step
  · rw [T.message_charge_eq]
    linarith only [hp]
  · rw [T.suffix_charge_eq]
    linarith only [hq]
  · exact hs

/-- Equation (489) on the same adaptive record as the two probability
bounds. If every positive-probability path admits the query charges,
the chance of exceeding the cap at any prefix is at most twice
`2^(-b)`. -/
theorem query_cap_failure_le {b r S : ℕ} {J : Type} [Fintype J]
    (η : ℝ) (hη : 0 < η) (hb : 0 < b)
    (P : SimulationRounds (Fin (2 ^ S)) J r) (W : SimulationRounds.CellFactors 2 P)
    (queries : SimulationTrace (Fin (2 ^ S)) J r → ℕ → ℕ)
    (charges : ∀ w, 0 < P.law.prob w →
      QueryChargeRecord r (η * b / 6920) (P.messageMass w) (W.product w) (queries w)) :
    eventMass P.law (fun w => ∃ s ≤ r, simulationQueryCap η b r S <
      ∑ i ∈ Finset.range s, queries w i) ≤ 2 * ((2 : ℝ) ^ b)⁻¹ := by
  let E (w : SimulationTrace (Fin (2 ^ S)) J r) := ∃ s ≤ r,
    simulationQueryCap η b r S < ∑ i ∈ Finset.range s, queries w i
  let A (w : SimulationTrace (Fin (2 ^ S)) J r) := P.messageMass w < ((2 : ℝ) ^ (r * S + b))⁻¹
  let B (w : SimulationTrace (Fin (2 ^ S)) J r) := (2 : ℝ) ^ (r + b) < W.product w
  have hsub : eventMass P.law E ≤ eventMass P.law (fun w => A w ∨ B w) := by
    simp only [eventMass, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro w _
    by_cases hbad : A w ∨ B w
    · rw [ite_eq_left hbad]
      split
      · exact le_rfl
      · exact P.law.nonneg w
    · rw [ite_eq_right hbad]
      by_cases hpos : 0 < P.law.prob w
      · have hE : ¬ E w := by
          rintro ⟨s, hs, ho⟩
          obtain ⟨hA, hB⟩ := not_or.mp hbad
          have hq := (charges w hpos).prefix_le_of_products η hη hb
            (le_of_not_gt hA) (le_of_not_gt hB) s hs
          exact (not_lt_of_ge hq) ho
        rw [ite_eq_right hE]
      · have hm : P.law.prob w = 0 := le_antisymm (le_of_not_gt hpos) (P.law.nonneg w)
        rw [hm]
        split <;> exact le_rfl
  refine hsub.trans ((eventMass_or_le P.law A B).trans ?_)
  have hp := P.memory_surprisal_tail b
  have hq := W.partition_surprisal_tail b
  exact (add_le_add hp hq).trans_eq (by ring)

end
end
end QuantumMachineLearning.Papers.MassiveData26
