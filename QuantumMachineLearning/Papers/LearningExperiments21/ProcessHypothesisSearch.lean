module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessHypothesisTest
public import QuantumMachineLearning.Papers.ImprovedQuantumData20.ThresholdSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Selection among fixed-record process candidates

Given a finite family of product-state predictions, the learner constructs
all of its measurements without access to the unknown outputs. The fresh
blocks at each search node are tensor powers of the compatibility register.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open QuantumMachineLearning.Papers.ImprovedQuantumData20

noncomputable section
@[expose] public section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

private theorem probeBudget {M u η : ℝ} (hM : 1 ≤ M) (hu : 0 < u) (hη : 0 < η)
    (hη₁ : η ≤ 1) {q : ℕ} (hq : (2 / u ^ 2) * Real.log (8 * M / η ^ 2) ≤ (q : ℝ)) :
    let tail := 2 * Real.exp (-(q : ℝ) * u ^ 2 / 2)
    let c := 2 / η
    c * M * tail ≤ η ∧ 1 - η ≤ (c / (1 + c)) * (1 - tail) := by
  dsimp only
  let tail := 2 * Real.exp (-(q : ℝ) * u ^ 2 / 2)
  let c := 2 / η
  change c * M * tail ≤ η ∧ 1 - η ≤ (c / (1 + c)) * (1 - tail)
  have hMpos : 0 < M := by linarith
  have hlogPos : 0 < 8 * M / η ^ 2 := div_pos (by positivity) (by positivity)
  have hlog : -(q : ℝ) * u ^ 2 / 2 ≤ -Real.log (8 * M / η ^ 2) := by
    rw [div_mul_eq_mul_div] at hq
    have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hq
    linarith
  have hExp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log hlogPos] at hExp
  have htail : tail ≤ η ^ 2 / (4 * M) := by
    change 2 * Real.exp (-(q : ℝ) * u ^ 2 / 2) ≤ _
    calc
      _ ≤ 2 * (8 * M / η ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hExp (by norm_num)
      _ = _ := by field_simp; ring
  have htail' : tail ≤ η / 2 := by
    refine htail.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have h₁ : η * η ≤ 1 * η := mul_le_mul_of_nonneg_right hη₁ hη.le
    have h₂ : (η / 2) * 4 ≤ (η / 2) * (4 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : 0 < 1 + c := by linarith
  constructor
  · calc
      _ ≤ c * M * (η ^ 2 / (4 * M)) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = η / 2 := by dsimp [c]; field_simp; ring
      _ ≤ η := by linarith
  · have hscale : 1 - η / 2 ≤ c / (1 + c) := by
      apply (le_div_iff₀ hc₁).mpr
      dsimp [c]
      have he : η * (2 / η) = 2 := by field_simp
      nlinarith
    calc
      _ ≤ (1 - η / 2) * (1 - η / 2) := by nlinarith [sq_nonneg η]
      _ ≤ (c / (1 + c)) * (1 - tail) :=
        mul_le_mul hscale (by linarith) (by linarith) (div_nonneg hc hc₁.le)

/-- At fixed input records, balanced search returns a process candidate
with average output trace-distance error below ε. Every path uses exactly
d·q compatibility blocks, each containing n copies of the product record. -/
theorem process_product_hypothesis_search {m n q : ℕ} (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (σ : K → Fin m → MState I) (fallback : K)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hmε : 2 ≤ (m : ℝ) * ε ^ 2)
    (hnK : 128 * Real.log (20 * (Fintype.card K : ℝ)) ≤ (n : ℝ)) :
    let d := Nat.clog 2 (Fintype.card K)
    let η := δ / ((d : ℝ) + 1)
    let u := 1 / (10 * ((d : ℝ) + 1))
    (2 / u ^ 2) * Real.log (8 * (Fintype.card K : ℝ) / η ^ 2) ≤ (q : ℝ) →
    open scoped Classical in
    ∃ T : ThresholdSearchTree (Fin n → Fin m → I) K q d,
      (∀ path, T.copiesUsed path = d * q) ∧
      ∀ (ρ : Fin m → MState I) (good : K),
        (∑ i, TrDistance (ρ i) (σ good i)) ≤ 1 / 512 →
        T.eventWeight ((MState.piProd ρ).npow n)
          (fun k => ε ≤ (∑ i, TrDistance (ρ i) (σ k i)) / (m : ℝ)) ≤ δ := by
  classical
  dsimp only
  intro hqBudget
  let d := Nat.clog 2 (Fintype.card K)
  let η := δ / ((d : ℝ) + 1)
  let u := 1 / (10 * ((d : ℝ) + 1))
  let c := 2 / η
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := by
    exact (div_le_one (by positivity : 0 < (d : ℝ) + 1)).mpr (by linarith)
  have hu : 0 < u := by dsimp [u]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hM : (1 : ℝ) ≤ Fintype.card K := by
    have : Nonempty K := ⟨fallback⟩
    exact_mod_cast Fintype.card_pos
  have hbudget := probeBudget hM hu hη hη₁ hqBudget
  have huMul : u * ((d : ℝ) + 1) = 1 / 10 := by
    dsimp [u]
    field_simp
  have hηMul : η * ((d : ℝ) + 1) = δ := by
    dsimp [η]
    field_simp
  obtain ⟨labels, hlabels⟩ := thresholdSearch_labels fallback
  let candidates := fun k => MState.piProd (σ k)
  let E := fun k => hypothesisCompatibility candidates k n (1 / 4)
  have hE (k : K) : 0 ≤ E k := (hypothesisCompatibility_valid candidates k n _).1
  have hE₁ (k : K) : E k ≤ 1 := (hypothesisCompatibility_valid candidates k n _).2
  let T := buildThresholdSearch E hE hE₁ hq (7 / 10) u c hu hc d labels
  refine ⟨T, T.copiesUsed_eq, fun ρ good hgood => ?_⟩
  let actual := (MState.piProd ρ).npow n
  have hgap := process_product_hypothesis_gap hm hn ρ σ good hgood hε hmε hnK
  have hex : ∃ w, (7 / 10 : ℝ) + 2 * u * (d : ℝ) ≤ hypothesisBorn actual (E (labels w)) := by
    obtain ⟨w, hw⟩ := hlabels good
    refine ⟨w, ?_⟩
    rw [hw]
    exact (by nlinarith only [huMul, hu.le] : (7 / 10 : ℝ) + 2 * u * (d : ℝ) ≤ 9 / 10).trans hgap.1
  calc
    _ ≤ T.eventWeight actual (fun k => hypothesisBorn actual (E k) < 7 / 10) :=
      T.eventWeight_mono actual _ _ (fun k hk => (hgap.2 k hk).trans_lt (by norm_num))
    _ ≤ (d : ℝ) * η :=
      thresholdSearch_failure_le actual E hE hE₁ hq _ u c η hu hc hη.le hbudget.1 hbudget.2 d labels hex
    _ ≤ δ := by nlinarith only [hηMul, hη.le]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
