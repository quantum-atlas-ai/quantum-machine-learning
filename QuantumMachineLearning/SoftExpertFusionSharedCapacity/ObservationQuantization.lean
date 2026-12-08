module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite observable quantization with actual representatives

On an arbitrary measurable input space, one measurable bin simultaneously
approximates all entries of a finite vector of bounded observables. A
representative of every attained bin is an original observation, preserving
all relations between scores and losses at that observation.

-/

open scoped Classical
namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Uniform measurable binning of a finite observation vector. Within epsilon each input
is replaced by one actual original input. The code size is independent of the input law. -/
public theorem finite_observation_quantizer {X S : Type} [MeasurableSpace X]
    [Nonempty X] [Fintype S] (g : S → X → ℝ) (hg : ∀ s, Measurable (g s))
    (M : ℝ) (_hM : 0 ≤ M) (bound : ∀ s x, |g s x| ≤ M) (eps : ℝ) (he : 0 < eps) :
    ∃ (m : ℕ) (key : X → (S → Fin (m+1))) (repr : (S → Fin (m+1)) → X),
      Measurable key ∧ ∀ x s, |g s x - g s (repr (key x))| < eps := by
  classical
  let q (s : S) (x : X) := (g s x + M)/eps
  let m := ⌊(2*M)/eps⌋₊
  let cap (j : ℕ) : Fin (m+1) := ⟨min j m,Nat.lt_succ_of_le (min_le_right ..)⟩
  let key (x : X) (s : S) := cap ⌊q s x⌋₊
  have hm (s : S) (x : X) : ⌊q s x⌋₊ ≤ m :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (bound s x)).2]) he.le)
  have hval (s : S) (x : X) : (key x s).val = ⌊q s x⌋₊ := min_eq_left (hm s x)
  let repr (b : S → Fin (m+1)) : X := if h : ∃ x, key x = b then Classical.choose h else Classical.choice inferInstance
  have hr (x : X) : key (repr (key x)) = key x := by
    have h : ∃ y, key y = key x := ⟨x,rfl⟩
    simp only [repr,dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨m,key,repr,Measurable.of_eval (fun s => (measurable_of_countable cap).comp
    ((((hg s).add_const M).div_const eps).nat_floor)),?_⟩
  intro x s
  let z := repr (key x)
  have same : ⌊q s z⌋₊ = ⌊q s x⌋₊ := by
    rw [← hval, ← hval]
    exact congrArg (fun b : S → Fin (m+1) => (b s).val) (hr x)
  have nn (y : X) : 0 ≤ q s y := div_nonneg (by linarith [(abs_le.mp (bound s y)).1]) he.le
  have L := Nat.floor_le (nn x)
  have L' := Nat.floor_le (nn z)
  have U := Nat.lt_floor_add_one (q s x)
  have U' := Nat.lt_floor_add_one (q s z)
  rw [same] at L' U'
  have hb : |q s x - q s z| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hd : q s x - q s z = (g s x - g s z)/eps := by unfold q; ring
  rw [hd,abs_div,abs_of_pos he,div_lt_one he] at hb
  exact hb

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
