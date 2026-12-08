module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.GlobalWindowPrefix
import Mathlib.Algebra.BigOperators.Fin

/-!
# Turning a randomized global audit into one addressed testing tree

All finite private randomness and all other hidden means have a common law in the
forced worlds. A free choice tree samples this law first. Ordinary Bernoulli
nodes away from i become auxiliary coins. The resulting tree has only one
changing address and pays exactly for original visits to i. Its small-report
probability is the original mixture, without conditional power assumptions.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open BernoulliPolicy

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

/-- Finite tree payoff with a visit price and a terminal reward. -/
@[expose] public noncomputable def value {I : Type} (p c : I → ℝ) (reward : Bool → ℝ) : AuditTree I → ℝ
  | .report b => reward b
  | .query x l r => c x + (1-p x)*value p c reward l + p x*value p c reward r

public theorem value_cost {I : Type} (p c : I → ℝ) (t : AuditTree I) :
    value p c (fun _ => 0) t = charge p c t := by
  induction t with
  | report => rfl
  | query x l r hl hr => simp [value,charge,bitMass,hl,hr]

public theorem value_report {I : Type} (p : I → ℝ) (t : AuditTree I) :
    value p (fun _ => 0) (fun b => if b then 1 else 0) t =
      resultMean p (fun _ b => if b then 1 else 0) t := by
  induction t with
  | report b => simp [value,resultMean,records,mass]
  | query x l r hl hr =>
    simp only [value,zero_add,hl,hr,resultMean_query]
    simp [bitMass]

/-- An auxiliary address specifies its own strictly positive Bernoulli law; the unique
remaining address is the one whose bias changes across hypotheses. -/
public abbrev AuxAddress := Option {x : ℝ // 0 < x ∧ x < 1}

@[expose] public noncomputable def auxMean (b : ℝ) : AuxAddress → ℝ
  | none => b
  | some x => x.1

public theorem aux_valid (b : ℝ) (hb : 0 < b ∧ b < 1) (i : AuxAddress) :
    0 < auxMean b i ∧ auxMean b i < 1 := by cases i with
  | none => exact hb
  | some x => exact x.property

/-- Replay an interleaving on the forced coordinate and fixed-law auxiliary coins. -/
@[expose] public noncomputable def replay {I : Type} [DecidableEq I] (i : I) (p : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) : AuditTree I → AuditTree AuxAddress
  | .report b => .report b
  | .query x l r => .query (if x=i then none else some ⟨p x,hp x⟩) (replay i p hp l) (replay i p hp r)

/-- Replay reproduces both original coordinates, visit count and report, by choosing
the terminal reward and the price at the distinguished address. -/
public theorem replay_value {I : Type} [DecidableEq I] (t : AuditTree I) (i : I) (p : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (b k : ℝ) (reward : Bool → ℝ) :
    value (auxMean b) (fun z => if z=none then k else 0) reward (replay i p hp t) =
      value (Function.update p i b) (fun z => if z=i then k else 0) reward t := by
  induction t with
  | report => rfl
  | query x l r hl hr =>
    by_cases e : x=i
    · simp [replay,value,e,hl,hr,auxMean]
    · simp [replay,value,e,hl,hr,auxMean]

@[expose] public noncomputable def massOf (xs : List (ℝ × AuditTree AuxAddress)) : ℝ :=
  (xs.map Prod.fst).sum

/-- Sample a weighted finite menu by honest, common coins. Zero-weight entries are skipped. -/
@[expose] public noncomputable def choose : List (ℝ × AuditTree AuxAddress) → AuditTree AuxAddress
  | [] => .report false
  | (w,t)::xs => if hw : 0 < w then
      if ht : 0 < massOf xs then
        .query (some ⟨w/(w+massOf xs),div_pos hw (add_pos hw ht),
          (div_lt_one (add_pos hw ht)).mpr (by linarith)⟩) (choose xs) t
      else t
    else choose xs

private theorem choose_value (b k : ℝ) (reward : Bool → ℝ) (xs : List (ℝ × AuditTree AuxAddress))
    (hxs : ∀ z ∈ xs, 0 ≤ z.1) :
    massOf xs * value (auxMean b) (fun z => if z=none then k else 0) reward (choose xs) =
      (xs.map fun z => z.1*value (auxMean b) (fun u => if u=none then k else 0) reward z.2).sum := by
  induction xs with
  | nil => simp [massOf]
  | cons x xs ih =>
    obtain ⟨w,t⟩ := x
    have hnn : 0 ≤ w := hxs (w,t) (by simp)
    have hr : ∀ z ∈ xs, 0 ≤ z.1 := fun z hz => hxs _ (by simp [hz])
    have htail : 0 ≤ massOf xs := List.sum_nonneg (fun y hy => by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact hr z hz)
    have hi := ih hr
    have ht : massOf ((w,t)::xs) = w+massOf xs := rfl
    rw [ht,List.map_cons,List.sum_cons, ← hi]
    by_cases hw : 0 < w
    · by_cases hs : 0 < massOf xs
      · simp only [choose,hw,hs,dite_eq_left,value,auxMean,Option.some_ne_none,ite_false,zero_add]
        field_simp [(add_pos hw hs).ne']; ring
      · have hz : massOf xs=0 := le_antisymm (le_of_not_gt hs) htail
        simp [choose,hw,hz]
    · have hz : w=0 := le_antisymm (le_of_not_gt hw) hnn
      simp [choose,hz]

/-- Compile a single common seed, including hidden parameters, into the testing tree. -/
@[expose] public noncomputable def randomize {S : Type} [Fintype S] (ρ : FinDist S)
    (tree : S → AuditTree AuxAddress) : AuditTree AuxAddress :=
  choose ((Finset.univ.toList).map fun s => (ρ.prob s,tree s))

public theorem randomize_value {S : Type} [Fintype S] (ρ : FinDist S)
    (tree : S → AuditTree AuxAddress) (b k : ℝ) (reward : Bool → ℝ) :
    value (auxMean b) (fun z => if z=none then k else 0) reward (randomize ρ tree) =
      ρ.expect (fun s => value (auxMean b) (fun z => if z=none then k else 0) reward (tree s)) := by
  let xs := (Finset.univ.toList).map fun s => (ρ.prob s,tree s)
  have hw : massOf xs=1 := by simp [massOf,xs,List.map_map,Function.comp_def,Finset.sum_map_toList,ρ.sum_one]
  have h := choose_value b k reward xs (by
    intro z hz
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
    exact ρ.nonneg s)
  rw [hw,one_mul] at h
  simpa only [xs,randomize,List.map_map,Function.comp_def,Finset.sum_map_toList,FinDist.expect] using h

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree
