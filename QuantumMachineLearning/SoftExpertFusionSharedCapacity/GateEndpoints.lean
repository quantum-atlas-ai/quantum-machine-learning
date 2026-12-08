module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Hard gates, constant gates and released shared parameters

On a record, hard gates select one legal addressed sign, constant gates average
the two exchanged gains, and releasing the rare sign in the second expert
restores unit attainable amplitude. All three identities use the same data.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Every hard router of addressed sign experts reduces to the routed pooled-address predictor.
Shared and disjoint addresses are both allowed, and routing may depend on each input. -/
public theorem hard_gate_pooled {X A : Type} (route : X → Bool) (a b : X → A) (r₁ r₂ : X → Bool)
    (s : A → Bool) (x : X) :
    fused (fun y => if route y then 1 else 0) (fun t => predict a r₁ t) (fun t => predict b r₂ t) s x =
      predict (fun y => if route y then a y else b y) (fun y => if route y then r₁ y else r₂ y) s x := by
  cases h : route x <;> simp [fused,predict,h]

/-- The full marginal law is the equally weighted mixture at u,v. In particular the
constant gate at (u+v)/2 has exactly the same mean as either exchanged gate. -/
public theorem gate_marginal {d : ℕ} (hd : 0 < d) (u v : ℝ) (φ : ℝ → ℝ) :
    (swapLaw d hd).expect (fun x => φ (swappedGate u v x)) = (φ u+φ v)/2 := by
  unfold FinDist.expect
  rw [Fintype.sum_option]
  simp only [swapLaw,swappedGate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have dn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

/-- A constant gate at the same population mean produces the arithmetic mean of both
exchanged gaps on every labelled sample (hence also after taking expectations). -/
public theorem constant_gate_mean_gap {d n : ℕ} (hn : 0 < n) (u v : ℝ)
    (hu : 0 ≤ 2*u-1) (hv : 0 ≤ 2*v-1) (xs : Fin n → Option (Fin d) × Bool) :
    swapGap ((u+v)/2) ((u+v)/2) xs = (swapGap u v xs + swapGap v u xs)/2 := by
  rw [show swapGap ((u+v)/2) ((u+v)/2) xs = _ from swapped_empirical_gap hn _ _ (by linarith) xs,
    show swapGap u v xs = _ from swapped_empirical_gap hn _ _ hu xs,
    show swapGap v u xs = _ from swapped_empirical_gap hn _ _ hv xs]
  ring

/-- At the anchor the sign is still tied, but on disagreement addresses the second expert
has its own (oppositely oriented) independent bit. -/
@[expose] public def releasedSecond {d : ℕ} (t : (Option (Fin d) → Bool) × (Fin d → Bool)) :
    Option (Fin d) → ℝ
  | none => signValue (t.1 none)
  | some j => -signValue (t.2 j)

/-- Realized fixed-record population-minus-training risk for any supplied score. -/
@[expose] public noncomputable def signGain {X : Type} {n : ℕ} (xs : Fin n → X × Bool) (f : X → ℝ) : ℝ :=
  1/2-FinDist.avg (fun z => signLoss (f z.1) z.2) xs

/-- The untied family on every sample attains the full addressed sign gap for any pair
of interior weights. The same identity includes the two boundary weights. -/
public theorem untied_gap {d n : ℕ} (u v : ℝ) (hu : u ∈ Set.Icc 0 1)
    (xs : Fin n → Option (Fin d) × Bool) :
    sSup (Set.range fun t : (Option (Fin d) → Bool) × (Fin d → Bool) =>
      signGain xs (fused (swappedGate u v) (fun q => addressedFirst q.1) releasedSecond t)) =
      swapGap 1 v xs := by
  classical
  let model := fun t : (Option (Fin d) → Bool) × (Fin d → Bool) =>
    fused (swappedGate u v) (fun q => addressedFirst q.1) releasedSecond t
  let gain := fun t : Option (Fin d) → Bool => signGain xs (addressedFirst t)
  have sym (b : Bool) : signValue (!b) = -signValue b := by cases b <;> norm_num [signValue]
  have reduce : swapGap 1 v xs = sSup (Set.range gain) := by
    unfold swapGap
    congr 1
    apply congrArg Set.range
    funext t
    have eq (x) : fused (swappedGate 1 v) addressedFirst addressedSecond t x = addressedFirst t x := by
      rw [addressed_fusion]
      cases x <;> norm_num [addressedFirst]
    simp_rw [eq]
    rfl
  rw [reduce]
  change sSup (Set.range fun t => signGain xs (model t)) = sSup (Set.range gain)
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    let t' : Option (Fin d) → Bool := fun x => match x with | none => t.1 none | some j => !(t.2 j)
    have mix (x) : model t x = u*addressedFirst t.1 x + (1-u)*addressedFirst t' x := by
      cases x <;> simp [model,fused,swappedGate,addressedFirst,releasedSecond,t',sym]; ring
    have lin (i : Fin n) : signLoss (model t (xs i).1) (xs i).2 =
        u*signLoss (addressedFirst t.1 (xs i).1) (xs i).2 +
          (1-u)*signLoss (addressedFirst t' (xs i).1) (xs i).2 := by rw [mix]; unfold signLoss; ring
    have line : signGain xs (model t) = u*gain t.1+(1-u)*gain t' := by
      unfold gain signGain FinDist.avg
      simp_rw [lin]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      ring
    have h₁ := le_csSup (Set.finite_range gain).bddAbove (Set.mem_range_self t.1)
    have h₂ := le_csSup (Set.finite_range gain).bddAbove (Set.mem_range_self t')
    change signGain xs (model t) ≤ _
    rw [line]
    nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr h₁),
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr h₂)]
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    let pair := (t,fun j : Fin d => !(t (some j)))
    have eq : model pair = addressedFirst t := by
      funext x
      cases x <;> simp [pair,model,fused,swappedGate,addressedFirst,releasedSecond,sym] <;> ring
    have attain := le_csSup (Set.finite_range (fun p => signGain xs (model p))).bddAbove (Set.mem_range_self pair)
    simpa only [eq,gain] using attain

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
