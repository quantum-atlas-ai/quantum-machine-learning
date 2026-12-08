module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.LocalChannel
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CircuitMass

set_option autoImplicit false
set_option warningAsError true

/-!
# A topology and channel certificate for the actual register circuit

Each local gate comes with its actual Kraus form, a product reference, and a
diamond budget on the small gate system. A permutation of the basis groups
its wires and all spectators. Repeated coordinates are allowed in every
upload layer. The weighted certificate below is computed from these data.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open scoped Matrix.Norms.L2Operator Classical

variable {W : Type} [Fintype W] [DecidableEq W] {m k : ℕ}

/-- Backward application of a collection of single-wire reference channels.
Several factors may act on one wire. -/
@[expose] public noncomputable def productPull :
    List (Σ j : W, LocalKraus W {j}) → WireMatrix W → WireMatrix W
  | [], o => o
  | x::xs, o => productPull xs (x.2.pull o)

/-- Each reference factor preserves every current support. -/
public theorem productPull_mem (p : List (Σ j : W, LocalKraus W {j})) (S : Finset W)
    (o : WireMatrix W) (ho : o ∈ onSupport S) : productPull p o ∈ onSupport S := by
  induction p generalizing o with
  | nil => exact ho
  | cons x xs ih => exact ih _ (x.2.single_preserves x.1 ho)

/-- A physical local comparison. The basis equation identifies the declared
small-system difference on the actual register. No terminal-mass or
Heisenberg sensitivity assumption is included in the certificate. -/
public structure GateComparison (W : Type) [Fintype W] [DecidableEq W] (k : ℕ) where
  wires : Finset W
  arity : wires.card ≤ k
  actual : LocalKraus W wires
  ref : LocalKraus W wires
  factors : List (Σ j : W, LocalKraus W {j})
  product : ∀ o, ref.pull o = productPull factors o
  dim : ℕ
  spectator : ℕ
  basis : (W → Bool) ≃ (Fin dim × Fin spectator)
  localDiff : Operator dim →ₗ[ℂ] Operator dim
  grouping : ∀ x, Matrix.reindex basis basis ((actual.channel.map-ref.channel.map) x) =
    tensorLeft localDiff (Matrix.reindex basis basis x)
  delta : ℝ
  nonneg : 0≤delta
  diamond : finiteDiamondNorm localDiff ≤ ENNReal.ofReal delta

/-- An ordered physical layout in Heisenberg order. The uniqueness check
is per uploaded wire; shared encoder coordinates may repeat freely. -/
public inductive PhysicalStep (W : Type) [Fintype W] [DecidableEq W] (m k : ℕ) where
  | upload (bands : ∀ w : W, WireBands W w) (j : W → Fin m) (wires : List W) (unique : wires.Nodup)
  | gate (g : GateComparison W k)

/-- Underlying actual operations for a physical schedule. -/
@[expose] public noncomputable def physicalLayout :
    List (PhysicalStep W m k) → List (CircuitStep (WireMatrix W) m)
  | [] => []
  | .upload b j ws _ :: s => uploadLayout b j ws ++ physicalLayout s
  | .gate g :: s => .gate g.actual.channel.map.dual :: physicalLayout s

/-- Number of upload layers, independent of the number of wires per layer. -/
@[expose] public def layerCount : List (PhysicalStep W m k) → ℕ
  | [] => 0
  | .upload _ _ _ _ :: s => layerCount s + 1
  | .gate _ :: s => layerCount s

/-- Product of the local diamond surcharges paid in chronological order. -/
@[expose] public noncomputable def physicalSurcharge (C : ℝ) : List (PhysicalStep W m k) → ℝ
  | [] => 1
  | .upload _ _ _ _ :: s => physicalSurcharge C s
  | .gate g :: s => (1+g.delta*(C^layerCount s)^(k-1))*physicalSurcharge C s

/-- Surcharges are nonnegative for a nonnegative active-wire cost. -/
public theorem surcharge_nonneg {C : ℝ} (hC : 0≤C) (s : List (PhysicalStep W m k)) :
    0 ≤ physicalSurcharge C s := by
  induction s with
  | nil => exact zero_le_one
  | cons g s ih =>
    cases g with
    | upload => exact ih
    | gate g => exact mul_nonneg (add_nonneg zero_le_one
        (mul_nonneg g.nonneg (pow_nonneg (pow_nonneg hC _) _))) ih

/-- The terminal mass of the actual register-valued observable is bounded by
the initial support and the small-system channel distances. -/
public theorem physicalLayout_mass (s : List (PhysicalStep W m k)) (t : ℝ) (ht : 0≤t)
    (S : Finset W) (o : WireMatrix W) (ho : o ∈ onSupport S) (ν : Fin m → ℤ) :
    let C := 1+2*Real.exp t
    circuitCost t (physicalLayout s) (o,ν) ≤
      opWeight t (o,ν) * (C^layerCount s)^S.card * physicalSurcharge C s := by
  intro C
  have hC : 1≤C := by dsimp [C]; linarith [Real.exp_pos t]
  have h0C := zero_le_one.trans hC
  induction s generalizing S o ν with
  | nil => simp [physicalLayout,circuitCost,layerCount,physicalSurcharge]
  | cons g s ih =>
    let base := C^layerCount s
    let cost := physicalSurcharge C s
    have hb : 1 ≤ base := one_le_pow₀ hC
    have hc : 0 ≤ cost := surcharge_nonneg h0C s
    cases g with
    | upload b j ws unique =>
      let q := expandCircuit (uploadLayout b j ws) [(o,ν)]
      have input : termsOn S [(o,ν)] := by
        intro a ha; obtain rfl := List.mem_singleton.mp ha; exact ho
      have hq : termsOn S q := uploadLayout_support b j ws S _ input
      have bound (l : OpAtoms (WireMatrix W) m) (hl : termsOn S l) :
          (l.map (circuitCost t (physicalLayout s))).sum ≤ opMass t l * (base^S.card*cost) := by
        induction l with
        | nil => simp [opMass]
        | cons a l il =>
          have ha := ih S a.1 (hl a (by simp)) a.2
          have hh := il (fun y hy => hl y (List.mem_cons_of_mem a hy))
          simpa [opMass,add_mul,mul_assoc,base,cost] using add_le_add ha hh
      rw [physicalLayout,circuitCost_append]
      have mass := uploadLayout_mass b j ws unique S t ht _ input
      have hm : opMass t q ≤ C^S.card * opWeight t (o,ν) := by simpa [q,opMass,C] using mass
      refine (bound q hq).trans ((mul_le_mul_of_nonneg_right hm
        (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) hc)).trans_eq ?_)
      simp only [layerCount,physicalSurcharge,pow_succ,mul_pow,base,cost]
      ring
    | gate g =>
      let a := g.actual.pull o
      let p := g.ref.pull o
      have hp : p ∈ onSupport S := by rw [show p = productPull g.factors o from g.product o]; exact productPull_mem _ _ _ ho
      have hpert := g.actual.local_diamond_difference g.ref g.basis g.localDiff g.nonneg g.diamond g.grouping o
      have pertw : opWeight t (a-p,ν) ≤ g.delta * opWeight t (o,ν) := by
        simpa [opWeight,mul_assoc,a,p] using mul_le_mul_of_nonneg_right hpert (Real.exp_pos (t*occurrenceDegree ν)).le
      have refw : opWeight t (p,ν) ≤ opWeight t (o,ν) :=
        mul_le_mul_of_nonneg_right (g.ref.pull_norm o) (Real.exp_pos _).le
      have hRef : circuitCost t (physicalLayout s) (p,ν) ≤ opWeight t (o,ν)*base^S.card*cost :=
        (ih S p hp ν).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right refw (pow_nonneg (zero_le_one.trans hb) _)) hc)
      have hPert : circuitCost t (physicalLayout s) (a-p,ν) ≤
          (g.delta*opWeight t (o,ν))*base^(S.card+(k-1))*cost := by
        rcases kraus_difference_support g.actual g.ref g.arity ho with zero | ⟨mem,card⟩
        · change a-p=0 at zero
          rw [zero,circuitCost_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg g.nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
            (pow_nonneg (zero_le_one.trans hb) _)) hc
        · refine (ih _ _ mem ν).trans (mul_le_mul_of_nonneg_right ?_ hc)
          exact mul_le_mul pertw (pow_le_pow_right₀ hb card) (pow_nonneg (zero_le_one.trans hb) _)
            (mul_nonneg g.nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
      simp only [physicalLayout,circuitCost,expandAtom,List.map_cons,List.sum_cons,List.map_nil,
        List.sum_nil,add_zero,LocalKraus.dual_eq]
      have split := circuitCost_add t (physicalLayout s) p (a-p) ν
      rw [show p+(a-p)=a by abel] at split
      refine split.trans ((add_le_add hRef hPert).trans_eq ?_)
      simp only [layerCount,physicalSurcharge,pow_add,base,cost]
      ring

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
