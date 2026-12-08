module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.JointReadoutApproximation
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ProductNetCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose

/-!
# Generalization with an actual hybrid product cover

A joint predictor supplies an encoder, a fixed number of CPTP slots and a
classical head. Each chosen comparator is the prediction of the circuit built
from the separately selected center components. Directional certificates are
checked on the original circuit before any slot is replaced.

-/

open scoped BigOperators Classical Matrix.Norms.L2Operator
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath Qatlib.Concepts.AdaptiveCP.BranchTrace

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- An actual hybrid predictor with a fixed number of slots. -/
public structure HybridPredictor (X I A : Type*) (D m : ℕ) where
  encode : X → I → A
  channel : Fin m → QuantumChannel D D
  head : ℝ → ℝ

/-- Evaluate the chosen loss on the output of the actual hybrid predictor. -/
@[expose] public noncomputable def hybridLoss {X I A : Type*} {D m : ℕ}
    (M : Operator D) (prepare : (I → A) → Operator D)
    (loss : X → ℝ → ℝ) (model : HybridPredictor X I A D m) (x : X) : ℝ :=
  loss x (model.head (circuitScore M (List.ofFn model.channel) (prepare (model.encode x))))

/-- Recombine one index from each of the actual encoder, slot and head cover families. -/
@[expose] public def recombinedPredictor {X I A : Type*} {D m enc head : ℕ}
    {slot : Fin m → ℕ} (E : Fin enc → X → I → A) (C : (j : Fin m) → Fin (slot j) → QuantumChannel D D)
    (G : Fin head → ℝ → ℝ) (k : ProductNetIndex enc slot head) : HybridPredictor X I A D m :=
  ⟨E k.1, fun j => C j (k.2.1 j), G k.2.2⟩

set_option maxHeartbeats 800000 in
/-- A concrete joint hybrid class has the uniform certificate bound under declared
directional radii, CPTP slot covers and sup-norm head covers. -/
public theorem uniform_hybrid_product_gap {X : Type} [Fintype X] [DecidableEq X]
    {I A ι : Type*} [Fintype I] {H : ι → Type*} {D m n : ℕ} (p : FinDist X)
    (M : Operator D) (hM : ‖M‖ ≤ 1) (prepare : (I → A) → Operator D)
    (hdensity : ∀ z, IsDensityOperator (prepare z))
    (loss : X → ℝ → ℝ) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hloss : ∀ x u v, |loss x u - loss x v| ≤ L * |u - v|)
    (hbounded : ∀ x v, loss x v ∈ Set.Icc 0 1)
    (model : (c : ι) → H c → HybridPredictor X I A D m)
    (price : (c : ι) → H c → I → A → A → ℝ)
    (hsecant : ∀ c h j z z', (∀ i, i ≠ j → z i = z' i) →
      |circuitScore M (List.ofFn (model c h).channel) (prepare z) -
        circuitScore M (List.ofFn (model c h).channel) (prepare z')| ≤ price c h j (z j) (z' j))
    (hhead : ∀ c h u v, |(model c h).head u - (model c h).head v| ≤ K * |u - v|)
    (ec gc : ι → ℕ) (sc : ι → Fin m → ℕ)
    (E : (c : ι) → Fin (ec c) → X → I → A)
    (C : (c : ι) → (j : Fin m) → Fin (sc c j) → QuantumChannel D D)
    (G : (c : ι) → Fin (gc c) → ℝ → ℝ)
    (εe εg : ι → ℝ) (εslot : ι → Fin m → ℝ)
    (heCover : ∀ c (h : H c), ∃ k, ∀ x,
      (∑ j, price c h j ((model c h).encode x j) (E c k x j)) ≤ εe c)
    (hsCover : ∀ c (h : H c) j, ∃ k, ∀ ρ : Operator D, IsDensityOperator ρ →
      (((model c h).channel j).map ρ - (C c j k).map ρ).traceNorm ≤ εslot c j)
    (hgCover : ∀ c (h : H c), ∃ k, ∀ v, |(model c h).head v - G c k v| ≤ εg c)
    (budget : ι → ℝ) (hn : 0 < n) (he : ∀ c, 0 < ec c) (hs : ∀ c j, 0 < sc c j)
    (hh : ∀ c, 0 < gc c) (hb : ∀ c, 0 < budget c ∧ budget c < 1) (hsum : Summable budget) :
    p.probEvent (fun s : Fin n → X => ∃ c h,
      2 * (L * (εg c + K * (εe c + ∑ j, εslot c j))) +
        Real.sqrt ((Real.log (ec c : ℝ) + (∑ j, Real.log (sc c j : ℝ)) +
          Real.log (gc c : ℝ) + Real.log (1 / budget c)) / (2 * (n : ℝ))) ≤
        riskGap p (hybridLoss M prepare loss (model c h)) s) ≤ ∑' c, budget c := by
  classical
  refine uniform_productNet_gap p ec sc gc
    (fun c h => hybridLoss M prepare loss (model c h))
    (fun c j => hybridLoss M prepare loss (recombinedPredictor (E c) (C c) (G c) j))
    (fun c => L * (εg c + K * (εe c + ∑ j, εslot c j))) budget hn
    he hs hh hb hsum (fun c j x => hbounded x _) ?_
  intro c h
  obtain ⟨e, hec⟩ := heCover c h
  obtain ⟨g, hgc⟩ := hgCover c h
  choose k hk using hsCover c h
  let paired (j : Fin m) : PairedSlot D :=
    ⟨(model c h).channel j, C c j (k j), εslot c j, hk j⟩
  have horig : (List.ofFn paired).map PairedSlot.original = List.ofFn (model c h).channel := by
    rw [List.map_ofFn]
    rfl
  have hrep : (List.ofFn paired).map PairedSlot.replacement = List.ofFn (fun j => C c j (k j)) := by
    rw [List.map_ofFn]
    rfl
  have herror : ((List.ofFn paired).map PairedSlot.error).sum = ∑ j, εslot c j := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  refine ⟨(e, k, g), fun x => ?_⟩
  have happrox := joint_loss_approximation M hM (List.ofFn paired) prepare hdensity (price c h)
    (by rw [horig]; exact hsecant c h) (model c h).head (G c g) (loss x) K L
    (εg c) hK hL (hhead c h) hgc (hloss x) ((model c h).encode x) (E c e x)
  rw [horig, hrep, herror] at happrox
  refine happrox.trans (mul_le_mul_of_nonneg_left ?_ hL)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hec x) le_rfl) hK)

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
