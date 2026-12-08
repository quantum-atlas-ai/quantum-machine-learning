module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.TrainingOnlyObstruction
import QuantumMachineLearning.HybridNeuralEncoderGeneralization.EnvelopeCertificate
import QuantumMachineLearning.HybridNeuralEncoderGeneralization.HybridProductCover
import Mathlib.Tactic.NormNum

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.JointReadoutApproximation

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ProductWirePerturbation

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The one-qubit network can interpolate every length-N sequence and still incur large risk. -/
example {m N : ℕ} (sample : Fin N → Fin m) (hm : 0 < m) (hs : 2 * N ≤ m) :
    (1 : ℝ) / 2 ≤ populationRisk sample - empiricalRisk sample :=
  gap_at_least_half sample hm hs

/-- The encoder stays at its reference angle along the parameter path on the observed neighbourhood. -/
example {m N : ℕ} (sample : Fin N → Fin m) (k : Fin m) (hk : k ∈ seen sample)
    (x : Fin m → ℝ) (hx : ∀ j, j ≠ k → x j ≤ 1 / 2) (t : ℝ) :
    (∑ j, (t * weight sample j) * max 0 (x j - 1 / 2)) = 0 :=
  scaled_angle_eq_zero_near_seen sample k hk x hx t

/-- The simultaneous guarantee applies to all losses after observing the actual sample. -/
example {X : Type} [Fintype X] [DecidableEq X] {H : Type*} {n C : ℕ} (p : FinDist X)
    (loss : H → X → ℝ) (net : Fin C → X → ℝ) (ε t : ℝ) (hn : 0 < n) (ht : 0 < t)
    (bounded : ∀ c x, net c x ∈ Set.Icc 0 1)
    (approx : ∀ h, ∃ c, ∀ x, |loss h x - net c x| ≤ ε) :
    p.probEvent (fun sample : Fin n → X => ∃ h, 2 * ε + t ≤ riskGap p (loss h) sample) ≤
      (C : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2) :=
  uniform_finite_cover_gap p loss net ε t hn ht bounded approx

/-- One deterministic summable budget controls all certificate choices on the observed sample. -/
example {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (p : FinDist X)
    (E : ℕ → (Fin n → X) → Prop) (budget : ℕ → ℝ) (hb : ∀ c, 0 ≤ budget c)
    (hs : Summable budget) (hE : ∀ c, p.probEvent (E c) ≤ budget c) :
    p.probEvent (fun s => ∃ c, E c s) ≤ ∑' c, budget c :=
  probEvent_exists_le_tsum p E budget hb hs hE

#print axioms directional_secant_sum
#print axioms uniform_finite_cover_gap
#print axioms gap_at_least_half
#print axioms uniform_certificate_cover_gap

/-- Estimating a predeclared envelope allows a charge of order the inverse number of examples. -/
example {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (p : FinDist X) (e : X → ℝ)
    (hn : 0 < n) (he : ∀ x, e x ∈ Set.Icc 0 1) (r : ℝ) (hr : 0 ≤ r) :
    p.probEvent (fun s : Fin n → X => 2 * FinDist.avg e s + 8 * r / (n : ℝ) ≤ p.expect e) ≤
      Real.exp (-r) :=
  empiricalEnvelope_tail p e hn he r hr

#print axioms empiricalEnvelope_tail
#print axioms uniform_envelope_certificate_gap
#print axioms uniform_log_envelope_certificate_gap


open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-- The same CPTP list model consumes a diamond error in the presence of a reference. -/
example {d r : ℕ} (T S : QuantumChannel d d) (ε : ℝ) (he : 0 ≤ ε)
    (h : finiteDiamondNorm (T.map - S.map) ≤ ENNReal.ofReal ε)
    (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (tensorLeft T.map ρ - tensorLeft S.map ρ).traceNorm ≤ ε :=
  amplified_slot_error T S ε he h ρ hp ht

#print axioms amplified_slot_error
#print axioms runChannelCircuit_traceNorm_le
#print axioms joint_loss_approximation


/-- The price of a one-wire displacement is preserved in the full tensor preparation. -/
example {I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (ρ σ : ∀ i, Matrix (B i) (B i) ℂ) (j : I) (ha : ∀ i, i ≠ j → ρ i = σ i)
    (hp : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1) :
    (productEncoding ρ - productEncoding σ).traceNorm = (ρ j - σ j).traceNorm :=
  productEncoding_oneWire_traceNorm ρ σ j ha hp ht

#print axioms productEncoding_density
#print axioms productEncoding_oneWire_traceNorm

/-- The joint certificate applies to physical products of qubit states and their
actual encoder, CPTP and head recombinations. -/
example {X : Type} [Fintype X] [DecidableEq X] {I A ι : Type*} [Fintype I] [DecidableEq I]
    {H : ι → Type*} {D m n : ℕ} (p : FinDist X) (e : (I → Fin 2) ≃ Fin D)
    (wire : I → A → Matrix (Fin 2) (Fin 2) ℂ)
    (hpos : ∀ j z, (wire j z).PosSemidef) (htrace : ∀ j z, (wire j z).trace = 1)
    (M : Operator D) (hM : ‖M‖ ≤ 1) (loss : X → ℝ → ℝ) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hloss : ∀ x u v, |loss x u - loss x v| ≤ L * |u - v|)
    (hbounded : ∀ x v, loss x v ∈ Set.Icc 0 1)
    (model : (c : ι) → H c → HybridPredictor X I A D m)
    (price : (c : ι) → H c → I → A → A → ℝ)
    (hsecant : ∀ c h (j : I) (z z' : I → A), (∀ i, i ≠ j → z i = z' i) →
      |circuitScore M (List.ofFn (model c h).channel)
          (Matrix.reindex e e (productEncoding (fun i => wire i (z i)))) -
        circuitScore M (List.ofFn (model c h).channel)
          (Matrix.reindex e e (productEncoding (fun i => wire i (z' i))))| ≤ price c h j (z j) (z' j))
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
        riskGap p (hybridLoss M (fun z => Matrix.reindex e e
          (productEncoding (fun i => wire i (z i)))) loss (model c h)) s) ≤ ∑' c, budget c :=
  uniform_hybrid_product_gap p M hM
    (fun z => Matrix.reindex e e (productEncoding (fun i => wire i (z i))))
    (fun z => productEncoding_density e _ (fun i => hpos i (z i)) (fun i => htrace i (z i)))
    loss L K hL hK hloss hbounded model price hsecant hhead ec gc sc E C G εe εg εslot
    heCover hsCover hgCover budget hn he hs hh hb hsum

#print axioms log_card_productNetIndex
#print axioms uniform_productNet_gap
#print axioms uniform_hybrid_product_gap
