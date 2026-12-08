module

import QuantumMachineLearning.SoftExpertFusionSharedCapacity.SoftWitness
import QuantumMachineLearning.SoftExpertFusionSharedCapacity.WalshMoments
import QuantumMachineLearning.SoftExpertFusionSharedCapacity.CubicWalsh
import QuantumMachineLearning.SoftExpertFusionSharedCapacity.AffineGap

set_option autoImplicit false
set_option warningAsError true

open QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- An incidence assignment uses at most a distinguishable slots per parameter bit. -/
example {E V : Type*} [Finite E] [DecidableEq V] (edge : E → Finset V) (a : ℕ) :
    (∀ F : Finset E, F.card ≤ (F.biUnion edge).card * a) ↔
    ∃ slot : E → V × Fin a, Function.Injective slot ∧ ∀ e, (slot e).1 ∈ edge e :=
  bounded_assignment_iff edge a

/-- Degree-one extraction uses every and only uniquely marked interaction. -/
example {E V : Type*} [DecidableEq V] (family : Finset E)
    (edge : E → Finset V) (marks : Finset V) (weight : E → ℝ) :
    (markedPolynomial family edge marks weight).coeff 1 =
      ∑ e ∈ family, if ((edge e) ∩ marks).card = 1 then weight e else 0 :=
  coefficient_one_marked family edge marks weight

/-- On one fixed outer binary table the two permitted middle tables attain both extrema. -/
example (n : Nat) (u v w : Signal n) (hu : signs n u) (hv : signs n v) (hw : signs n w) :
    let d := (2:Int)^n;
    -(d*d) ≤ cubic n u v w ∧ cubic n u v w ≤ d*d ∧
    cubic n u (flat 1 n) u = d*d ∧ cubic n u (flat (-1) n) u = -(d*d) :=
  cubic_range n u v w hu hv hw

/-- Both endpoint witnesses belong to the allowed sign tables. -/
example (n : Nat) : signs n (flat 1 n) ∧ signs n (flat (-1) n) := flat_signs n

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

/-- Strict consumption of the actual expected empirical gain with a single joint parameter. -/
example {X S : Type*} [Fintype S] [Nonempty S] (w : X → ℝ)
    (first second : S → X → ℝ) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    (𝔼 y : Fin n → Bool, sSup (Set.range fun s => 1/2 -
      (∑ i, affineLoss (fused w first second s (x i)) (y i)) / (n:ℝ))) =
    empiricalSignedComplexity (Set.range (fused w first second)) x / 6 :=
  fused_mean_gap w first second hn x

/-- Use a range bound on actual sign tables to control all terms with a unique mark. -/
example {E V : Type*} [DecidableEq V] (active : Finset E)
    (edge : E → Finset V) (z : E → ℝ) (marks : Finset V) (k : ℕ)
    (degree : ∀ e ∈ active, (edge e).card ≤ k) (mid W : ℝ) (hW : 0 ≤ W)
    (vertices : ∀ s : V → ℝ, (∀ v, s v = 1 ∨ s v = -1) →
      multilinear active edge z s ∈ Set.Icc (mid-W) (mid+W))
    (s : V → ℝ) (hs : ∀ v, s v = 1 ∨ s v = -1) :
    |∑ e ∈ active, if ((edge e) ∩ marks).card = 1 then z e * ∏ i ∈ edge e, s i else 0| ≤
      2*(k:ℝ)^2*W :=
  single_mark_le active edge z marks k degree mid W hW vertices s hs

/-- Parseval and the fourth-moment estimate hold for the actual finite Walsh table. -/
example (n : ℕ) (c : Word n → ℝ) :
    (𝔼 s, (walshScore c s)^2) = coeffEnergy 1 c ∧
    (𝔼 s, (walshScore c s)^4) ≤ (coeffEnergy 3 c)^2 := walsh_moments n c

/-- Even with mixed-order dependence, the average absolute score of the specified
hyperedge list retains a degree-controlled fraction of its column Euclidean length. -/
example (n k : ℕ) (E : Finset (Finset (Fin n))) (z : Finset (Fin n) → ℝ)
    (hk : ∀ e ∈ E, e.card ≤ k) : Real.sqrt (∑ e ∈ E, (z e)^2) / (3:ℝ)^k ≤
    𝔼 s : Word n, |∑ e ∈ E, z e * ∏ i ∈ e, fairSign (s i)| :=
  sparse_absolute_lower n k E z hk

/-- Test the same sample and same fitted class on both sides of the density comparison. -/
example {X : Type*} {d n k : ℕ} (hd : 0 < d) (hn : 0 < n)
    (edges : Finset (Finset (Fin d))) (a : ℕ)
    (order : ∀ e ∈ edges, e.card ≤ k)
    (capacity : ∀ F : Finset {e // e ∈ edges}, F.card ≤ (F.biUnion fun e => e.val).card * a)
    (c : Finset (Fin d) → X → ℝ) (b : X → ℝ) (x : Fin n → X) :
    let H := (∑ e ∈ edges, Real.sqrt (∑ i, (c e (x i))^2)) / n
    let R := empiricalSignedComplexity (parityScoreClass edges c b) x
    R ≤ H ∧ H ≤ 3 * (2:ℝ)^k * (Real.sqrt a * 3^k) * (2*(k:ℝ)^2) * R :=
  empirical_density hd hn edges a order capacity c b x

/-- The lower comparison uses bounded actual experts, one common signing for every
sample size, and a strictly positive true Rademacher complexity in the denominator. -/
example {d : ℕ} (F : Finset (Finset (Fin d))) (hF : F.Nonempty) (ne : ∀ e ∈ F, e.Nonempty) :
    ∃ z : Finset (Fin d) → ℝ, (∀ s x, |signedExpert F z s x| ≤ 1) ∧
      ∀ {n : ℕ} (_hn : 0 < n) (x : Fin n → Bool),
        let H := (∑ e ∈ F, Real.sqrt (∑ i, (witnessAmplitude (x i) * z e / signingScale F)^2)) / n
        let R := empiricalSignedComplexity (Set.range (fused witnessGate
          (signedExpert F z) (fun s y => -(signedExpert F z s y)))) x
        0 < R ∧ ((F.card:ℝ)/signingScale F) ≤ H/R := support_ratio_witness F hF ne

#print axioms support_ratio_witness
#print axioms signedExpert_expansion
#print axioms witness_gate_valid
#print axioms empirical_density
#print axioms walsh_moments
#print axioms sparse_absolute_lower
#print axioms single_mark_le
#print axioms flat_signs
#print axioms fused_mean_gap
#print axioms bounded_assignment_iff
#print axioms coefficient_one_marked
#print axioms cubic_range
