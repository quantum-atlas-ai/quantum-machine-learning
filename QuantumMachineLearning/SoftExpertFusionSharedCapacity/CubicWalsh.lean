module

public import Init

/-!
# Exact cubic Walsh score range

An integer array of depth `n` has one entry per binary address. The two half
blocks of the transform implement the unnormalized Walsh butterfly. The
trilinear score contracts two transformed sign vectors against the middle
sign vector, as in the complete tripartite fusion witness.

-/

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- A binary tree of depth n represents the 2^n entries of a signal. -/
@[expose, reducible] public def Signal : Nat → Type
  | 0 => Int
  | n+1 => Signal n × Signal n

/-- Apply an integer operation to corresponding entries. -/
@[expose] public def combine (op : Int → Int → Int) : (n : Nat) → Signal n → Signal n → Signal n
  | 0, x, y => op x y
  | n+1, x, y => (combine op n x.1 y.1, combine op n x.2 y.2)

/-- A constant vector on all binary addresses. -/
@[expose] public def flat (v : Int) : (n : Nat) → Signal n
  | 0 => v
  | n+1 => (flat v n, flat v n)

/-- The unnormalized Walsh transform in binary address order. -/
@[expose] public def walsh : (n : Nat) → Signal n → Signal n
  | 0, x => x
  | n+1, x =>
    let a := walsh n x.1
    let b := walsh n x.2
    (combine (· + ·) n a b, combine (· - ·) n a b)

/-- Squared Euclidean length. -/
@[expose] public def energy : (n : Nat) → Signal n → Int
  | 0, x => x*x
  | n+1, x => energy n x.1 + energy n x.2

/-- Each entry of an actual parameter vector has value +1 or -1. -/
@[expose] public def signs : (n : Nat) → Signal n → Prop
  | 0, x => x = 1 ∨ x = -1
  | n+1, x => signs n x.1 ∧ signs n x.2

/-- Contraction of three arrays over their common binary address. -/
@[expose] public def contract : (n : Nat) → Signal n → Signal n → Signal n → Int
  | 0, x, v, y => x*v*y
  | n+1, x, v, y => contract n x.1 v.1 y.1 + contract n x.2 v.2 y.2

/-- The cubic score of the complete tripartite Walsh coefficient tensor. -/
@[expose] public def cubic (n : Nat) (u v w : Signal n) : Int :=
  contract n (walsh n u) v (walsh n w)

/-- Orthogonality of the two butterfly branches, summed over all entries. -/
public theorem energy_butterfly (n : Nat) (a b : Signal n) :
    energy n (combine (· + ·) n a b) + energy n (combine (· - ·) n a b) =
      2 * (energy n a + energy n b) := by
  induction n with
  | zero => simp only [energy, combine]; grind
  | succ n ih =>
    simp only [energy, combine]
    have h₁ := ih a.1 b.1
    have h₂ := ih a.2 b.2
    omega

/-- Parseval's identity for the specified unnormalized Walsh transform. -/
public theorem walsh_energy (n : Nat) (x : Signal n) :
    energy n (walsh n x) = (2:Int)^n * energy n x := by
  induction n with
  | zero => simp [walsh]
  | succ n ih =>
    simp only [walsh, energy, energy_butterfly, ih, Int.pow_succ]
    grind

/-- Every admissible sign table has squared length equal to its number of entries. -/
public theorem sign_energy (n : Nat) (x : Signal n) (hx : signs n x) :
    energy n x = (2:Int)^n := by
  induction n with
  | zero => rcases hx with h | h <;> simp [energy, h]
  | succ n ih =>
    simp only [energy, ih x.1 hx.1, ih x.2 hx.2, Int.pow_succ]
    grind

/-- A middle sign array bounds both tails of the contraction by two energies. -/
public theorem middle_bounds (n : Nat) (x v y : Signal n) (hv : signs n v) :
    -(energy n x + energy n y) ≤ 2 * contract n x v y ∧
    2 * contract n x v y ≤ energy n x + energy n y := by
  induction n with
  | zero =>
    change v = 1 ∨ v = -1 at hv
    change -(x*x + y*y) ≤ 2*(x*v*y) ∧ 2*(x*v*y) ≤ x*x+y*y
    have h₁ := Int.sq_nonneg (x+y)
    have h₂ := Int.sq_nonneg (x-y)
    rcases hv with h | h <;> subst v <;> grind
  | succ n ih =>
    have h₁ := ih x.1 v.1 y.1 hv.1
    have h₂ := ih x.2 v.2 y.2 hv.2
    simp only [energy, contract]
    omega

/-- On equal outer signals, both constant middle arrays realize the endpoints. -/
public theorem constant_middle (n : Nat) (x : Signal n) :
    contract n x (flat 1 n) x = energy n x ∧
    contract n x (flat (-1) n) x = -(energy n x) := by
  induction n with
  | zero => simp [contract, flat, energy, Int.neg_mul]
  | succ n ih =>
    simp only [contract, flat, energy, (ih x.1).1, (ih x.2).1, (ih x.1).2, (ih x.2).2]
    grind

/-- The constant positive and negative middle settings are admissible at every depth. -/
public theorem flat_signs (n : Nat) : signs n (flat 1 n) ∧ signs n (flat (-1) n) := by
  induction n with
  | zero => simp [signs, flat]
  | succ n ih => simp [signs, flat, ih.1, ih.2]

/-- The complete cubic tensor has range exactly from minus d squared to d squared. -/
public theorem cubic_range (n : Nat) (u v w : Signal n)
    (hu : signs n u) (hv : signs n v) (hw : signs n w) :
    let d := (2:Int)^n;
    -(d*d) ≤ cubic n u v w ∧ cubic n u v w ≤ d*d ∧
    cubic n u (flat 1 n) u = d*d ∧ cubic n u (flat (-1) n) u = -(d*d) := by
  dsimp only
  have h := middle_bounds n (walsh n u) v (walsh n w) hv
  have he := constant_middle n (walsh n u)
  simp only [walsh_energy, sign_energy n u hu, sign_energy n w hw] at h he
  unfold cubic
  exact ⟨by omega, by omega, he.1, he.2⟩

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
