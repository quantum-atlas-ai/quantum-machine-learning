module

public import QuantumMachineLearning.ExtremalForrelationStream.Correlation
import all QuantumMachineLearning.ExtremalForrelationStream.Correlation

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section

/-- A signed parity leaf. The Boolean constant encodes its sign. -/
structure Leaf (κ : Type*) where
  bit : Bool
  inputs : List κ

def Leaf.eval {κ : Type*} (p : Leaf κ) (x : κ → Bool) : Bool :=
  Bool.xor p.bit (parity x p.inputs)

inductive Decision (κ : Type*) where
  | leaf (p : Leaf κ)
  | test (key : κ) (bit : Bool) (yes : Leaf κ) (no : Decision κ)

def Decision.eval {κ : Type*} (x : κ → Bool) : Decision κ → Bool
  | .leaf p => p.eval x
  | .test k b p d => if x k = b then p.eval x else d.eval x

def Decision.keys {κ : Type*} : Decision κ → List κ
  | .leaf _ => []
  | .test k _ _ d => k :: d.keys

def Decision.mapLeaves {κ : Type*} (f : Leaf κ → Leaf κ) : Decision κ → Decision κ
  | .leaf p => .leaf (f p)
  | .test k b p d => .test k b (f p) (d.mapLeaves f)

/-- Relabeling the leaves preserves the tested keys. -/
theorem Decision.keys_mapLeaves {κ : Type*} (f : Leaf κ → Leaf κ) (d : Decision κ) :
    (d.mapLeaves f).keys = d.keys := by
  induction d with
  | leaf => rfl
  | test k b p d ih => simp [mapLeaves, keys, ih]

/-- A pointwise change of leaf outputs commutes with evaluation at a fixed input. -/
theorem Decision.eval_mapLeaves {κ : Type*} (x : κ → Bool) (f : Leaf κ → Leaf κ)
    (g : Bool → Bool) (hf : ∀ p, (f p).eval x = g (p.eval x)) (d : Decision κ) :
    (d.mapLeaves f).eval x = g (d.eval x) := by
  induction d with
  | leaf p => exact hf p
  | test k b p d ih =>
    by_cases h : x k = b <;> simp [mapLeaves, eval, h, hf, ih]

private def xorLeaf {κ : Type*} (key : κ) (f : Bool → Bool) (p : Leaf κ) : Leaf κ :=
  ⟨Bool.xor (f false) p.bit, if f false = f true then p.inputs else key :: p.inputs⟩

/-- A nonreset step xors its contribution into the leaf output. -/
private theorem xorLeaf_eval {κ : Type*} (k : κ) (f : Bool → Bool) (p : Leaf κ)
    (x : κ → Bool) : (xorLeaf k f p).eval x = Bool.xor (f (x k)) (p.eval x) := by
  have calcBit (a b c z y : Bool) :
      Bool.xor (Bool.xor a c) (if a = b then y else Bool.xor z y) =
        Bool.xor (if z then b else a) (Bool.xor c y) := by
    cases a <;> cases b <;> cases c <;> cases z <;> cases y <;> decide
  unfold Leaf.eval xorLeaf
  by_cases h : f false = f true <;> simp only [h, ↓reduceIte, parity, List.foldr_cons]
  · have he : f (x k) = f false := by cases x k <;> simp [h]
    rw [he, Bool.xor_assoc, h]
  · have he : f (x k) = if x k then f true else f false := by cases x k <;> rfl
    rw [he]
    simpa [h, parity] using calcBit (f false) (f true) p.bit (x k) (parity x p.inputs)

private def noReset {κ : Type*} (k : κ) (step : Bool → Bool → Bool) (d : Decision κ) :
    Decision κ := d.mapLeaves (xorLeaf k (step false))

/-- Compose one step with a prior decision list. A reset takes priority over earlier tests. -/
def Decision.advance {κ : Type*} (k : κ) (step : Bool → Bool → Bool) (d : Decision κ) :
    Decision κ :=
  if step false false = step true false then
    .test k false ⟨step false false, []⟩
      (if step false true = step true true then .leaf ⟨step false true, []⟩
        else noReset k step d)
  else if step false true = step true true then
    .test k true ⟨step false true, []⟩ (noReset k step d)
  else noReset k step d

/-- A Boolean map with distinct outputs acts as xor with its value at false. -/
private theorem step_eq {f : Bool → Bool → Bool} {b : Bool}
    (h : f false b ≠ f true b) (s : Bool) : f s b = Bool.xor (f false b) s := by
  cases s
  · simp
  · generalize e : f false b = p
    generalize e' : f true b = q
    rw [e, e'] at h
    cases p <;> cases q <;> simp_all

/-- Advancing the decision list applies the next step to its output. -/
theorem Decision.eval_advance {κ : Type*} (k : κ) (step : Bool → Bool → Bool) (d : Decision κ)
    (x : κ → Bool) : (d.advance k step).eval x = step (d.eval x) (x k) := by
  have hnr : (noReset k step d).eval x = Bool.xor (step false (x k)) (d.eval x) :=
    eval_mapLeaves x _ _ (fun p => xorLeaf_eval k (step false) p x) d
  unfold advance
  cases hx : x k
  · by_cases h : step false false = step true false
    · simp [h, hx, eval, Leaf.eval, parity]
      cases d.eval x <;> simp [h]
    · by_cases h' : step false true = step true true <;>
        simp [h, h', hx, eval, hnr] <;>
        exact (step_eq h (d.eval x)).symm
  · by_cases h' : step false true = step true true
    · by_cases h : step false false = step true false <;>
        simp [h, h', hx, eval, Leaf.eval, parity] <;>
        cases d.eval x <;> simp [h']
    · by_cases h : step false false = step true false <;>
        simp [h, h', hx, eval, hnr] <;>
        exact (step_eq h' (d.eval x)).symm

/-- The tested keys after a step form a sublist of the current key and the prior tests. -/
theorem Decision.keys_advance {κ : Type*} (k : κ) (step : Bool → Bool → Bool) (d : Decision κ) :
    (d.advance k step).keys.Sublist (k :: d.keys) := by
  unfold advance
  split <;> split <;> simp [keys, noReset, keys_mapLeaves, List.Sublist.cons]

/-- The steps are listed latest first, so recursion composes them in stream order. -/
def compile {κ : Type*} (initial : Bool) :
    List (κ × (Bool → Bool → Bool)) → Decision κ
  | [] => .leaf ⟨initial, []⟩
  | (k, step) :: rest => (compile initial rest).advance k step

/-- A compiled decision list implements the input-dependent state fold. -/
theorem compile_eval {κ : Type*} (x : κ → Bool) (initial : Bool)
    (p : List (κ × (Bool → Bool → Bool))) :
    (compile initial p).eval x = p.foldr (fun ks s => ks.2 s (x ks.1)) initial := by
  induction p with
  | nil => simp [compile, Leaf.eval, parity, Decision.eval]
  | cons ks p ih =>
    rcases ks with ⟨k, step⟩
    simp [compile, Decision.eval_advance, ih]

/-- The compiled tests form a sublist of the scheduled keys. -/
theorem compile_keys {κ : Type*} (initial : Bool) (p : List (κ × (Bool → Bool → Bool))) :
    (compile initial p).keys.Sublist (p.map Prod.fst) := by
  induction p with
  | nil => simp [compile, Decision.keys]
  | cons ks p ih =>
    rcases ks with ⟨k, step⟩
    exact (Decision.keys_advance k step _).trans (List.Sublist.cons_cons k ih)

end

end ExtremalForrelationStream
