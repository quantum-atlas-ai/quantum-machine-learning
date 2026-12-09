module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Address (m : ℕ) := Word m × Word m
abbrev Key (m : ℕ) := Bool × Address m

def wordDot {m : ℕ} (u v : Word m) : Bool :=
  (List.finRange m).foldl (fun acc i => Bool.xor acc (u i && v i)) false

def dot {m : ℕ} (x y : Address m) : Bool :=
  Bool.xor (wordDot x.1 y.1) (wordDot x.2 y.2)

def add {m : ℕ} (x y : Address m) : Address m :=
  (fun i => Bool.xor (x.1 i) (y.1 i), fun i => Bool.xor (x.2 i) (y.2 i))

def zeroAddress (m : ℕ) : Address m :=
  (fun _ => false, fun _ => false)

abbrev DualPair (m : ℕ) :=
  {a : (Address m ≃ Address m) × (Address m ≃ Address m) //
    a.1 (zeroAddress m) = zeroAddress m ∧
    ∀ x y, dot (a.1 x) (a.2 y) = dot x y}

structure Seed (m : ℕ) where
  dual : DualPair m
  shift : Address m
  phase : Word m → Bool
  sign : Bool

instance (m : ℕ) : Fintype (Seed m) := by
  classical
  letI : Fintype (DualPair m) := Fintype.ofFinite _
  exact Fintype.ofEquiv (DualPair m × Address m × (Word m → Bool) × Bool)
    ⟨fun (d, s, h, b) => ⟨d, s, h, b⟩, fun z => (z.dual, z.shift, z.phase, z.sign),
      fun _ => rfl, fun _ => rfl⟩

def value {m : ℕ} (seed : Seed m) (key : Key m) : Bool :=
  let x := key.2
  if key.1 then
    let (u, v) := seed.dual.val.2 (add x seed.shift)
    Bool.xor (Bool.xor (wordDot u v) (seed.phase u)) seed.sign
  else
    let (u, v) := seed.dual.val.1 x
    Bool.xor (Bool.xor (wordDot u v) (dot x seed.shift)) (seed.phase v)

structure Machine (m bits : ℕ) where
  initial : Fin (2^bits)
  step : ℕ → Fin (2^bits) → Key m → Bool → Fin (2^bits)
  answer : Fin (2^bits) → Bool

abbrev Trial (m : ℕ) := Seed m × Equiv.Perm (Key m)

def predictSign {m bits : ℕ} (machine : Machine m bits) (trial : Trial m) : Bool :=
  let address := (Fintype.equivFin (Key m)).symm
  let steps := List.finRange (Fintype.card (Key m))
  machine.answer (steps.foldl (fun state i =>
    let k := trial.2 (address i)
    machine.step i.val state k (value trial.1 k)) machine.initial)

def wins {m bits : ℕ} (machine : Machine m bits) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Trial m => predictSign machine t = t.1.sign).card

def contribution {m : ℕ} (key : Key m) (bit : Bool) : ZMod 3 :=
  if key.1 then (if bit then -1 else 1)
  else if key.2 = zeroAddress m ∧ bit = true then 2 * (2 : ZMod 3)^m else 0

def modThreeMachine (m : ℕ) : Machine m 2 where
  initial := 0
  step := fun _ state key bit =>
    let next := (state.val : ZMod 3) + contribution key bit
    ⟨next.val, lt_trans (ZMod.val_lt next) (by decide : 3 < 2^2)⟩
  answer := fun state => decide ((state.val : ZMod 3) ≠ (2 : ZMod 3)^m)

def ExactTwoBitRecovery : Prop :=
  ∀ m (trial : Trial m), predictSign (modThreeMachine m) trial = trial.1.sign

def OneBitRandomOrderConjecture : Prop :=
  ∃ start : ℕ, 0 < start ∧ ∀ m ≥ start, ∀ machine : Machine m 1,
    3 * wins machine < 2 * Fintype.card (Trial m)

end

end ExtremalForrelationStream
