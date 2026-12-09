module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.Interval.Finset.Nat
import all Init.Data.Repr -- For reducing Nat.toDigits in the finite checks.

/-!
Exact n=3 parity-label diagnostics. These finite statements concern a single observed coordinate, not arbitrary classical records or quantum advantage.

Preserved from qpg-23 `74eefc930c2f06d59e22d2620990ccdcc4c2856f`, `OPEN-QUESTIONS/quantum-parameter-generation/experiments/qk-lean/L1Impossibility.lean`.
Historical finite checks and scalar identities retain their original mathematical scope.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ParityImpossibility

open Finset
set_option maxRecDepth 4000

/-- The parity of the binary digits of a natural number. -/
def bitParity (x : ℕ) : ℕ := (Nat.toDigits 2 x).count (Char.ofNat 49) % 2

/-- The XOR-parity label for two three-bit values. -/
def label (a b : Fin 8) : ℕ := bitParity (a.val ^^^ b.val)

/-- Each fixed first input has four labels of either parity. -/
theorem l1a_indep_a :
    ∀ a₀ : Fin 8,
      (Finset.univ.filter (fun b => label a₀ b = 0)).card = 4
    ∧ (Finset.univ.filter (fun b => label a₀ b = 1)).card = 4 := by
  decide

/-- Each fixed second input has four labels of either parity. -/
theorem l1a_indep_b :
    ∀ b₀ : Fin 8,
      (Finset.univ.filter (fun a => label a b₀ = 0)).card = 4
    ∧ (Finset.univ.filter (fun a => label a b₀ = 1)).card = 4 := by
  decide

/-- Every predictor of the first input alone matches exactly half of the 64 pairs. -/
theorem l1b_accuracy_half :
    ∀ f : Fin 8 → Fin 2,
      (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
        f p.1 = label p.1 p.2)).card = 32 := by
  decide

end QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ParityImpossibility
