module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# Sample--space arithmetic for arXiv:2604.07639v2

These are elementary proved consequences of explicitly supplied numerical
bounds.  They do not assume the NOPE simulation theorem or any quantum-advantage
source statement.  The comparison uses the quantum oracle-sketching sample
budget `M ≤ cQ*N*Q²` and the classical lower bound `M*S ≥ cC*N*QC`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

/-- Multiplicative form of the sample--space versus quantum-sample comparison.
If `M*S ≥ cC*N*QC` and the quantum sample budget is `M ≤ cQ*N*Q²`, then
`cC*QC ≤ cQ*Q²*S`.  No polylogarithmic factors are hidden in this statement. -/
theorem space_scaled_lower_bound {N QC Q M S cC cQ : ℝ}
    (hN : 0 < N) (hS : 0 ≤ S)
    (hlower : cC * N * QC ≤ M * S) (hquantum : M ≤ cQ * N * Q ^ 2) :
    cC * QC ≤ cQ * Q ^ 2 * S := by
  have hupper : M * S ≤ (cQ * N * Q ^ 2) * S :=
    mul_le_mul_of_nonneg_right hquantum hS
  have hchain : cC * N * QC ≤ (cQ * N * Q ^ 2) * S := hlower.trans hupper
  have hchain' : N * (cC * QC) ≤ N * (cQ * Q ^ 2 * S) := by
    convert hchain using 1 <;> ring
  exact (mul_le_mul_iff_of_pos_left hN).mp hchain'

/-- Division form of the sample--space comparison: at the quantum sample budget,
classical space is at least `(cC/cQ) * QC/Q²`. -/
theorem space_query_separation_lower_bound {N QC Q M S cC cQ : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hcQ : 0 < cQ) (hS : 0 ≤ S)
    (hlower : cC * N * QC ≤ M * S) (hquantum : M ≤ cQ * N * Q ^ 2) :
    (cC / cQ) * (QC / Q ^ 2) ≤ S := by
  have hscaled := space_scaled_lower_bound hN hS hlower hquantum
  have hden : 0 < cQ * Q ^ 2 := mul_pos hcQ (sq_pos_of_pos hQ)
  calc
    (cC / cQ) * (QC / Q ^ 2) = (cC * QC) / (cQ * Q ^ 2) := by ring
    _ ≤ S := (div_le_iff₀ hden).2 (by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hscaled)

end
end
end QuantumMachineLearning.Papers.MassiveData26
