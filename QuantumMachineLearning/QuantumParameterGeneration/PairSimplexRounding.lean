module

public import QuantumMachineLearning.QuantumParameterGeneration.PairDyadicPayload
public import Mathlib.Data.List.Sort

/-!
# Actual four-cell largest-remainder rounding

The finite arithmetic model uses the public (++,+-,-+,--) order and the
production grid 4096. Sorting is by descending integer remainder, then index.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

def pairRoundBase (C : Fin 4 → ℕ) (N : ℕ) (i : Fin 4) : ℕ :=
  4096 * C i / N

def pairRoundRemainder (C : Fin 4 → ℕ) (N : ℕ) (i : Fin 4) : ℕ :=
  4096 * C i % N

def pairRoundMissing (C : Fin 4 → ℕ) (N : ℕ) : ℕ :=
  4096 - ∑ i, pairRoundBase C N i

def pairRoundBefore (C : Fin 4 → ℕ) (N : ℕ) (i j : Fin 4) : Bool :=
  decide (pairRoundRemainder C N j < pairRoundRemainder C N i ∨
    (pairRoundRemainder C N i = pairRoundRemainder C N j ∧ i.val ≤ j.val))

def pairRoundOrder (C : Fin 4 → ℕ) (N : ℕ) : List (Fin 4) :=
  (List.finRange 4).mergeSort (pairRoundBefore C N)

def pairRoundSelected (C : Fin 4 → ℕ) (N : ℕ) : Finset (Fin 4) :=
  ((pairRoundOrder C N).take (pairRoundMissing C N)).toFinset

def pairRoundedCounts (C : Fin 4 → ℕ) (N : ℕ) (i : Fin 4) : ℕ :=
  if N = 0 then 1024 else
    pairRoundBase C N i + if i ∈ pairRoundSelected C N then 1 else 0

def pairSimplexFit? (C : Fin 4 → ℕ) (N : ℕ) : Option (Fin 4 → ℕ) :=
  if (∑ i, C i) = N then some (pairRoundedCounts C N) else none

theorem pairRound_decomposition (C : Fin 4 → ℕ) (N : ℕ) :
    N * (∑ i, pairRoundBase C N i) + (∑ i, pairRoundRemainder C N i) =
      4096 * (∑ i, C i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa [pairRoundBase, pairRoundRemainder, Nat.add_comm, Nat.mul_comm] using
    (Nat.mod_add_div (4096 * C i) N)

theorem pairRound_remainder_sum_lt (C : Fin 4 → ℕ) (N : ℕ) (hN : 0 < N) :
    (∑ i, pairRoundRemainder C N i) < 4 * N := by
  have h : (∑ i, pairRoundRemainder C N i) < ∑ _i : Fin 4, N :=
    Finset.sum_lt_sum
      (fun i _ => (Nat.mod_lt (4096 * C i) hN).le)
      ⟨0, Finset.mem_univ _, Nat.mod_lt (4096 * C 0) hN⟩
  simpa using h

theorem pairRound_budget (C : Fin 4 → ℕ) (N : ℕ)
    (hN : 0 < N) (hC : (∑ i, C i) = N) :
    (∑ i, pairRoundBase C N i) ≤ 4096 ∧
      N * pairRoundMissing C N = (∑ i, pairRoundRemainder C N i) ∧
        pairRoundMissing C N < 4 := by
  have hd := pairRound_decomposition C N
  rw [hC] at hd
  have hb : (∑ i, pairRoundBase C N i) ≤ 4096 := by
    have hle : N * (∑ i, pairRoundBase C N i) ≤ N * 4096 := by
      calc
        _ ≤ N * (∑ i, pairRoundBase C N i) + (∑ i, pairRoundRemainder C N i) := Nat.le_add_right _ _
        _ = 4096 * N := hd
        _ = N * 4096 := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hle hN
  have hm : N * pairRoundMissing C N = (∑ i, pairRoundRemainder C N i) := by
    have hsum := congrArg (fun x : ℕ => N * x) (Nat.sub_add_cancel hb)
    unfold pairRoundMissing
    nlinarith
  refine ⟨hb, hm, ?_⟩
  apply (Nat.mul_lt_mul_left hN).mp
  simpa [hm, Nat.mul_comm] using pairRound_remainder_sum_lt C N hN

theorem pairRoundBefore_total (C : Fin 4 → ℕ) (N : ℕ) (i j : Fin 4) :
    pairRoundBefore C N i j ∨ pairRoundBefore C N j i := by
  simp only [pairRoundBefore, decide_eq_true_eq]
  omega

theorem pairRoundBefore_trans (C : Fin 4 → ℕ) (N : ℕ) (i j k : Fin 4)
    (hij : pairRoundBefore C N i j) (hjk : pairRoundBefore C N j k) :
    pairRoundBefore C N i k := by
  simp only [pairRoundBefore, decide_eq_true_eq] at *
  omega

theorem pairRoundOrder_sorted (C : Fin 4 → ℕ) (N : ℕ) :
    (pairRoundOrder C N).Pairwise (fun i j => pairRoundBefore C N i j) :=
  List.pairwise_mergeSort (pairRoundBefore_trans C N)
    (fun i j => by simpa only [Bool.or_eq_true] using pairRoundBefore_total C N i j) _

theorem pairRoundOrder_perm (C : Fin 4 → ℕ) (N : ℕ) :
    (pairRoundOrder C N).Perm (List.finRange 4) :=
  List.mergeSort_perm _ _

theorem pairRoundOrder_length (C : Fin 4 → ℕ) (N : ℕ) :
    (pairRoundOrder C N).length = 4 := by
  simpa using (pairRoundOrder_perm C N).length_eq

theorem pairRoundOrder_nodup (C : Fin 4 → ℕ) (N : ℕ) :
    (pairRoundOrder C N).Nodup :=
  (pairRoundOrder_perm C N).nodup_iff.mpr (List.nodup_finRange 4)

theorem pairRoundSelected_card (C : Fin 4 → ℕ) (N : ℕ)
    (hN : 0 < N) (hC : (∑ i, C i) = N) :
    (pairRoundSelected C N).card = pairRoundMissing C N := by
  rw [pairRoundSelected, List.toFinset_card_of_nodup (pairRoundOrder_nodup C N).take,
    List.length_take, pairRoundOrder_length]
  exact Nat.min_eq_left (pairRound_budget C N hN hC).2.2.le

theorem pairRoundedCounts_sum (C : Fin 4 → ℕ) (N : ℕ)
    (hC : (∑ i, C i) = N) :
    (∑ i, pairRoundedCounts C N i) = 4096 := by
  by_cases hN : N = 0
  · simp [pairRoundedCounts, hN]
  · have hn : 0 < N := Nat.pos_of_ne_zero hN
    simp only [pairRoundedCounts, if_neg hN, Finset.sum_add_distrib]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [pairRoundSelected_card C N hn hC, pairRoundMissing]
    exact Nat.add_sub_of_le (pairRound_budget C N hn hC).1

theorem pairRoundedCounts_le_grid (C : Fin 4 → ℕ) (N : ℕ)
    (hC : (∑ i, C i) = N) (i : Fin 4) :
    pairRoundedCounts C N i ≤ 4096 := by
  have h := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => Nat.zero_le (pairRoundedCounts C N j))
    (Finset.mem_univ i)
  simpa only [pairRoundedCounts_sum C N hC] using h

theorem pairSimplexFit?_eq_none_iff (C : Fin 4 → ℕ) (N : ℕ) :
    pairSimplexFit? C N = none ↔ (∑ i, C i) ≠ N := by
  simp [pairSimplexFit?]

theorem pairSimplexFit?_law (C q : Fin 4 → ℕ) (N : ℕ)
    (h : pairSimplexFit? C N = some q) :
    (∑ i, q i) = 4096 ∧ ∀ i, q i ≤ 4096 := by
  unfold pairSimplexFit? at h
  split_ifs at h with hC
  · cases Option.some.inj h
    exact ⟨pairRoundedCounts_sum C N hC, pairRoundedCounts_le_grid C N hC⟩



/-- Rounding changes an individual scaled count by at most one grid unit. -/
theorem pairRoundedCounts_mul_bounds (C : Fin 4 → ℕ) (N : ℕ)
    (hN : 0 < N) (i : Fin 4) :
    4096 * C i ≤ pairRoundedCounts C N i * N + N ∧
      pairRoundedCounts C N i * N ≤ 4096 * C i + N := by
  have hd := Nat.mod_add_div (4096 * C i) N
  have hr := Nat.mod_lt (4096 * C i) hN
  have hr0 : 0 ≤ 4096 * C i % N := Nat.zero_le _
  simp only [pairRoundedCounts, if_neg (Nat.ne_of_gt hN)]
  split_ifs <;> constructor <;> dsimp [pairRoundBase] <;> nlinarith

theorem pairRoundedCounts_probability_error (C : Fin 4 → ℕ) (N : ℕ)
    (hN : 0 < N) (i : Fin 4) :
    |(pairRoundedCounts C N i : ℝ) / 4096 - (C i : ℝ) / N| ≤ 1/4096 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hl : (4096:ℝ) * C i ≤ (pairRoundedCounts C N i : ℝ) * N + N := by
    exact_mod_cast (pairRoundedCounts_mul_bounds C N hN i).1
  have hu : (pairRoundedCounts C N i : ℝ) * N ≤ (4096:ℝ) * C i + N := by
    exact_mod_cast (pairRoundedCounts_mul_bounds C N hN i).2
  have ha : |(pairRoundedCounts C N i : ℝ) * N - 4096 * C i| ≤ N := by
    rw [abs_le]
    constructor <;> linarith
  have he : (pairRoundedCounts C N i : ℝ)/4096 - (C i : ℝ)/N =
      ((pairRoundedCounts C N i : ℝ)*N - 4096*C i)/(4096*N) := by
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4096*N)]
  calc
    _ ≤ (N:ℝ)/(4096*N) := div_le_div_of_nonneg_right ha (by positivity)
    _ = 1/4096 := by field_simp

/-- Actual count rounding constructs a legal fitted payload row. -/
def pairRoundedRow (C : Fin 4 → ℕ) (N : ℕ) (hC : (∑ i, C i) = N) :
    PairDyadicRow :=
  pairDyadicRowOfCounts (pairRoundedCounts C N) (pairRoundedCounts_sum C N hC)

theorem pairRoundedRow_counts (C : Fin 4 → ℕ) (N : ℕ)
    (hC : (∑ i, C i) = N) :
    pairDyadicCounts (pairRoundedRow C N hC) = pairRoundedCounts C N :=
  pairDyadicCounts_ofCounts _ _

theorem pairRoundedRow_admissible (C : Fin 4 → ℕ) (N : ℕ)
    (hC : (∑ i, C i) = N) :
    pairSpinAdmissible (pairDyadicMoment (pairRoundedRow C N hC) 0)
      (pairDyadicMoment (pairRoundedRow C N hC) 1)
      (pairDyadicMoment (pairRoundedRow C N hC) 2) :=
  pairDyadicMoment_admissible _

theorem pairRoundedRecordProb_is_law {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (C : ι → Fin 4 → ℕ) (N : ℕ)
    (hC : ∀ i, (∑ k, C i k) = N) :
    (∀ x, 0 ≤ pairRecordProb e
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 0)
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 1)
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 2) x) ∧
    (∑ x, pairRecordProb e
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 0)
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 1)
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 2) x) = 1 :=
  pairDyadicRecordProb_is_law e _

end Qatlib.QuantumParameterGeneration
