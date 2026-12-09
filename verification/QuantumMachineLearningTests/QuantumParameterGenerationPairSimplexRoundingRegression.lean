import QuantumMachineLearning.QuantumParameterGeneration.PairSimplexRounding
import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Qatlib.QuantumParameterGeneration

example (C : Fin 4 → ℕ) (N : ℕ) (hN : 0 < N) (hC : (∑ i, C i) = N) :
    (∑ i, 4096*C i/N) ≤ 4096 ∧
      N * (4096 - ∑ i, 4096*C i/N) = (∑ i, 4096*C i%N) ∧
        4096 - (∑ i, 4096*C i/N) < 4 :=
  pairRound_budget C N hN hC

example (C : Fin 4 → ℕ) (N : ℕ) (hC : (∑ i, C i) = N) :
    (∑ i, pairRoundedCounts C N i) = 4096 :=
  pairRoundedCounts_sum C N hC

example (C : Fin 4 → ℕ) (N : ℕ) (hN : 0 < N) (i : Fin 4) :
    |(pairRoundedCounts C N i : ℝ)/4096 - (C i : ℝ)/N| ≤ 1/4096 :=
  pairRoundedCounts_probability_error C N hN i

example (i : Fin 4) : pairRoundedCounts (fun _ => 0) 0 i = 1024 := rfl

example : pairSimplexFit? (fun _ => 0) 0 = some (fun _ => 1024) := rfl

example : pairSimplexFit? (fun _ => 0) 32 = none := by decide

example : pairSimplexFit? (fun i => if i.val = 0 then 1 else 0) 0 = none := by decide

private def exactCounts : Fin 4 → ℕ := ![3,5,7,17]
private def tieCounts : Fin 4 → ℕ := ![1,1,1,8189]
private def splitCounts : Fin 4 → ℕ := ![1,2,3,8186]
private def edgeCounts : Fin 4 → ℕ := ![8191,1,0,0]

-- Uniqueness of sorted permutations checks the actual mergeSort result without
-- asking kernel reduction to execute its well-founded recursion.
private theorem roundOrder_eq (C : Fin 4 → ℕ) (N : ℕ) (l : List (Fin 4))
    (hs : l.Pairwise (fun i j => pairRoundBefore C N i j))
    (hp : l.Perm (List.finRange 4)) : pairRoundOrder C N = l := by
  refine List.Perm.eq_of_pairwise ?_ (pairRoundOrder_sorted C N) hs
    ((pairRoundOrder_perm C N).trans hp.symm)
  intro i j _ _ hij hji
  apply Fin.ext
  simp only [pairRoundBefore, decide_eq_true_eq] at hij hji
  omega

private theorem tie_order : pairRoundOrder tieCounts 8192 = [0,1,2,3] :=
  roundOrder_eq _ _ _ (by decide) (by decide)

private theorem split_order : pairRoundOrder splitCounts 8192 = [0,2,1,3] :=
  roundOrder_eq _ _ _ (by decide) (by decide)

private theorem edge_order : pairRoundOrder edgeCounts 8192 = [0,1,2,3] :=
  roundOrder_eq _ _ _ (by decide) (by decide)

example : pairRoundMissing exactCounts 32 = 0 := by decide

example : pairRoundedCounts exactCounts 32 = ![384,640,896,2176] := by
  funext i
  fin_cases i <;> decide

-- Four equal remainders require the public cell order, with two increments.
example : pairRoundOrder tieCounts 8192 = [0,1,2,3] := tie_order
example : pairRoundMissing tieCounts 8192 = 2 := by decide
example : pairRoundedCounts tieCounts 8192 = ![1,1,0,4094] := by
  funext i
  unfold pairRoundedCounts pairRoundSelected
  rw [tie_order]
  fin_cases i <;> decide

-- Descending remainder precedes the index tie-break.
example : pairRoundOrder splitCounts 8192 = [0,2,1,3] := split_order
example : pairRoundedCounts splitCounts 8192 = ![1,1,1,4093] := by
  funext i
  unfold pairRoundedCounts pairRoundSelected
  rw [split_order]
  fin_cases i <;> decide

example : pairRoundOrder edgeCounts 8192 = [0,1,2,3] := edge_order

private theorem edge_fit : pairRoundedCounts edgeCounts 8192 = ![4096,0,0,0] := by
  funext i
  unfold pairRoundedCounts pairRoundSelected
  rw [edge_order]
  fin_cases i <;> decide

private def edgeRow : PairDyadicRow :=
  pairRoundedRow edgeCounts 8192 (by decide)

private theorem edge_row : edgeRow = ⟨4096,0,0,0,by decide⟩ := by
  apply PairDyadicRow.ext <;>
    simp [edgeRow, pairRoundedRow, pairDyadicRowOfCounts, edge_fit]

example : edgeRow = ⟨4096,0,0,0,by decide⟩ := edge_row

example : pairDyadicDecode (pairDyadicEncode edgeRow) = some edgeRow :=
  pairDyadicDecode_encode edgeRow

example : pairDyadicEncode edgeRow = 4096 := by
  rw [edge_row]
  rfl

example : pairSpinAdmissible (pairDyadicMoment edgeRow 0)
    (pairDyadicMoment edgeRow 1) (pairDyadicMoment edgeRow 2) :=
  pairRoundedRow_admissible _ _ _

example :
    pairIntegerProbability (blocks := 1) (fun _ => pairDyadicMoment edgeRow 0)
      (fun _ => pairDyadicMoment edgeRow 1)
      (fun _ => pairDyadicMoment edgeRow 2) (0#8) = 1/64 := by
  rw [edge_row]
  norm_num [pairIntegerProbability_formula, pairProductWeight, pairSpinWeight,
    pairDyadicMoment, pairIntegerParity, pairIntegerCellBase, kernelSpin]

-- A rounded table gives the original law, including all 256 integer words.
example :
    (∀ z : PairIntegerRecord 1, 0 ≤
      pairIntegerProbability (fun _ => pairDyadicMoment edgeRow 0)
        (fun _ => pairDyadicMoment edgeRow 1) (fun _ => pairDyadicMoment edgeRow 2) z) ∧
      (∑ z : PairIntegerRecord 1,
        pairIntegerProbability (fun _ => pairDyadicMoment edgeRow 0)
          (fun _ => pairDyadicMoment edgeRow 1) (fun _ => pairDyadicMoment edgeRow 2) z) = 1 :=
  pairDyadicRecordProb_is_law (pairIntegerDecodeEquiv 1) (fun _ => edgeRow)

-- The same full-record law is derived for every valid observed count family.
example (blocks : ℕ) (C : Fin blocks → Fin 4 → ℕ) (N : ℕ)
    (hC : ∀ i, (∑ k, C i k) = N) :
    (∀ z : PairIntegerRecord blocks, 0 ≤ pairIntegerProbability
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 0)
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 1)
      (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 2) z) ∧
      (∑ z : PairIntegerRecord blocks, pairIntegerProbability
        (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 0)
        (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 1)
        (fun i => pairDyadicMoment (pairRoundedRow (C i) N (hC i)) 2) z) = 1 :=
  pairRoundedRecordProb_is_law (pairIntegerDecodeEquiv blocks) C N hC

#print axioms pairRound_budget
#print axioms pairRoundOrder_sorted
#print axioms pairRoundedCounts_sum
#print axioms pairRoundedCounts_probability_error
#print axioms pairRoundedRow_admissible
#print axioms pairRoundedRecordProb_is_law

end Qatlib.QuantumParameterGeneration
