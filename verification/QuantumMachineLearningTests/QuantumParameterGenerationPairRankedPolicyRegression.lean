import QuantumMachineLearning.QuantumParameterGeneration.PairRankedPolicy
import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

private def rankedQ (index : ℕ) (score : ℚ)
    (payload : List PairPayloadByte) (family : ℕ) : PairRankedItem ℚ ℕ :=
  ⟨index,score,payload,family⟩

-- Score precedes payload and family; a later available candidate can win.
example :
    pairRankedChoose (1:ℚ)
      [rankedQ 0 (3/4) [0] 0, rankedQ 1 (1/2) [255] 9] =
      some (rankedQ 1 (1/2) [255] 9) := by
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,rankedQ]

-- Equal scores compare the actual bytes, before the family order.
example :
    pairRankedChoose (1/4:ℚ)
      [rankedQ 0 (1/4) [1,0] 0, rankedQ 1 (1/4) [0,1] 9] =
      some (rankedQ 1 (1/4) [0,1] 9) := by
  have hb : ([0,1] : List PairPayloadByte) < [1,0] := by decide
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,rankedQ,hb]

example :
    pairRankedBest [rankedQ 0 (1/4) [7] 9, rankedQ 1 (1/4) [7] 2] =
      some (rankedQ 1 (1/4) [7] 2) := by
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,rankedQ]

-- Remaining exact-key ties use list occurrence, not the numeric index.
example :
    pairRankedBest [rankedQ 9 (1/4) [7] 2, rankedQ 1 (1/4) [7] 2] =
      some (rankedQ 9 (1/4) [7] 2) := by
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,rankedQ]

example :
    pairRankedBest [rankedQ 1 (1/4) [7] 2, rankedQ 9 (1/4) [7] 2] =
      some (rankedQ 1 (1/4) [7] 2) := by
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,rankedQ]

example : pairRankedChoose (0:ℚ) ([] : List (PairRankedItem ℚ ℕ)) = none := by decide

example :
    pairRankedChoose (1/8:ℚ) [rankedQ 0 (1/4) [0] 0, rankedQ 1 (1/2) [1] 1] =
      none := by
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,rankedQ]

example :
    pairRankedChoose (1/4:ℚ) [rankedQ 0 (1/4) [0] 0, rankedQ 1 (1/2) [1] 1] =
      some (rankedQ 0 (1/4) [0] 0) := by
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,rankedQ]

example (cut : ℚ) (items : List (PairRankedItem ℚ ℕ)) :
    pairRankedChoose cut items =
      pairRankedBest (items.filter (fun a => decide (a.score ≤ cut))) :=
  pairRankedChoose_eq_filter cut items

example (cut : ℚ) (items : List (PairRankedItem ℚ ℕ)) :
    pairRankedChoose cut items = none ↔ ∀ a ∈ items, cut < a.score :=
  pairRankedChoose_eq_none cut items

example (items : List (PairRankedItem ℚ ℕ)) (a b : PairRankedItem ℚ ℕ)
    (h : pairRankedBest items = some a) (hb : b ∈ items)
    (hk : pairRankedKey b = pairRankedKey a) :
    items.idxOf a ≤ items.idxOf b :=
  pairRankedBest_first_equal_key h hb hk

example (cut cut' : ℚ) (items : List (PairRankedItem ℚ ℕ)) (a : PairRankedItem ℚ ℕ)
    (hc : cut ≤ cut') (h : pairRankedChoose cut items = some a) :
    pairRankedChoose cut' items = some a :=
  pairRankedChoose_mono_cut hc h

-- Python byte ordering disagrees with the little-endian integer even at equal length.
example : ([0,1] : List PairPayloadByte) < [1,0] := by decide
example : pairPayloadReadBytes [1,0] < pairPayloadReadBytes [0,1] := by decide
example : ([0] : List PairPayloadByte) < [0,0] := by decide

private def rowWordOne : PairDyadicRow := ⟨1,0,0,4095,by decide⟩
private def rowWord8192 : PairDyadicRow := ⟨0,1,0,4095,by decide⟩

-- The same reversal occurs for two actual legal five-byte pair payloads.
example : pairPayloadBytes [rowWordOne] = [1,0,0,0,0] := by decide
example : pairPayloadBytes [rowWord8192] = [0,32,0,0,0] := by decide
example : pairPayloadBytes [rowWord8192] < pairPayloadBytes [rowWordOne] := by decide
example :
    pairPayloadReadBytes (pairPayloadBytes [rowWordOne]) <
      pairPayloadReadBytes (pairPayloadBytes [rowWord8192]) := by decide
example : pairPayloadDecode 1 (pairPayloadBytes [rowWordOne]) = some [rowWordOne] :=
  pairPayloadDecode_bytes [rowWordOne] (by decide) (by decide)
example : pairPayloadDecode 1 (pairPayloadBytes [rowWord8192]) = some [rowWord8192] :=
  pairPayloadDecode_bytes [rowWord8192] (by decide) (by decide)

private def rankedRows (j : Fin 4) : Option (Fin 1 → PairDyadicRow) :=
  if j.val = 0 then none else some (fun _ => if j.val = 1 then rowWordOne else rowWord8192)
private def rankedScores (j : Fin 4) : Option ℚ :=
  if j.val = 1 then none else some (if j.val = 3 then 1/8 else 1/4)
private def acceptedThree : PairRankedItem ℚ (Fin 4) :=
  ⟨3,1/8,[0,32,0,0,0],3⟩
private def acceptedTwo : PairRankedItem ℚ (Fin 4) :=
  ⟨2,1/4,[0,32,0,0,0],2⟩

-- Slot 0 has no row; slot 1 has no certificate. Neither becomes a default candidate.
example :
    pairRankedItems rankedRows rankedScores (fun _ => true) =
      [acceptedTwo,acceptedThree] := by rfl

example :
    pairRankedChoose (1/4:ℚ) (pairRankedItems rankedRows rankedScores (fun _ => true)) =
      some acceptedThree := by
  change pairRankedChoose (1/4:ℚ) [acceptedTwo,acceptedThree] = some acceptedThree
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,acceptedTwo,acceptedThree]

-- Restricting the allowed policy keeps the original family 2, without renumbering it.
example :
    pairRankedChoose (1/4:ℚ)
      (pairRankedItems rankedRows rankedScores (fun j => decide (j.val = 2))) =
      some acceptedTwo := by
  change pairRankedChoose (1/4:ℚ) [acceptedTwo] = some acceptedTwo
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,acceptedTwo]

example :
    pairRankedChoose (1/16:ℚ) (pairRankedItems rankedRows rankedScores (fun _ => true)) =
      none := by
  change pairRankedChoose (1/16:ℚ) [acceptedTwo,acceptedThree] = none
  norm_num [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,
    pairRankedKey_lt_iff,acceptedTwo,acceptedThree]

example :
    pairRankedRowsItem (0 : Fin 1) (none : Option (Fin 1 → PairDyadicRow)) (some (0:ℚ)) =
      none := by decide

example :
    pairRankedRowsItem (0 : Fin 1) (some (fun (_ : Fin 1) => rowWordOne)) (none : Option ℚ) =
      none := by decide

example (cut : ℚ) (items : List (PairRankedItem ℚ ℕ)) (a : PairRankedItem ℚ ℕ)
    (h : pairRankedChoose cut items = some a) :
    a ∈ items ∧ a.score ≤ cut ∧ ∀ c ∈ items, pairRankedKey a ≤ pairRankedKey c :=
  ⟨pairRankedChoose_mem h, ((pairRankedChoose_eq_some_iff cut items a).mp h).2,
    fun _ hc => pairRankedChoose_key_le h hc⟩

-- Real checked-certificate adapter: all missing rows and empty allowed policies do not return.
example (r : Fin 15 → ℝ) (η : ℝ) (ω : ℕ → PairIntegerRecord 1)
    (t : Option (Fin 15)) :
    pairRankedLookChoose (pairIntegerDecodeEquiv 1) r
      (fun _ _ (_ : Fin 3) => none) (fun _ => true) η ω t = none := by
  simp [pairRankedLookChoose,pairRankedLookItems,pairRankedItems,pairRankedRowsItem,
    pairEligibleRowsAt,pairRankedChoose,pairRankedBest]

example (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord 1) (Fin 1) 3)
    (η : ℝ) (ω : ℕ → PairIntegerRecord 1) (t : Option (Fin 15)) :
    pairRankedLookChoose (pairIntegerDecodeEquiv 1) r rows (fun _ => false) η ω t =
      none := by
  simp [pairRankedLookChoose,pairRankedLookItems,pairRankedItems,
    pairRankedChoose,pairRankedBest]

example {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (allowed : Fin m → Bool)
    (η : ℝ) (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15))
    (a : PairRankedItem ℝ (Fin m))
    (h : pairRankedLookChoose (pairIntegerDecodeEquiv b) r rows allowed η ω t = some a) :
    allowed a.index = true ∧ ∃ q, pairEligibleRowsAt rows ω t a.index = some q ∧
      pairEligibleCertificate (pairIntegerDecodeEquiv b) r rows ω t a.index = some a.score ∧
      a.payload = pairPayloadBytes (List.ofFn q) ∧ a.family = a.index.val ∧
      a.score ≤ η^2 :=
  pairRankedLookChoose_returned _ r rows allowed η ω t a h

example {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (allowed : Fin m → Bool)
    (η : ℝ) (t : Option (Fin 15)) (ω ω' : ℕ → PairIntegerRecord b)
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairRankedLookChoose (pairIntegerDecodeEquiv b) r rows allowed η ω t =
      pairRankedLookChoose (pairIntegerDecodeEquiv b) r rows allowed η ω' t :=
  pairRankedLookChoose_congr _ r rows allowed η t h

#print axioms pairRankedKey_lt_iff
#print axioms pairRankedBest_eq_some_iff
#print axioms pairRankedBest_first_equal_key
#print axioms pairRankedChoose_eq_none
#print axioms pairRankedChoose_eq_filter
#print axioms pairRankedItems_mem_iff
#print axioms pairRankedLookChoose_returned
#print axioms pairRankedLookChoose_congr

end Qatlib.QuantumParameterGeneration
