import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerIntervals

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Qatlib.QuantumParameterGeneration

-- Python's CELLS order is (+,+), (+,-), (-,+), (-,-).
example : (List.ofFn (pairCellMomentSign 0),
    List.ofFn (pairCellMomentSign 1), List.ofFn (pairCellMomentSign 2)) =
    ([1,1,-1,-1], [1,-1,1,-1], [1,-1,-1,1]) := by decide

example : pairCellMomentCount ![8,8,8,8] 0 = 0 ∧
    pairCellMomentCount ![8,8,8,8] 1 = 0 ∧
    pairCellMomentCount ![8,8,8,8] 2 = 0 := by decide

example : pairCellMomentCount ![0,0,16,16] 0 = -32 ∧
    pairCellMomentCount ![0,0,16,16] 1 = 0 ∧
    pairCellMomentCount ![0,0,16,16] 2 = 0 := by decide

example (C : Fin 4 → ℕ) (n : ℕ) (hC : ∑ j, C j = n) (k : Fin 3) :
    -(n:ℤ) ≤ pairCellMomentCount C k ∧ pairCellMomentCount C k ≤ n ∧
      (pairCellMomentCount C k - n) % 2 = 0 :=
  pairCellMomentCount_valid C n hC k

example {b n : ℕ} (v : Fin n → PairIntegerRecord b) (k : Fin 3) (i : Fin b) :
    -(n:ℤ) ≤ pairIntegerPrefixMomentCount v k i ∧
      pairIntegerPrefixMomentCount v k i ≤ n ∧
      (pairIntegerPrefixMomentCount v k i - n) % 2 = 0 :=
  pairIntegerPrefixMomentCount_valid v k i

-- Negative floor is not truncation toward zero.
example : pairIntegerLowerEndpoint (-1/3) 0 = -21846 ∧
    pairIntegerUpperEndpoint (-1/3) 0 = -21845 := by
  norm_num [pairIntegerLowerEndpoint, pairIntegerUpperEndpoint,
    pairRationalRawLower, pairRationalRawUpper]

example : pairCheckedIntegerInterval 0 1 = some ⟨-32768,32768⟩ := by
  norm_num [pairCheckedIntegerInterval, pairIntegerRoundedInterval,
    pairIntegerLowerEndpoint, pairIntegerUpperEndpoint,
    pairRationalRawLower, pairRationalRawUpper]
example : pairCheckedIntegerInterval (1/4) 0 = some ⟨16384,16384⟩ := by
  norm_num [pairCheckedIntegerInterval, pairIntegerRoundedInterval,
    pairIntegerLowerEndpoint, pairIntegerUpperEndpoint,
    pairRationalRawLower, pairRationalRawUpper]
example : pairCheckedIntegerInterval 0 (-1/4) = none := by
  norm_num [pairCheckedIntegerInterval, pairRationalRawLower, pairRationalRawUpper]

-- Raw emptiness is checked before rounding, even when both integer endpoints coincide.
example : pairIntegerRoundedInterval (1/2+1/262144) 0 = ⟨32768,32768⟩ ∧
    pairCheckedIntegerInterval (1/2+1/262144) 0 = none := by
  norm_num [pairCheckedIntegerInterval, pairIntegerRoundedInterval,
    pairIntegerLowerEndpoint, pairIntegerUpperEndpoint,
    pairRationalRawLower, pairRationalRawUpper]

example : pairIntegerMomentBox (fun (_ : Fin 3) (_ : Fin 1) => (262146:ℤ))
    524288 0 = none := by
  norm_num [pairIntegerMomentBox, pairIntegerRawBoxValid,
    pairRationalRawLower, pairRationalRawUpper]

example (m r : ℚ) (I : PairIntegerInterval)
    (h : pairCheckedIntegerInterval m r = some I) :
    -32768 ≤ I.lower ∧ I.lower ≤ I.upper ∧ I.upper ≤ 32768 :=
  pairCheckedIntegerInterval_bounds m r I h

example (m r : ℚ) :
    pairCheckedIntegerInterval m r = none ↔
      pairRationalRawUpper m r < pairRationalRawLower m r :=
  pairCheckedIntegerInterval_eq_none m r

example (m r : ℚ) :
    pairIntegerLowerEndpoint m r =
      (65536 * pairRationalRawLower m r).num /
        (65536 * pairRationalRawLower m r).den :=
  pairIntegerLowerEndpoint_ediv m r

example (m r : ℚ) :
    (pairIntegerLowerEndpoint m r:ℝ)/65536 =
      pairSampleLowerGrid (m:ℝ) (r:ℝ) :=
  pairIntegerLowerEndpoint_cast m r

example (m r : ℚ) :
    (pairIntegerUpperEndpoint m r:ℝ)/65536 =
      pairSampleUpperGrid (m:ℝ) (r:ℝ) :=
  pairIntegerUpperEndpoint_cast m r

-- N = 0 has the complete half-domain, independently of the supplied radius or counts.
example (A : Fin 3 → Fin 10 → ℤ) (r : ℚ) :
    pairIntegerMomentBox A 0 r = some (pairIntegerZeroBox 10) :=
  pairIntegerMomentBox_zero A r

example : pairIntegerMomentBox (fun (_ : Fin 3) (_ : Fin 1) => (7:ℤ)) 0 (-9) =
    some (fun _ _ => ⟨-32768,32768⟩) := by decide

private def actualFour : Fin 4 → PairIntegerRecord 1 := ![0,1,8,9]
private def uniformTape (j : ℕ) : PairIntegerRecord 1 :=
  if j % 4 = 0 then 0 else if j % 4 = 1 then 1 else if j % 4 = 2 then 8 else 9

-- These are real bounded integer words interpreted by the production decoder.
example (k : Fin 3) : pairIntegerPrefixMomentCount actualFour k 0 = 0 := by
  fin_cases k <;> decide

private theorem uniform_counts (k : Fin 3) :
    pairIntegerPrefixMomentCount (pairRecordPrefix 32 uniformTape) k 0 = 0 := by
  fin_cases k <;> decide

example : pairIntegerPrefixBox (fun _ => 1/4) uniformTape (some 0) =
    some (fun _ _ => ⟨-16384,16384⟩) := by
  change pairIntegerMomentBox (pairIntegerPrefixMomentCount
    (pairRecordPrefix 32 uniformTape)) 32 (1/4) = _
  have hc : pairIntegerPrefixMomentCount (pairRecordPrefix 32 uniformTape) =
      fun _ _ => 0 := by
    funext k i
    fin_cases i
    exact uniform_counts k
  rw [hc]
  norm_num [pairIntegerMomentBox, pairIntegerRawBoxValid,
    pairRationalRawLower, pairRationalRawUpper]
  funext k i
  norm_num [pairIntegerRoundedBox, pairIntegerRoundedInterval,
    pairIntegerLowerEndpoint, pairIntegerUpperEndpoint,
    pairRationalRawLower, pairRationalRawUpper]

example {b : ℕ} (ω : ℕ → PairIntegerRecord b) (n : ℕ) (k : Fin 3) (i : Fin b) :
    (pairIntegerPrefixMean (pairRecordPrefix n ω) k i : ℝ) =
      pairSampleMean (pairRecordObservations (pairIntegerDecodeEquiv b)
        (fun j ω => ω j) k i) n ω :=
  pairIntegerPrefixMean_cast ω n k i

example {b : ℕ} (r : Fin 15 → ℚ) (ω : ℕ → PairIntegerRecord b) (t : Fin 15) :
    pairIntegerRawBoxValid
      (pairIntegerPrefixMomentCount (pairRecordPrefix (pairPositiveSampleSize t) ω))
      (pairPositiveSampleSize t) (r t) ↔
    pairEligibleRawValid (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω (some t) :=
  pairIntegerRawBoxValid_prefix_iff r ω t

example {b : ℕ} (r : Fin 15 → ℚ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) :
    pairIntegerPrefixBox r ω t = none ↔
      ¬pairEligibleRawValid (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t :=
  pairIntegerPrefixBox_eq_none_iff r ω t

example {b : ℕ} (r : Fin 15 → ℚ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (B : PairIntegerBox b)
    (h : pairIntegerPrefixBox r ω t = some B) :
    pairEligibleRawValid (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t ∧
    pairIntegerBoxLower B =
      pairEligibleGridLower (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t ∧
    pairIntegerBoxUpper B =
      pairEligibleGridUpper (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t :=
  pairIntegerPrefixBox_cast r ω t B h

example {b : ℕ} (r : Fin 15 → ℚ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (B : PairIntegerBox b)
    (h : pairIntegerPrefixBox r ω t = some B) :
    pairEligibleBoxBounds (pairIntegerBoxLower B) (pairIntegerBoxUpper B) :=
  pairIntegerPrefixBox_bounds r ω t B h

example {b : ℕ} (r : Fin 15 → ℚ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (B : PairIntegerBox b)
    (h : pairIntegerPrefixBox r ω t = some B) :
    pairEligiblePhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) ↔
      pairWitnessPhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) :=
  pairIntegerPrefixBox_physical_iff_witness r ω t B h

-- A typed moment array can have ordered intervals without a physically valid triple.
-- This does not assert that the displayed array comes from a joint histogram.
private def impossibleBox : PairIntegerBox 1 := fun _ _ => ⟨-32768,-32768⟩

example : pairIntegerMomentBox (fun (_ : Fin 3) (_ : Fin 1) => (-16:ℤ)) 32 0 =
    some impossibleBox := by
  norm_num [pairIntegerMomentBox, pairIntegerRawBoxValid,
    pairRationalRawLower, pairRationalRawUpper]
  funext k i
  norm_num [pairIntegerRoundedBox, pairIntegerRoundedInterval,
    pairIntegerLowerEndpoint, pairIntegerUpperEndpoint,
    pairRationalRawLower, pairRationalRawUpper, impossibleBox]

example : ¬pairWitnessPhysical (pairIntegerBoxLower impossibleBox)
    (pairIntegerBoxUpper impossibleBox) := by
  intro h
  have bad := h 0
  norm_num [pairIntegerBoxLower, pairIntegerBoxUpper, impossibleBox,
    pairZeroClamp, pairSpinAdmissible] at bad

#print axioms pairCellMomentCount_valid
#print axioms pairIntegerPrefixMomentCount_cast
#print axioms pairIntegerPrefixMean_cast
#print axioms pairIntegerLowerEndpoint_cast
#print axioms pairIntegerUpperEndpoint_cast
#print axioms pairIntegerMomentBox_eq_none
#print axioms pairIntegerMomentBox_bounds
#print axioms pairIntegerRawBoxValid_prefix_iff
#print axioms pairIntegerPrefixBox_eq_none_iff
#print axioms pairIntegerPrefixBox_cast
#print axioms pairIntegerPrefixBox_physical_iff_witness

end Qatlib.QuantumParameterGeneration
