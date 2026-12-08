module

public section

/-!

# Exact one-edge likelihood certificate for the smallest nontrivial HSBM

The planted model in view uses an even order `p ≥ 4` and `q ≥ 3` communities.
For `p = 4` the binomial coefficient `binom(n, 4)` vanishes when `n < 4`, so the
planted and null hypergraphs are the same distribution. The smallest instance
on which they can differ is therefore `n = 4`, `q = 3`: one potential 4-edge,
namely the full vertex set.

Definition 2 of arXiv:2510.08494v1 gives the edge bias
`f(a) = Σ_i ∏_j (1_{a_j = i} - 1/3)`. On four labels the identity
`81 * f = Σ_i (-2)^{count i}` holds, and the only values are `18, 9, 0, -9`.
This module certifies that integer numerator, the strict maximum-likelihood
sets of one observed edge and of one observed non-edge, the `S_3` label
symmetry, one tie that is coarser than label permutation, and the vanishing of
the interaction after summing out the last vertex.

It does not prove large-`n` weak recovery, Kikuchi readout, or a quantum
speedup. The Bernoulli comparison `Δprobability = ε * ΔfNum / 81` for
`0 < ε < θ < 1/2` is recorded in the research draft; the lemmas here are the
exact integer facts that comparison uses.
-/

set_option autoImplicit false

namespace QuantumMachineLearning.HypergraphSbmLabelRecovery

/-- Indicator that vertex `i` carries community `c`. -/
def ind (x : Fin 4 → Fin 3) (i : Fin 4) (c : Fin 3) : Nat :=
  if x i = c then 1 else 0

/-- Number of the four vertices labeled `c`. -/
def count (x : Fin 4 → Fin 3) (c : Fin 3) : Nat :=
  ind x 0 c + ind x 1 c + ind x 2 c + ind x 3 c

/-- Recursive value of `(-2)^n`: `powM2 0 = 1` and `powM2 (n+1) = powM2 n * (-2)`. -/
def powM2 : Nat → Int
  | 0 => 1
  | n + 1 => powM2 n * (-2)

/-- Unnormalized interaction `81 * f` from Definition 2 at `p = 4`, `k = 3`. -/
def fNum (x : Fin 4 → Fin 3) : Int :=
  powM2 (count x 0) + powM2 (count x 1) + powM2 (count x 2)

/-- All four vertices carry the same community. -/
def sameLabel (x : Fin 4 → Fin 3) : Prop :=
  x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3

/-- Case split on `Fin 3` from its value. -/
theorem fin3_cases {motive : Fin 3 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (c : Fin 3) : motive c := by
  by_cases h0v : c.val = 0
  · have hc : c = 0 := by
      apply Fin.ext
      simp [h0v]
    exact hc.symm ▸ h0
  · by_cases h1v : c.val = 1
    · have hc : c = 1 := by
        apply Fin.ext
        simp [h1v]
      exact hc.symm ▸ h1
    · have h2v : c.val = 2 := by
        have hlt : c.val < 3 := c.isLt
        omega
      have hc : c = 2 := by
        apply Fin.ext
        simp [h2v]
      exact hc.symm ▸ h2

/-- Case split on `Fin 4` from its value. -/
theorem fin4_cases {motive : Fin 4 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3)
    (i : Fin 4) : motive i := by
  by_cases h0v : i.val = 0
  · have hi : i = 0 := by
      apply Fin.ext
      simp [h0v]
    exact hi.symm ▸ h0
  · by_cases h1v : i.val = 1
    · have hi : i = 1 := by
        apply Fin.ext
        simp [h1v]
      exact hi.symm ▸ h1
    · by_cases h2v : i.val = 2
      · have hi : i = 2 := by
          apply Fin.ext
          simp [h2v]
        exact hi.symm ▸ h2
      · have h3v : i.val = 3 := by
          have hlt : i.val < 4 := i.isLt
          omega
        have hi : i = ⟨3, by omega⟩ := by
          apply Fin.ext
          exact h3v
        exact hi.symm ▸ h3

/-- A community label meets exactly one of the three indicators. -/
theorem ind_sum_label (c : Fin 3) :
    (if c = 0 then 1 else 0) + (if c = 1 then 1 else 0) +     (if c = 2 then 1 else 0) = 1 := by
  apply fin3_cases (c := c) <;> decide

/-- Each vertex contributes one to the sum of the three community counts. -/
theorem ind_sum (x : Fin 4 → Fin 3) (i : Fin 4) :
    ind x i 0 + ind x i 1 + ind x i 2 = 1 := by
  simpa [ind] using ind_sum_label (x i)

/-- The three community counts on four vertices add to four. -/
theorem count_sum (x : Fin 4 → Fin 3) :
    count x 0 + count x 1 + count x 2 = 4 := by
  simp only [count]
  have h0 := ind_sum x 0
  have h1 := ind_sum x 1
  have h2 := ind_sum x 2
  have h3 := ind_sum x 3
  omega

/-- Every count is at most four. -/
theorem count_le (x : Fin 4 → Fin 3) (c : Fin 3) : count x c ≤ 4 := by
  have hs := count_sum x
  apply fin3_cases (c := c) <;> omega

/-- Numerator attached to an ordered triple of counts. -/
def numOf (a b c : Nat) : Int :=
  powM2 a + powM2 b + powM2 c

/-- Counts are a permutation of `(3, 1, 0)`. -/
def Is310 (a b c : Nat) : Prop :=
  (a = 3 ∧ b = 1 ∧ c = 0) ∨ (a = 3 ∧ b = 0 ∧ c = 1) ∨
  (a = 1 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 1) ∨
  (a = 1 ∧ b = 0 ∧ c = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 3)

/-- Every ordered triple of counts adding to four has one of four numerators. -/
theorem nat_le4 (n : Nat) (h : n ≤ 4) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  omega

set_option maxHeartbeats 1000000 in
/-- Finite certificate for every count triple that can occur on four vertices. -/
theorem numOf_certificate (a b c : Nat) (hs : a + b + c = 4)
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    (numOf a b c = 18 ∨ numOf a b c = 9 ∨ numOf a b c = 0 ∨ numOf a b c = -9) ∧
    (numOf a b c = 18 ↔ a = 4 ∨ b = 4 ∨ c = 4) ∧
    (numOf a b c = -9 ↔ Is310 a b c) ∧
    (numOf a b c ≠ 18 → numOf a b c ≤ 9) ∧
    (numOf a b c ≠ -9 → 0 ≤ numOf a b c) := by
  rcases nat_le4 a ha with ha | ha | ha | ha | ha
  <;> rcases nat_le4 b hb with hb | hb | hb | hb | hb
  <;> rcases nat_le4 c hc with hc | hc | hc | hc | hc
  <;> subst ha
  <;> subst hb
  <;> subst hc
  <;> first
    | omega
    | (refine ⟨?_, ?_, ?_, ?_, ?_⟩
       · first
           | exact Or.inl (by decide)
           | exact Or.inr (Or.inl (by decide))
           | exact Or.inr (Or.inr (Or.inl (by decide)))
           | exact Or.inr (Or.inr (Or.inr (by decide)))
       · constructor
         · intro h
           first
             | exact Or.inl rfl
             | exact Or.inr (Or.inl rfl)
             | exact Or.inr (Or.inr rfl)
             | exact absurd h (by decide)
         · intro h
           rcases h with h | h | h <;> first | omega | decide
       · constructor
         · intro h
           first
             | exact Or.inl ⟨rfl, rfl, rfl⟩
             | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
             | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
             | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
             | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
             | exact absurd h (by decide)
         · intro h
           rcases h with h | h | h | h | h | h <;> first | omega | decide
       · intro h
         first | decide | exact absurd h (by decide)
       · intro h
         first | decide | exact absurd h (by decide))

/-- `fNum` is the numerator of the three community counts. -/
theorem fNum_eq_numOf (x : Fin 4 → Fin 3) :
    fNum x = numOf (count x 0) (count x 1) (count x 2) := by
  rfl

/-- The interaction numerator of every labeling is `18`, `9`, `0`, or `-9`. -/
theorem fNum_mem (x : Fin 4 → Fin 3) :
    fNum x = 18 ∨ fNum x = 9 ∨ fNum x = 0 ∨ fNum x = -9 := by
  have h := numOf_certificate (count x 0) (count x 1) (count x 2)
    (count_sum x) (count_le x 0) (count_le x 1) (count_le x 2)
  simpa [fNum_eq_numOf] using h.1

/-- A constant labeling has numerator `18`. -/
theorem fNum_const (c : Fin 3) : fNum (fun _ : Fin 4 => c) = 18 := by
  apply fin3_cases (c := c) <;> decide

/-- Each indicator is zero or one. -/
theorem ind_bin (x : Fin 4 → Fin 3) (i : Fin 4) (c : Fin 3) :
    ind x i c = 0 ∨ ind x i c = 1 := by
  unfold ind
  split <;> simp

/-- Four bits adding to four are all equal to one. -/
theorem four_ones (a b c d : Nat)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (hs : a + b + c + d = 4) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  omega

/-- A community of count four occupies every vertex. -/
theorem count_four_all (x : Fin 4 → Fin 3) (c : Fin 3) (h : count x c = 4) :
    ∀ i : Fin 4, x i = c := by
  have hall := four_ones (ind x 0 c) (ind x 1 c) (ind x 2 c) (ind x 3 c)
    (ind_bin x 0 c) (ind_bin x 1 c) (ind_bin x 2 c) (ind_bin x 3 c)
    (by simpa [count] using h)
  intro i
  have hi : ind x i c = 1 := by
    apply fin4_cases (i := i)
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2
  unfold ind at hi
  split at hi
  · assumption
  · omega

/-- Equal labels are exactly the functions constant on all four vertices. -/
theorem sameLabel_const (x : Fin 4 → Fin 3) (h : sameLabel x) :
    x = fun _ : Fin 4 => x 0 := by
  funext i
  apply fin4_cases (i := i)
  · rfl
  · exact h.1.symm
  · exact (h.1.trans h.2.1).symm
  · exact (h.1.trans (h.2.1.trans h.2.2)).symm

/-- A constant function has equal coordinates. -/
theorem const_sameLabel (c : Fin 3) : sameLabel (fun _ : Fin 4 => c) := by
  simp [sameLabel]

/-- The three constant labelings are exactly the equal-label functions. -/
theorem sameLabel_iff_constants (x : Fin 4 → Fin 3) :
    sameLabel x ↔
      x = (fun _ : Fin 4 => 0) ∨ x = (fun _ : Fin 4 => 1) ∨ x = (fun _ : Fin 4 => 2) := by
  constructor
  · intro h
    have hx := sameLabel_const x h
    have htri : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by
      apply fin3_cases (motive := fun c => c = 0 ∨ c = 1 ∨ c = 2) (c := x 0)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases htri with h0 | h0 | h0
    · left
      rw [hx]
      funext _
      exact h0
    · right
      left
      rw [hx]
      funext _
      exact h0
    · right
      right
      rw [hx]
      funext _
      exact h0
  · intro h
    rcases h with h | h | h
    · simp [sameLabel, h]
    · simp [sameLabel, h]
    · simp [sameLabel, h]

/-- Numerator `18` if and only if the labeling is constant. -/
theorem fNum_eq_18_iff_sameLabel (x : Fin 4 → Fin 3) :
    fNum x = 18 ↔ sameLabel x := by
  constructor
  · intro h
    have spec := numOf_certificate (count x 0) (count x 1) (count x 2)
      (count_sum x) (count_le x 0) (count_le x 1) (count_le x 2)
    have hcount : count x 0 = 4 ∨ count x 1 = 4 ∨ count x 2 = 4 := by
      have hv : numOf (count x 0) (count x 1) (count x 2) = 18 := by
        simpa [fNum_eq_numOf] using h
      exact spec.2.1.mp hv
    rcases hcount with hc | hc | hc
    · have hall := count_four_all x 0 hc
      exact ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm,
        (hall 2).trans (hall 3).symm⟩
    · have hall := count_four_all x 1 hc
      exact ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm,
        (hall 2).trans (hall 3).symm⟩
    · have hall := count_four_all x 2 hc
      exact ⟨(hall 0).trans (hall 1).symm, (hall 1).trans (hall 2).symm,
        (hall 2).trans (hall 3).symm⟩
  · intro h
    have hx := sameLabel_const x h
    rw [hx]
    exact fNum_const (x 0)

/-- A non-constant labeling has numerator at most `9`. -/
theorem fNum_gap_below_18 (x : Fin 4 → Fin 3) (h : fNum x ≠ 18) : fNum x ≤ 9 := by
  have spec := numOf_certificate (count x 0) (count x 1) (count x 2)
    (count_sum x) (count_le x 0) (count_le x 1) (count_le x 2)
  have hv : numOf (count x 0) (count x 1) (count x 2) ≠ 18 := by
    simpa [fNum_eq_numOf] using h
  have hle := spec.2.2.2.1 hv
  simpa [fNum_eq_numOf] using hle

/-- Numerator `-9` if and only if the counts are a permutation of `(3, 1, 0)`. -/
theorem fNum_eq_neg9_iff (x : Fin 4 → Fin 3) :
    fNum x = -9 ↔ Is310 (count x 0) (count x 1) (count x 2) := by
  have spec := numOf_certificate (count x 0) (count x 1) (count x 2)
    (count_sum x) (count_le x 0) (count_le x 1) (count_le x 2)
  constructor
  · intro h
    have hv : numOf (count x 0) (count x 1) (count x 2) = -9 := by
      simpa [fNum_eq_numOf] using h
    exact spec.2.2.1.mp hv
  · intro h
    have hv : numOf (count x 0) (count x 1) (count x 2) = -9 := spec.2.2.1.mpr h
    simpa [fNum_eq_numOf] using hv

/-- Any labeling outside the `(3, 1, 0)` class has numerator at least `0`. -/
theorem fNum_gap_above_neg9 (x : Fin 4 → Fin 3) (h : fNum x ≠ -9) : 0 ≤ fNum x := by
  have spec := numOf_certificate (count x 0) (count x 1) (count x 2)
    (count_sum x) (count_le x 0) (count_le x 1) (count_le x 2)
  have hv : numOf (count x 0) (count x 1) (count x 2) ≠ -9 := by
    simpa [fNum_eq_numOf] using h
  have hge := spec.2.2.2.2 hv
  simpa [fNum_eq_numOf] using hge

/-- Success condition for one observed edge: accept exactly the constant labelings. -/
theorem edge_success (x : Fin 4 → Fin 3) :
    (fNum x = 18 ↔ sameLabel x) ∧
    (fNum x ≠ 18 → fNum x ≤ 9) ∧
    (sameLabel x ↔
      x = (fun _ : Fin 4 => 0) ∨ x = (fun _ : Fin 4 => 1) ∨ x = (fun _ : Fin 4 => 2)) := by
  exact ⟨fNum_eq_18_iff_sameLabel x, fNum_gap_below_18 x, sameLabel_iff_constants x⟩

/-- Success condition for one observed non-edge: accept exactly type `(3, 1, 0)`. -/
theorem hole_success (x : Fin 4 → Fin 3) :
    (fNum x = -9 ↔ Is310 (count x 0) (count x 1) (count x 2)) ∧
    (fNum x ≠ -9 → 0 ≤ fNum x) := by
  exact ⟨fNum_eq_neg9_iff x, fNum_gap_above_neg9 x⟩

/-- The three constant labelings are edge maximizers. -/
theorem constants_are_edge_maximizers :
    fNum (fun _ : Fin 4 => (0 : Fin 3)) = 18 ∧
    fNum (fun _ : Fin 4 => (1 : Fin 3)) = 18 ∧
    fNum (fun _ : Fin 4 => (2 : Fin 3)) = 18 := by
  exact ⟨fNum_const 0, fNum_const 1, fNum_const 2⟩

/-- Transport one indicator across a label map with a prescribed fiber. -/
theorem ind_transport {σ : Fin 3 → Fin 3} {c d : Fin 3}
    (h : ∀ z : Fin 3, σ z = c ↔ z = d) (x : Fin 4 → Fin 3) (i : Fin 4) :
    ind (fun j => σ (x j)) i c = ind x i d := by
  unfold ind
  by_cases hz : x i = d
  · have hs : σ (x i) = c := (h (x i)).mpr hz
    rw [ite_eq_left hz, ite_eq_left hs]
  · have hs : σ (x i) ≠ c := by
      intro hc
      exact hz ((h (x i)).mp hc)
    rw [ite_eq_right hz, ite_eq_right hs]

/-- Community counts are pushed forward by a label map. -/
theorem count_transport {σ : Fin 3 → Fin 3} {c d : Fin 3}
    (h : ∀ z : Fin 3, σ z = c ↔ z = d) (x : Fin 4 → Fin 3) :
    count (fun j => σ (x j)) c = count x d := by
  simp only [count]
  rw [ind_transport h x 0, ind_transport h x 1, ind_transport h x 2, ind_transport h x 3]

def s01 (c : Fin 3) : Fin 3 :=
  if c = 0 then 1 else if c = 1 then 0 else 2

def s02 (c : Fin 3) : Fin 3 :=
  if c = 0 then 2 else if c = 2 then 0 else 1

def s12 (c : Fin 3) : Fin 3 :=
  if c = 1 then 2 else if c = 2 then 1 else 0

def cyc012 (c : Fin 3) : Fin 3 :=
  if c = 0 then 1 else if c = 1 then 2 else 0

def cyc021 (c : Fin 3) : Fin 3 :=
  if c = 0 then 2 else if c = 2 then 1 else 0

/-- `s01` sends `1` to `0` and nothing else there. -/
theorem s01_0 (z : Fin 3) : s01 z = 0 ↔ z = 1 := by
  apply fin3_cases (c := z) <;> decide

/-- `s01` sends `0` to `1` and nothing else there. -/
theorem s01_1 (z : Fin 3) : s01 z = 1 ↔ z = 0 := by
  apply fin3_cases (c := z) <;> decide

/-- `s01` fixes `2`. -/
theorem s01_2 (z : Fin 3) : s01 z = 2 ↔ z = 2 := by
  apply fin3_cases (c := z) <;> decide

/-- `s02` sends `2` to `0`. -/
theorem s02_0 (z : Fin 3) : s02 z = 0 ↔ z = 2 := by
  apply fin3_cases (c := z) <;> decide

/-- `s02` fixes `1`. -/
theorem s02_1 (z : Fin 3) : s02 z = 1 ↔ z = 1 := by
  apply fin3_cases (c := z) <;> decide

/-- `s02` sends `0` to `2`. -/
theorem s02_2 (z : Fin 3) : s02 z = 2 ↔ z = 0 := by
  apply fin3_cases (c := z) <;> decide

/-- `s12` fixes `0`. -/
theorem s12_0 (z : Fin 3) : s12 z = 0 ↔ z = 0 := by
  apply fin3_cases (c := z) <;> decide

/-- `s12` sends `2` to `1`. -/
theorem s12_1 (z : Fin 3) : s12 z = 1 ↔ z = 2 := by
  apply fin3_cases (c := z) <;> decide

/-- `s12` sends `1` to `2`. -/
theorem s12_2 (z : Fin 3) : s12 z = 2 ↔ z = 1 := by
  apply fin3_cases (c := z) <;> decide

/-- `cyc012` sends `2` to `0`. -/
theorem cyc012_0 (z : Fin 3) : cyc012 z = 0 ↔ z = 2 := by
  apply fin3_cases (c := z) <;> decide

/-- `cyc012` sends `0` to `1`. -/
theorem cyc012_1 (z : Fin 3) : cyc012 z = 1 ↔ z = 0 := by
  apply fin3_cases (c := z) <;> decide

/-- `cyc012` sends `1` to `2`. -/
theorem cyc012_2 (z : Fin 3) : cyc012 z = 2 ↔ z = 1 := by
  apply fin3_cases (c := z) <;> decide

/-- `cyc021` sends `1` to `0`. -/
theorem cyc021_0 (z : Fin 3) : cyc021 z = 0 ↔ z = 1 := by
  apply fin3_cases (c := z) <;> decide

/-- `cyc021` sends `2` to `1`. -/
theorem cyc021_1 (z : Fin 3) : cyc021 z = 1 ↔ z = 2 := by
  apply fin3_cases (c := z) <;> decide

/-- `cyc021` sends `0` to `2`. -/
theorem cyc021_2 (z : Fin 3) : cyc021 z = 2 ↔ z = 0 := by
  apply fin3_cases (c := z) <;> decide

/-- Swapping communities `0` and `1` preserves the interaction numerator. -/
theorem fNum_s01 (x : Fin 4 → Fin 3) :
    fNum (fun i => s01 (x i)) = fNum x := by
  have h0 := count_transport s01_0 x
  have h1 := count_transport s01_1 x
  have h2 := count_transport s01_2 x
  simp only [fNum, h0, h1, h2]
  ac_rfl

/-- Swapping communities `0` and `2` preserves the interaction numerator. -/
theorem fNum_s02 (x : Fin 4 → Fin 3) :
    fNum (fun i => s02 (x i)) = fNum x := by
  have h0 := count_transport s02_0 x
  have h1 := count_transport s02_1 x
  have h2 := count_transport s02_2 x
  simp only [fNum, h0, h1, h2]
  ac_rfl

/-- Swapping communities `1` and `2` preserves the interaction numerator. -/
theorem fNum_s12 (x : Fin 4 → Fin 3) :
    fNum (fun i => s12 (x i)) = fNum x := by
  have h0 := count_transport s12_0 x
  have h1 := count_transport s12_1 x
  have h2 := count_transport s12_2 x
  simp only [fNum, h0, h1, h2]
  ac_rfl

/-- The cycle `(0 1 2)` preserves the interaction numerator. -/
theorem fNum_cyc012 (x : Fin 4 → Fin 3) :
    fNum (fun i => cyc012 (x i)) = fNum x := by
  have h0 := count_transport cyc012_0 x
  have h1 := count_transport cyc012_1 x
  have h2 := count_transport cyc012_2 x
  simp only [fNum, h0, h1, h2]
  ac_rfl

/-- The cycle `(0 2 1)` preserves the interaction numerator. -/
theorem fNum_cyc021 (x : Fin 4 → Fin 3) :
    fNum (fun i => cyc021 (x i)) = fNum x := by
  have h0 := count_transport cyc021_0 x
  have h1 := count_transport cyc021_1 x
  have h2 := count_transport cyc021_2 x
  simp only [fNum, h0, h1, h2]
  ac_rfl

/-- Every permutation in `S_3` preserves the interaction numerator. -/
theorem fNum_label_symmetry (x : Fin 4 → Fin 3) :
    fNum x = fNum x ∧
    fNum (fun i => s01 (x i)) = fNum x ∧
    fNum (fun i => s02 (x i)) = fNum x ∧
    fNum (fun i => s12 (x i)) = fNum x ∧
    fNum (fun i => cyc012 (x i)) = fNum x ∧
    fNum (fun i => cyc021 (x i)) = fNum x := by
  exact ⟨rfl, fNum_s01 x, fNum_s02 x, fNum_s12 x, fNum_cyc012 x, fNum_cyc021 x⟩

/-- Two vertices in community `0` and two in community `1`, grouped as pairs. -/
def xA : Fin 4 → Fin 3 :=
  fun i => if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else 1

/-- The same two communities, grouped as the even and odd positions. -/
def xB : Fin 4 → Fin 3 :=
  fun i => if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 0 else 1

/-- A pointwise disagreement of labelings is a disagreement of functions. -/
theorem ne_of_point {f g : Fin 4 → Fin 3} {i : Fin 4} (h : f i ≠ g i) : f ≠ g := by
  intro eq
  exact h (congrFun eq i)

/-- The paired and alternating type-`(2, 2, 0)` labelings have the same numerator. -/
theorem tie_score : fNum xA = 9 ∧ fNum xB = 9 := by
  decide

/-- No `S_3` image of `xA` equals `xB`, so this likelihood tie is not a label permutation. -/
theorem tie_not_label_permutation :
    xA ≠ xB ∧
    (fun i => s01 (xA i)) ≠ xB ∧
    (fun i => s02 (xA i)) ≠ xB ∧
    (fun i => s12 (xA i)) ≠ xB ∧
    (fun i => cyc012 (xA i)) ≠ xB ∧
    (fun i => cyc021 (xA i)) ≠ xB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ne_of_point (i := 1) (by decide : xA 1 ≠ xB 1)
  · exact ne_of_point (i := 0) (by decide : s01 (xA 0) ≠ xB 0)
  · exact ne_of_point (i := 0) (by decide : s02 (xA 0) ≠ xB 0)
  · exact ne_of_point (i := 1) (by decide : s12 (xA 1) ≠ xB 1)
  · exact ne_of_point (i := 0) (by decide : cyc012 (xA 0) ≠ xB 0)
  · exact ne_of_point (i := 0) (by decide : cyc021 (xA 0) ≠ xB 0)

/-- Counts of every vertex except the last one. -/
def count3 (x : Fin 4 → Fin 3) (c : Fin 3) : Nat :=
  ind x 0 c + ind x 1 c + ind x 2 c

/-- Replace the label of the last vertex. -/
def withLast (x : Fin 4 → Fin 3) (c : Fin 3) : Fin 4 → Fin 3 :=
  fun i => if i = 3 then c else x i

/-- Power of `-2` on the first three vertices. -/
def p3 (x : Fin 4 → Fin 3) (d : Fin 3) : Int :=
  powM2 (count3 x d)

/-- Sum of those three powers. -/
def S3 (x : Fin 4 → Fin 3) : Int :=
  p3 x 0 + p3 x 1 + p3 x 2

/-- The recurrence `powM2 (t+1) = powM2 t * (-2)`. -/
theorem m2_succ (t : Nat) : powM2 (t + 1) = powM2 t * (-2) := by
  rfl

/-- Changing the last label adds one to exactly that community's first-three count. -/
theorem count_withLast (x : Fin 4 → Fin 3) (c d : Fin 3) :
    count (withLast x c) d = count3 x d + (if d = c then 1 else 0) := by
  have h0 : ind (withLast x c) 0 d = ind x 0 d := by
    unfold ind
    have hv : withLast x c 0 = x 0 := by
      unfold withLast
      rw [ite_eq_right (by decide : (0 : Fin 4) ≠ 3)]
    rw [hv]
  have h1 : ind (withLast x c) 1 d = ind x 1 d := by
    unfold ind
    have hv : withLast x c 1 = x 1 := by
      unfold withLast
      rw [ite_eq_right (by decide : (1 : Fin 4) ≠ 3)]
    rw [hv]
  have h2 : ind (withLast x c) 2 d = ind x 2 d := by
    unfold ind
    have hv : withLast x c 2 = x 2 := by
      unfold withLast
      rw [ite_eq_right (by decide : (2 : Fin 4) ≠ 3)]
    rw [hv]
  have h3 : ind (withLast x c) 3 d = if d = c then 1 else 0 := by
    unfold ind withLast
    rw [ite_eq_left rfl]
    by_cases hcd : c = d
    · simp [hcd]
    · have hdc : d ≠ c := fun h => hcd h.symm
      simp [hcd, hdc]
  simp only [count, count3, h0, h1, h2, h3]

/-- The last-vertex slice at community `0` is `S - 3 p_0`. -/
theorem fNum_withLast_0 (x : Fin 4 → Fin 3) :
    fNum (withLast x 0) = S3 x - 3 * p3 x 0 := by
  have h0 := count_withLast x 0 0
  have h1 := count_withLast x 0 1
  have h2 := count_withLast x 0 2
  simp only [fNum, h0, h1, h2, p3, S3, Nat.add_zero, m2_succ,
    (show (if True then (1 : Nat) else 0) = 1 from by decide),
    (show (if (1 : Fin 3) = 0 then (1 : Nat) else 0) = 0 from by decide),
    (show (if (2 : Fin 3) = 0 then (1 : Nat) else 0) = 0 from by decide)]
  omega

/-- The last-vertex slice at community `1` is `S - 3 p_1`. -/
theorem fNum_withLast_1 (x : Fin 4 → Fin 3) :
    fNum (withLast x 1) = S3 x - 3 * p3 x 1 := by
  have h0 := count_withLast x 1 0
  have h1 := count_withLast x 1 1
  have h2 := count_withLast x 1 2
  simp only [fNum, h0, h1, h2, p3, S3, Nat.add_zero, m2_succ,
    (show (if True then (1 : Nat) else 0) = 1 from by decide),
    (show (if (0 : Fin 3) = 1 then (1 : Nat) else 0) = 0 from by decide),
    (show (if (2 : Fin 3) = 1 then (1 : Nat) else 0) = 0 from by decide)]
  omega

/-- The last-vertex slice at community `2` is `S - 3 p_2`. -/
theorem fNum_withLast_2 (x : Fin 4 → Fin 3) :
    fNum (withLast x 2) = S3 x - 3 * p3 x 2 := by
  have h0 := count_withLast x 2 0
  have h1 := count_withLast x 2 1
  have h2 := count_withLast x 2 2
  simp only [fNum, h0, h1, h2, p3, S3, Nat.add_zero, m2_succ,
    (show (if True then (1 : Nat) else 0) = 1 from by decide),
    (show (if (0 : Fin 3) = 2 then (1 : Nat) else 0) = 0 from by decide),
    (show (if (1 : Fin 3) = 2 then (1 : Nat) else 0) = 0 from by decide)]
  omega

/-- Summing the interaction numerator over the last vertex cancels. -/
theorem partial_label_marginal (x : Fin 4 → Fin 3) :
    fNum (withLast x 0) + fNum (withLast x 1) + fNum (withLast x 2) = 0 := by
  rw [fNum_withLast_0 x, fNum_withLast_1 x, fNum_withLast_2 x]
  simp only [S3]
  omega

end QuantumMachineLearning.HypergraphSbmLabelRecovery
