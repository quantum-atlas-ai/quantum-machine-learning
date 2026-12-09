module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEContinuationMemory

/-!

# Stopping the real protocol at a public prefix

With the other private inputs fixed, replay their genuine messages up to the
specified cut. After the cut switch to the selected continuation, using the
same current transcript and the selected player's actual input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open scoped Classical

noncomputable section
@[expose] public section

namespace BlackboardProtocol

variable {L : ℕ} {X Message : Type} (π : BlackboardProtocol L X Message)

/-- Before the cut, respond with each fixed speaker's true protocol message. -/
def replayOtherUntil (fixed : Fin L → X) (cut : ℕ)
    (other : ℕ → ℕ → List Message → Message) (remaining time : ℕ) (board : List Message) : Message :=
  if time < cut then π.send time board (fixed (π.speaker time)) else other remaining time board

/-- Replacing the designated private input reproduces the true transcript up to the cut. -/
theorem replayOtherUntil_soloPrefix (player : Fin L) (fixed : Fin L → X) (x : X)
    (other : ℕ → ℕ → List Message → Message) (total cut time : ℕ) (ht : time ≤ cut) :
    π.soloPrefix player (π.replayOtherUntil fixed cut other) x total time =
      π.transcript (Function.update fixed player x) time := by
  induction time with
  | zero => rfl
  | succ n ih =>
    have hn : n < cut := by omega
    simp only [soloPrefix, transcript, ih hn.le, replayOtherUntil, hn, ite_true]
    by_cases hs : π.speaker n = player
    · simp only [hs, ite_true, Function.update_self]
    · simp only [hs, ite_false, Function.update_of_ne hs]

/-- Past the cut the supplied continuation governs every other message. -/
theorem replayOtherUntil_soloBoard_after (player : Fin L) (fixed : Fin L → X) (x : X)
    (other : ℕ → ℕ → List Message → Message) (r cut time : ℕ) (board : List Message)
    (ht : cut ≤ time) :
    π.soloBoard player (π.replayOtherUntil fixed cut other) x r time board =
      π.soloBoard player other x r time board := by
  induction r generalizing time board with
  | zero => rfl
  | succ r ih =>
    simp only [soloBoard, replayOtherUntil, ite_eq_right (not_lt_of_ge ht)]
    exact ih (time + 1) _ (by omega)

/-- Starting at time zero with fixed exterior inputs and then switching policy
is equivalent to starting the new continuation at the genuine cut transcript. -/
theorem replayOtherUntil_soloBoard (player : Fin L) (fixed : Fin L → X) (x : X)
    (other : ℕ → ℕ → List Message → Message) (total cut : ℕ) (hcut : cut ≤ total) :
    π.soloBoard player (π.replayOtherUntil fixed cut other) x total 0 [] =
      π.soloBoard player other x (total - cut) cut
        (π.transcript (Function.update fixed player x) cut) := by
  let policy := π.replayOtherUntil fixed cut other
  have hleft := π.soloBoard_soloPrefix player policy x total 0
  simp only [Nat.zero_add, soloPrefix] at hleft
  rw [hleft]
  have hright := π.soloBoard_soloPrefix player policy x (total - cut) cut
  rw [Nat.add_sub_of_le hcut] at hright
  rw [← hright, replayOtherUntil_soloPrefix π player fixed x other total cut cut le_rfl]
  exact π.replayOtherUntil_soloBoard_after player fixed x other (total - cut) cut cut _ le_rfl

end BlackboardProtocol
end
end
end QuantumMachineLearning.Papers.MassiveData26
