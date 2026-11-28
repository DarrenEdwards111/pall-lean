import PallLean.CookLevinDefs

/-!
# An accepting machine with the same canonical product

The transition skeleton reads only the next state on a false tape symbol.
The clone preserves each of those next states, writes true, and moves left.
At the initial tape boundary this makes the second read true on every input,
so that the true-symbol transition can send every computation to acceptance.
-/

namespace CookLevinAcceptingClone

open TuringMachine PaperFaithfulSeparation

/-- Preserve the false-symbol next states and send every true read to acceptance. -/
def clone (M : DTM) : DTM where
  numStates := M.numStates
  hStates := M.hStates
  transition q b := (if b then acceptState M else (M.transition q false).1, true, false)
  timeBound := M.timeBound
  hTimeBound := M.hTimeBound

@[simp] theorem numStates_clone (M : DTM) : (clone M).numStates = M.numStates := rfl
@[simp] theorem timeBound_clone (M : DTM) : (clone M).timeBound = M.timeBound := rfl

theorem two_steps_accept (M : DTM) (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool) :
    (run (clone M) n 2 (initialConfig (clone M) n hn x)).state = acceptState (clone M) := by
  simp [run, step, initialConfig, clone, acceptState]

theorem clone_accepts (M : DTM) (n : ℕ) (hn : 2 ≤ n) (x : Fin n → Bool) :
    accepts (clone M) n (by omega) x := by
  refine ⟨2, ?_, two_steps_accept M n (by omega) x⟩
  exact hn.trans ((Nat.pow_one n).symm.le.trans
    (Nat.pow_le_pow_right (by omega) M.hTimeBound))

/-- The sole possible exception over nonempty inputs is the one-bit word
`false`, on which the time budget permits only the original false-symbol step. -/
theorem clone_accepts_one_iff (M : DTM) (x : Fin 1 → Bool) :
    accepts (clone M) 1 (by decide) x ↔
      x 0 = true ∨ (M.transition (initialState M) false).1 = acceptState M := by
  have first : (run (clone M) 1 1 (initialConfig (clone M) 1 (by decide) x)).state =
      if x 0 then acceptState M else (M.transition (initialState M) false).1 := by
    simp [run, step, initialConfig, clone, initialState, acceptState]
  constructor
  · rintro ⟨t, ht, h⟩
    have ht' : t ≤ 1 := by simpa [timeSteps] using ht
    interval_cases t
    · have := congrArg Fin.val h
      simp [run, initialConfig, initialState, acceptState] at this
    · rw [first] at h
      by_cases hb : x 0 = true
      · exact Or.inl hb
      · exact Or.inr (by simpa [hb] using h)
  · intro hx
    refine ⟨1, by simp [timeSteps], ?_⟩
    rw [first]
    rcases hx with h | h <;> simp [h, acceptState, clone]

theorem compiledPoly_clone (M : DTM) (n : ℕ) (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n) :
    compiledPoly (cook_levin_compilation (clone M) n hn htb hns) =
      compiledPoly (cook_levin_compilation M n hn htb hns) := rfl

theorem partition_clone (M : DTM) (n : ℕ) (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n) :
    (cook_levin_compilation (clone M) n hn htb hns).partition =
      (cook_levin_compilation M n hn htb hns).partition := rfl

end CookLevinAcceptingClone

#print axioms CookLevinAcceptingClone.clone_accepts
#print axioms CookLevinAcceptingClone.compiledPoly_clone
