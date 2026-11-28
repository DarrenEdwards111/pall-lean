import PallLean.SignedEqualityCrossings

/-!
# Splicing one step before acceptance on signed equality

At any fixed tape cut there are at most four pairs of head sides before and
after the last transition. On a collision, the two diagonal runs have the
same one-step crossing record. Both spliced checkpoints accept on the next
step. Correctness on the two mixed inputs then excludes either checkpoint
from the corresponding mixed run at every time with a step left on the clock.
-/

namespace SignedEqualityLateCheckpoint

open TuringMachine SignedCrossingSplice SignedEqualityCrossings SignedEqualityWire SignedEqualityTapeCut

variable {M : DTM} {k : ℕ}

/-- Configuration immediately before the first accepting step on a diagonal input. -/
noncomputable def penultimate (h : Correct M k) (x : Label k) : Cfg M (N k) :=
  run M (N k) (stop h x - 1) (initial M x x)

theorem step_penultimate (h : Correct M k) (x : Label k) :
    (step M (N k) (penultimate h x)).state = acceptState M := by
  have reached := (stop_spec h x).2
  have positive : stop h x ≠ 0 := by
    intro hz
    rw [hz, run_zero] at reached
    exact Nat.zero_ne_one (congrArg Fin.val reached)
  have t : stop h x - 1 + 1 = stop h x := by omega
  rwa [← t, run_succ_right] at reached

/-- In the final transition, the active tape half already supplies both
the control state and the scanned symbol. -/
theorem step_mix_accepts (h : Correct M k) (b : ℕ) {x y : Label k}
    (same : left b (penultimate h x) = left b (penultimate h y)) :
    (step M (N k) (mix b (penultimate h x) (penultimate h y))).state = acceptState M := by
  cases sx : left b (penultimate h x) with
  | false =>
    have sy : left b (penultimate h y) = false := same.symm.trans sx
    have pos := of_decide_eq_false sy
    simpa [step, mix, sx, pos] using step_penultimate h y
  | true =>
    have pos := of_decide_eq_true sx
    simpa [step, mix, sx, pos] using step_penultimate h x

/-- An off-diagonal input cannot reach this spliced checkpoint before its deadline. -/
theorem mix_unreachable (h : Correct M k) (b : ℕ) {x y : Label k} (hne : x ≠ y)
    (same : left b (penultimate h x) = left b (penultimate h y))
    (t : ℕ) (room : t < timeSteps M (N k)) :
    run M (N k) t (initial M x y) ≠ mix b (penultimate h x) (penultimate h y) := by
  intro reached
  apply hne ((h x y).1 ⟨t + 1, room, ?_⟩)
  rw [run_succ_right, reached]
  exact step_mix_accepts h b same

/-- For at least three label bits, the colliding pair can be chosen to have
identical last-step crossing words as well as equal starting head sides.
Both hybrid tapes are unreachable from the corresponding valid mixed input
with a transition left. The two first-acceptance times may differ. -/
theorem exists_same_last_record_unreachable (h : Correct M k) (hk : 3 ≤ k) (b : ℕ) :
    ∃ x y : Label k, x ≠ y ∧
      left b (penultimate h x) = left b (penultimate h y) ∧
      record b 1 (penultimate h x) = record b 1 (penultimate h y) ∧
      ∀ t < timeSteps M (N k),
        run M (N k) t (initial M x y) ≠ mix b (penultimate h x) (penultimate h y) ∧
        run M (N k) t (initial M y x) ≠ mix b (penultimate h y) (penultimate h x) := by
  let sides (x : Label k) := (left b (penultimate h x), left b (step M (N k) (penultimate h x)))
  have many : 4 < 2 ^ k :=
    lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨x, y, hne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt sides (by
    simpa [Label] using many)
  have startSide := congrArg Prod.fst eq
  have endSide := congrArg Prod.snd eq
  change left b (penultimate h x) = left b (penultimate h y) at startSide
  change left b (step M (N k) (penultimate h x)) =
    left b (step M (N k) (penultimate h y)) at endSide
  refine ⟨x, y, hne, startSide, ?_, fun t ht =>
    ⟨mix_unreachable h b hne startSide t ht, mix_unreachable h b hne.symm startSide.symm t ht⟩⟩
  simp only [record, startSide, endSide, step_penultimate]

end SignedEqualityLateCheckpoint

#print axioms SignedEqualityLateCheckpoint.exists_same_last_record_unreachable
