import PallLean.SignedReturnOrCache

/-!
# Replaying a continuation from the remote cells it actually scanned

Each distinct position below the cutoff is recorded with its value at the
checkpoint. Repeated visits and intervening writes require no extra entries.
-/

namespace SignedReadSetReplay

open TuringMachine SignedCrossingSplice SignedReturnOrCache

variable {M : DTM} {n cutoff duration : ℕ}

/-- Remote addresses read during the continuation, paired with their values
at its start. The transition at time j reads the head position at time j. -/
def readSet (cutoff duration : ℕ) (a : Cfg M n) : Finset (Fin cutoff × Bool) :=
  (Finset.range duration).biUnion fun j =>
    let p := (run M n j a).headPos
    if h : p.val < cutoff then {(⟨p.val, h⟩, a.tape p)} else ∅

theorem mem_readSet {a : Cfg M n} {i : Fin cutoff} {v : Bool} :
    (i, v) ∈ readSet cutoff duration a ↔ ∃ j < duration,
      (run M n j a).headPos.val = i.val ∧ a.tape (run M n j a).headPos = v := by
  simp only [readSet, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, member⟩
    split at member
    · have eq := Finset.mem_singleton.mp member
      exact ⟨j, hj, congrArg Fin.val (congrArg Prod.fst eq.symm), congrArg Prod.snd eq.symm⟩
    · simp at member
  · rintro ⟨j, hj, address, value⟩
    refine ⟨j, hj, ?_⟩
    split
    · exact Finset.mem_singleton.mpr (Prod.ext (Fin.ext address.symm) value.symm)
    · have := i.isLt
      omega

/-- Each entry refers to a uniquely determined physical cell on this tape. -/
theorem readSet_value {a : Cfg M n} {i : Fin cutoff} {v : Bool}
    (member : (i, v) ∈ readSet cutoff duration a) (cell : Fin (tapeSize M n))
    (address : cell.val = i.val) : a.tape cell = v := by
  obtain ⟨j, _, pos, value⟩ := mem_readSet.mp member
  exact (congrArg a.tape (Fin.ext (address.trans pos.symm))).trans value

theorem readSet_single_valued {a : Cfg M n} {i : Fin cutoff} {v w : Bool}
    (first : (i, v) ∈ readSet cutoff duration a) (second : (i, w) ∈ readSet cutoff duration a) :
    v = w := by
  obtain ⟨j, _, addr, value⟩ := mem_readSet.mp first
  exact value.symm.trans (readSet_value second (run M n j a).headPos addr)

/-- Counting entries counts distinct physical addresses. -/
theorem readSet_card_addresses (cutoff duration : ℕ) (a : Cfg M n) :
    ((readSet cutoff duration a).image Prod.fst).card = (readSet cutoff duration a).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨i, v⟩ hv ⟨j, w⟩ hw eq
  change i = j at eq
  subst j
  exact Prod.ext rfl (readSet_single_valued hv hw)

theorem readSet_card_le_time (cutoff duration : ℕ) (a : Cfg M n) :
    (readSet cutoff duration a).card ≤ duration := by
  unfold readSet
  calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range duration, 1 := Finset.sum_le_sum (fun j _ => by
      dsimp only
      split <;> simp)
    _ = _ := by simp

/-- A one-tape head travelling left must visit every intermediate position. -/
theorem visits_intermediate_cell (a : Cfg M n) {cell j : ℕ} (start : cell ≤ a.headPos.val)
    (finish : (run M n j a).headPos.val ≤ cell) :
    ∃ u ≤ j, (run M n u a).headPos.val = cell := by
  induction j with
  | zero =>
    exact ⟨0, le_rfl, Nat.le_antisymm finish start⟩
  | succ j ih =>
    by_cases past : (run M n j a).headPos.val ≤ cell
    · obtain ⟨u, hu, hit⟩ := ih past
      exact ⟨u, by omega, hit⟩
    · have unit := (step_head_bounds (run M n j a)).2
      rw [← run_succ_right] at unit
      exact ⟨j + 1, le_rfl, by omega⟩

/-- Visiting a cell strictly more than d places below the cutoff scans at
least d+1 distinct remote cells on this same run, regardless of rewrites. -/
theorem card_ge_of_deep_visit {a : Cfg M n} {cutoff d t j : ℕ}
    (start : cutoff ≤ a.headPos.val) (time : j < t)
    (deep : (run M n j a).headPos.val < cutoff - d) :
    d < (readSet cutoff t a).card := by
  let addresses := (readSet cutoff t a).image Prod.fst
  let target (i : Fin (d + 1)) : Fin cutoff := ⟨cutoff - (d + 1) + i.val, by
    have := i.isLt
    omega⟩
  have seen (i : Fin (d + 1)) : target i ∈ addresses := by
    have below : (run M n j a).headPos.val ≤ (target i).val := by
      dsimp [target]
      omega
    obtain ⟨u, hu, hit⟩ := visits_intermediate_cell a (le_trans (target i).isLt.le start) below
    exact Finset.mem_image.mpr ⟨(target i, a.tape (run M n u a).headPos),
      mem_readSet.mpr ⟨u, hu.trans_lt time, hit, rfl⟩, rfl⟩
  let index (i : Fin (d + 1)) : addresses := ⟨target i, seen i⟩
  have injective : Function.Injective index := by
    intro i k eq
    have h := congrArg (fun p : addresses => p.val.val) eq
    change cutoff - (d + 1) + i.val = cutoff - (d + 1) + k.val at h
    exact Fin.ext (Nat.add_left_cancel h)
  have bound := Fintype.card_le_of_injective index injective
  rw [Fintype.card_fin, Fintype.card_coe] at bound
  exact (readSet_card_addresses cutoff t a) ▸ bound

/-- Reproduce a suffix on the second tape using the first run's observed
remote addresses and the checkpoint values at those addresses. -/
theorem replay_of_consistent_reads {a b : Cfg M n} (duration : ℕ)
    (agree : AgreeOn (fun p => cutoff ≤ p.val) a b)
    (consistent : ∀ i v, (i, v) ∈ readSet cutoff duration a →
      ∀ cell : Fin (tapeSize M n), cell.val = i.val → b.tape cell = v) :
    (run M n duration a).state = (run M n duration b).state := by
  let shared := fun p => a.tape p = b.tape p
  have start : AgreeOn shared a b := ⟨agree.state, agree.head, fun _ h => h⟩
  apply (replay duration start ?_).state
  intro j hj
  let p := (run M n j a).headPos
  change a.tape p = b.tape p
  by_cases remote : p.val < cutoff
  · let i : Fin cutoff := ⟨p.val, remote⟩
    have member : (i, a.tape p) ∈ readSet cutoff duration a :=
      mem_readSet.mpr ⟨j, hj, rfl, rfl⟩
    exact (consistent i _ member p rfl).symm
  · exact agree.tape p (Nat.le_of_not_lt remote)

end SignedReadSetReplay

#print axioms SignedReadSetReplay.mem_readSet
#print axioms SignedReadSetReplay.card_ge_of_deep_visit
#print axioms SignedReadSetReplay.replay_of_consistent_reads
