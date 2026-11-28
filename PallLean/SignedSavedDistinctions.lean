import PallLean.SignedSnapshotPrediction
import PallLean.SignedInputDistinctions
import PallLean.SignedEqualityDistinctReads

/-!
# Successive distinguishing reads of saved information on one SAT run

At the first arrival at the second equality block, the machine may have
rewritten the entire payload. Read the saved cells in order of distance
from the cut. For a suitable accepting input, many positions are the nearest
difference from a real earlier-arriving false alternative. Each such difference
forces a distinct first read on the *same* accepting continuation.
-/

namespace SignedSavedDistinctions

open TuringMachine SignedCrossingSplice SignedReturnOrCache SignedEqualityWire
open SignedEqualityCrossings SignedEqualityQueryArrival
open SignedEqualityTapeCut (cut initial)
open SignedInputDistinctions SignedReadSetReplay

variable {M : DTM} {k : ℕ}

noncomputable abbrev checkpointCfg (h : Correct M k) (hk : 0 < k) (x y : Label k) :=
  run M (N k) (first h hk x).time (initial M x y)

noncomputable abbrev remaining (h : Correct M k) (hk : 0 < k) (x : Label k) :=
  stop h x - (first h hk x).time

/-- Offset zero denotes the cell just left of the query block. -/
def savedCell (h : Correct M k) (hk : 0 < k) (x : Label k) (i : Fin (cut k)) :
    Fin (tapeSize M (N k)) :=
  ⟨cut k - (i.val + 1), by
    have ht := (checkpointCfg h hk x x).headPos.isLt
    have atCut : (checkpointCfg h hk x x).headPos.val = cut k := (first h hk x).headAt x
    omega⟩

private theorem view_bit (h : Correct M k) (hk : 0 < k) (x : Label k) (i : Fin (cut k)) :
    (view h hk (cut k) x).2 i = (checkpointCfg h hk x x).tape (savedCell h hk x i) := by
  have bound := (savedCell h hk x i).isLt
  change cut k - (i.val + 1) < _ at bound
  simp only [view, SignedLateChoiceView.bandView, dif_pos bound, savedCell]

private theorem full_injective (h : Correct M k) (hk : 0 < k) :
    Function.Injective (view h hk (cut k)) := by
  intro x z same
  apply SignedEqualityDistinctReads.reads_injective h hk (cut k)
  apply Prod.ext same
  apply Finset.ext
  rintro ⟨i, _⟩
  have impossible := i.isLt
  omega

/-- The alternative changes the correct answer for the same query y.
The first differing read occurs before first acceptance on the run for y. -/
structure SavedRead (h : Correct M k) (hk : 0 < k) (y : Label k) (i : Fin (cut k)) where
  other : Label k
  different : other ≠ y
  earlier : (first h hk other).time ≤ (first h hk y).time
  tick : Fin (remaining h hk y)
  read : DistinguishingRead (checkpointCfg h hk y y) (checkpointCfg h hk other y)
    tick.val (savedCell h hk y i)

private theorem force_read (h : Correct M k) (hk : 0 < k) (y z : Label k) (i : Fin (cut k))
    (stateEq : (view h hk (cut k) z).1 = (view h hk (cut k) y).1)
    (earlier : (first h hk z).time ≤ (first h hk y).time)
    (closer : ∀ j < i, (view h hk (cut k) z).2 j = (view h hk (cut k) y).2 j)
    (diff : (view h hk (cut k) z).2 i ≠ (view h hk (cut k) y).2 i) :
    Nonempty (SavedRead h hk y i) := by
  let p := savedCell h hk y i
  have pval : p.val = cut k - (i.val + 1) := rfl
  have ilt := i.isLt
  have label : z ≠ y := by rintro rfl; exact diff rfl
  have truncated : view h hk i.val z = view h hk i.val y := by
    apply Prod.ext
    · exact stateEq
    · funext j
      exact closer ⟨j.val, by omega⟩ j.isLt
  have same := view_agree h hk i.val y z y truncated.symm
  have bit : (checkpointCfg h hk y y).tape p ≠ (checkpointCfg h hk z y).tape p := by
    intro e
    apply diff
    rw [view_bit, view_bit]
    exact ((first h hk z).sameLeft z y p (by omega)).trans e.symm
  let py := (first h hk y).time
  let s := remaining h hk y
  obtain ⟨clock, accept⟩ := stop_spec h y
  have arrived := (first h hk y).acceptAfter y (stop h y) clock accept
  have finish : py + s = stop h y := by dsimp [py, s, remaining]; omega
  have reject (t) (ht : t ≤ timeSteps M (N k)) :
      (run M (N k) t (initial M z y)).state ≠ acceptState M :=
    fun wrong => label ((h z y).1 ⟨t, ht, wrong⟩)
  obtain ⟨t, early, q, _, scanned⟩ := must_read_different_cell (s := s) same earlier
    (by change py + s ≤ _; rwa [finish]) (by change (run M _ (py + s) _).state = _; rwa [finish]) reject
  have head : (checkpointCfg h hk y y).headPos.val = cut k := (first h hk y).headAt y
  have exactCell : q = p := first_read_at_barrier scanned (by change p.val ≤ (checkpointCfg h hk y y).headPos.val; omega)
    (fun c hc => same.tape c (by omega)) bit
  rw [exactCell] at scanned
  exact ⟨⟨z, label, earlier, ⟨t, early⟩, scanned⟩⟩

/-- The cardinality counts separate first divergences on one computation.
Each false alternative shares the query block and all closer saved values. -/
theorem many_saved_reads (h : Correct M k) (hk : 0 < k) (d : ℕ)
    (room : M.numStates * (cut k + 1) ^ d < 2 ^ k) :
    ∃ (y : Label k) (A : Finset (Fin (cut k))), d < A.card ∧
      ∀ i ∈ A, Nonempty (SavedRead h hk y i) := by
  obtain ⟨y, A, size, splits⟩ := SignedSnapshotPrediction.many_earlier_splits
    (fun x => (view h hk (cut k) x).1) (fun x => (view h hk (cut k) x).2)
    (fun x => (first h hk x).time) (full_injective h hk) (by simpa [Label] using room)
  refine ⟨y, A, size, ?_⟩
  intro i hi
  obtain ⟨z, stateEq, earlier, closer, diff⟩ := splits i hi
  exact force_read h hk y z i stateEq earlier closer diff

/-- Reaching the farther differing value costs additional actual transitions
from the nearer read, in spite of all writes performed before and between them. -/
theorem time_between_reads {h : Correct M k} {hk : 0 < k} {y : Label k} {i j : Fin (cut k)}
    (a : SavedRead h hk y i) (b : SavedRead h hk y j) (order : i < j) :
    a.tick.val + (j.val - i.val) ≤ b.tick.val := by
  let c := checkpointCfg h hk y y
  let p := savedCell h hk y i
  let q := savedCell h hk y j
  have head : c.headPos.val = cut k := (first h hk y).headAt y
  have atA : (run M (N k) a.tick.val c).headPos = p := a.read.headA
  have atB : (run M (N k) b.tick.val c).headPos = q := b.read.headA
  have pi : p.val = cut k - (i.val + 1) := rfl
  have pj : q.val = cut k - (j.val + 1) := rfl
  have bound := j.isLt
  change i.val < j.val at order
  obtain ⟨u, hu, visited⟩ := visits_intermediate_cell c (cell := p.val) (j := b.tick.val)
    (by omega) (by rw [atB]; omega)
  have le : a.tick.val ≤ b.tick.val := by
    by_contra! back
    exact a.read.unreadA u (by omega) (Fin.ext visited)
  have cost := head_left_displacement (run M _ a.tick.val c) (b.tick.val - a.tick.val)
  rw [← run_append a.tick.val (b.tick.val - a.tick.val) c, Nat.add_sub_of_le le, atA, atB] at cost
  omega

/-- After the transition that consumes any nearer distinguishing bit,
the farther false alternative still follows the true continuation until
its own differing read. Earlier writes on both tapes stay in place. -/
theorem still_required {h : Correct M k} {hk : 0 < k} {y : Label k} {i j : Fin (cut k)}
    (a : SavedRead h hk y i) (b : SavedRead h hk y j) (order : i < j) :
    DistinguishingRead
      (run M (N k) (a.tick.val + 1) (checkpointCfg h hk y y))
      (run M (N k) (a.tick.val + 1) (checkpointCfg h hk b.other y))
      (b.tick.val - (a.tick.val + 1)) (savedCell h hk y j) := by
  have duration := time_between_reads a b order
  change i.val < j.val at order
  exact resume_read b.read (by omega)

/-- An ordered list of separate distinctions from one actual accepting checkpoint. -/
structure OrderedReads (h : Correct M k) (hk : 0 < k) (y : Label k) (count : ℕ) where
  offset : Fin count ↪o Fin (cut k)
  event : ∀ i, SavedRead h hk y (offset i)

theorem ordered_reads (h : Correct M k) (hk : 0 < k) (d : ℕ)
    (room : M.numStates * (cut k + 1) ^ d < 2 ^ k) :
    ∃ y : Label k, Nonempty (OrderedReads h hk y (d+1)) := by
  obtain ⟨y, A, size, allReads⟩ := many_saved_reads h hk d room
  let offsets := (Fin.castLEOrderEmb (show d+1 ≤ A.card from size)).trans (A.orderEmbOfFin rfl)
  exact ⟨y, ⟨⟨offsets, fun i => (allReads _ (Finset.orderEmbOfFin_mem A rfl _)).some⟩⟩⟩

/-- After any earlier comparison has executed, every later one is still
certified against its own valid and reachable false input. -/
theorem OrderedReads.resume {h : Correct M k} {hk : 0 < k} {y : Label k} {count : ℕ}
    (chain : OrderedReads h hk y count) {i j : Fin count} (before : i < j) :
    let start := (chain.event i).tick.val + 1
    let later := chain.event j
    DistinguishingRead
      (run M (N k) start (checkpointCfg h hk y y))
      (run M (N k) start (checkpointCfg h hk later.other y))
      (later.tick.val - start) (savedCell h hk y (chain.offset j)) :=
  still_required (chain.event i) (chain.event j) (chain.offset.strictMono before)

/-- Every first divergence anchored at this query checkpoint must occur on
the payload side. This also applies to alternatives with overlapping changes
and arbitrary representations of the payload in their written tape cells. -/
private theorem changed_left (h : Correct M k) (hk : 0 < k) (y z : Label k)
    (p : Fin (tapeSize M (N k)))
    (diff : (checkpointCfg h hk y y).tape p ≠ (checkpointCfg h hk z y).tape p) :
    p.val < cut k := by
  by_contra! right
  apply diff
  rw [show (checkpointCfg h hk y y).tape p = (initial M y y).tape p from
        (first h hk y).rightUnwritten y p right,
      show (checkpointCfg h hk z y).tape p = (initial M z y).tape p from
        (first h hk z).rightUnwritten y p right]
  simpa only [if_neg (Nat.not_lt.mpr right)] using
    (SignedEqualityTapeCut.initial_tape_splice M z y p).symm

/-- A binary induction whose leaves each charge a distinct first-divergence
time from this same checkpoint needs at least one input-side workspace cell
per leaf. Restarting an existing comparison at a later time does not create
another first divergence for it. -/
theorem binary_leaf_ceiling (h : Correct M k) (hk : 0 < k) (y : Label k) (r : ℕ)
    (alternative : Fin (2^r) → Label k) (tick : Fin (2^r) → ℕ)
    (cell : Fin (2^r) → Fin (tapeSize M (N k))) (distinct : Function.Injective tick)
    (leaves : ∀ i, DistinguishingRead (checkpointCfg h hk y y)
      (checkpointCfg h hk (alternative i) y) (tick i) (cell i)) :
    2 ^ r ≤ cut k ∧ cut k < N k := by
  let address (i : Fin (2 ^ r)) : Fin (cut k) :=
    ⟨(cell i).val, changed_left h hk y (alternative i) (cell i) (leaves i).initial_ne⟩
  have unique : Function.Injective address := by
    intro i j eq
    apply distinct
    have sameIndex := congrArg (fun p : Fin (cut k) => p.val) eq
    have pc : cell i = cell j := Fin.ext sameIndex
    exact (same_time_iff_same_cell (leaves i) (leaves j)).2 pc
  exact ⟨by simpa using Fintype.card_le_of_injective _ unique, SignedEqualityTapeCut.cut_lt_length hk⟩

end SignedSavedDistinctions

#print axioms SignedSavedDistinctions.many_saved_reads
#print axioms SignedSavedDistinctions.time_between_reads
#print axioms SignedSavedDistinctions.ordered_reads
#print axioms SignedSavedDistinctions.binary_leaf_ceiling
