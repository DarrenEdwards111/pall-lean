import PallLean.SignedEqualityCrossings
import Mathlib.Combinatorics.Pigeonhole

/-!
# Residual crossings after an actual handshake

Stop each diagonal equality run as soon as its head has crossed the central
cut a prescribed number of times, or at first acceptance if that comes
earlier. The suspended configuration includes every tape write. Among runs
with the same crossing prefix, the remaining crossing words distinguish the
labels. The counting argument spends only the uncertainty left in that class.
-/

namespace SignedEqualityCheckpoint

open TuringMachine SignedCrossingSplice SignedCrossingCount
open SignedEqualityCrossings SignedEqualityTapeCut SignedEqualityWire

variable {M : DTM} {n k : ℕ}

/-- Elapsed steps through the requested crossing, capped at the supplied horizon. -/
def checkpointTime (b : ℕ) : ℕ → ℕ → Cfg M n → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | t + 1, r + 1, c =>
    let d := step M n c
    checkpointTime b t (if left b c = left b d then r+1 else r) d + 1

/-- The two intervals on this run record respectively the prefix and suffix of
its crossing word. The second interval starts with the actual head and tape. -/
theorem checkpoint_spec (b t r : ℕ) (c : Cfg M n) :
    let p := checkpointTime b t r c
    p ≤ t ∧ record b p c = (record b t c).take r ∧
      record b (t-p) (run M n p c) = (record b t c).drop r := by
  induction t generalizing r c with
  | zero => simp [checkpointTime, record]
  | succ t ih =>
    cases r with
    | zero => simp [checkpointTime, record]
    | succ r =>
      by_cases st : left b c = left b (step M n c)
      · simpa [checkpointTime, st, record, run, Nat.succ_eq_add_one] using
          ih (r+1) (step M n c)
      · simpa [checkpointTime, st, record, run, Nat.succ_eq_add_one] using
          ih r (step M n c)

/-- The checkpoint on the accepting diagonal run for this particular label. -/
noncomputable def cutTime (h : Correct M k) (r : ℕ) (x : Label k) : ℕ :=
  checkpointTime (cut k) (stop h x) r (initial M x x)

/-- The actual second-interval word with the machine resumed at its checkpoint. -/
noncomputable def residual (h : Correct M k) (r : ℕ) (x : Label k) : List (Fin M.numStates) :=
  record (cut k) (stop h x - cutTime h r x) (run M (N k) (cutTime h r x) (initial M x x))

theorem diagonal_checkpoint (h : Correct M k) (r : ℕ) (x : Label k) :
    cutTime h r x ≤ stop h x ∧
      record (cut k) (cutTime h r x) (initial M x x) = (history h (cut k) x).take r ∧
      residual h r x = (history h (cut k) x).drop r :=
  checkpoint_spec (cut k) (stop h x) r (initial M x x)

/-- A valid mixed input reaches exactly the mixed checkpoint, including the
tape contents last written on both sides. The source runs may pause at different times. -/
theorem reachable_checkpoint (h : Correct M k) (r : ℕ) {x y : Label k}
    (same : (history h (cut k) x).take r = (history h (cut k) y).take r) :
    run M (N k) (elapsed (cut k) (cutTime h r x) (cutTime h r y) (initial M x x) (initial M y y))
      (initial M x y) =
      mix (cut k) (run M (N k) (cutTime h r x) (initial M x x))
        (run M (N k) (cutTime h r y) (initial M y y)) := by
  have pre := (diagonal_checkpoint h r x).2.1.trans (same.trans (diagonal_checkpoint h r y).2.1.symm)
  rw [← mixed_initial (initial_tape_splice M x y)]
  exact (SignedCrossingSplice.checkpoint (cut k) _ _ (initial M x x) (initial M y y) rfl pre).1

/-- Of the two possible orders of a pair of equal-prefix splices, at least one
reaches its mixed checkpoint within the solver's original decision deadline. -/
theorem checkpoint_within_clock (h : Correct M k) (r : ℕ) {x y : Label k}
    (same : (history h (cut k) x).take r = (history h (cut k) y).take r) :
    let paused := fun z => run M (N k) (cutTime h r z) (initial M z z)
    let reachable := fun u v => ∃ t ≤ timeSteps M (N k),
      run M (N k) t (initial M u v) = mix (cut k) (paused u) (paused v)
    reachable x y ∨ reachable y x := by
  have parts := elapsed_swap (cut k) (cutTime h r x) (cutTime h r y) (initial M x x) (initial M y y)
  have boundX := (diagonal_checkpoint h r x).1.trans (stop_spec h x).1
  have boundY := (diagonal_checkpoint h r y).1.trans (stop_spec h y).1
  by_cases early : elapsed (cut k) (cutTime h r x) (cutTime h r y) (initial M x x) (initial M y y)
      ≤ timeSteps M (N k)
  · exact Or.inl ⟨_, early, reachable_checkpoint h r same⟩
  · exact Or.inr ⟨elapsed (cut k) (cutTime h r y) (cutTime h r x) (initial M y y) (initial M x x),
      by omega, reachable_checkpoint h r same.symm⟩

/-- If two labels exchange the same first states, their future words must
still distinguish them. No tape contents or elapsed times accompany those states. -/
theorem label_eq_of_same_residual (h : Correct M k) (r : ℕ) {x y : Label k}
    (pre : (history h (cut k) x).take r = (history h (cut k) y).take r)
    (post : residual h r x = residual h r y) : x = y := by
  apply history_injective h
  rw [(diagonal_checkpoint h r x).2.2, (diagonal_checkpoint h r y).2.2] at post
  simpa using congrArg₂ List.append pre post

/-- A family with a common previously exchanged state word pays new steps
after the checkpoint whenever its residual uncertainty exceeds the word budget. -/
theorem long_residual_in_fiber (h : Correct M k) (r j : ℕ)
    (family : Finset (Label k)) (w : List (Fin M.numStates))
    (common : ∀ x ∈ family, (history h (cut k) x).take r = w)
    (many : capacity M.numStates j < family.card) :
    ∃ x ∈ family, j < (residual h r x).length ∧ j < stop h x - cutTime h r x := by
  have inj : Function.Injective (fun x : family => residual h r x.val) := by
    intro x y same
    exact Subtype.ext (label_eq_of_same_residual h r
      ((common x.val x.property).trans (common y.val y.property).symm) same)
  obtain ⟨x, hx⟩ := exists_long_record _ inj (by simpa using many)
  refine ⟨x.val, x.property, hx, hx.trans_le ?_⟩
  simpa [residual] using sum_record_le {(cut k)} (stop h x.val - cutTime h r x.val)
    (run M (N k) (cutTime h r x.val) (initial M x.val x.val))

/-- There is an actual common prefix class large enough to force another long
crossing word. All members have completed the requested number of crossings.
The time before the checkpoint and the lower bound after it apply to the same run. -/
theorem shared_checkpoint (h : Correct M k) (r j : ℕ)
    (room : capacity M.numStates r * capacity M.numStates j < 2 ^ k) :
    ∃ (w : List (Fin M.numStates)) (family : Finset (Label k)),
      w.length = r ∧ capacity M.numStates j < family.card ∧
      (∀ x ∈ family, record (cut k) (cutTime h r x) (initial M x x) = w) ∧
      ∃ x ∈ family, r ≤ cutTime h r x ∧ j < (residual h r x).length ∧
        j < stop h x - cutTime h r x := by
  classical
  let pre := fun x : Label k => (history h (cut k) x).take r
  let prefixes := Finset.univ.image pre
  have bounded : ∀ w : prefixes, w.val.length ≤ r := by
    intro w
    obtain ⟨x, _, eq⟩ := Finset.mem_image.mp w.property
    rw [← eq]
    exact List.length_take_le ..
  have numPrefixes : prefixes.card ≤ capacity M.numStates r := by
    simpa using card_le_capacity (fun w : prefixes => w.val) Subtype.val_injective bounded
  have maps : ∀ x ∈ Finset.univ, pre x ∈ prefixes := fun x hx => Finset.mem_image_of_mem _ hx
  have total : prefixes.card * capacity M.numStates j < (Finset.univ : Finset (Label k)).card := by
    simpa [Label] using (Nat.mul_le_mul_right _ numPrefixes).trans_lt room
  obtain ⟨w, _, large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps total
  let family := Finset.univ.filter fun x : Label k => pre x = w
  have common (x) (hx : x ∈ family) : (history h (cut k) x).take r = w :=
    (Finset.mem_filter.mp hx).2
  obtain ⟨x, hx, long, later⟩ := long_residual_in_fiber h r j family w common large
  have parts := diagonal_checkpoint h r x
  have longWord : r < (history h (cut k) x).length := by
    rw [parts.2.2, List.length_drop] at long
    omega
  have full : w.length = r := by
    rw [← common x hx, List.length_take, Nat.min_eq_left longWord.le]
  have prefixPaid : r ≤ cutTime h r x := by
    have bound := sum_record_le {(cut k)} (cutTime h r x) (initial M x x)
    simpa only [Finset.sum_singleton, parts.2.1, common x hx, full] using bound
  exact ⟨w, family, full, large, fun y hy => (diagonal_checkpoint h r y).2.1.trans (common y hy),
    x, hx, prefixPaid, long, later⟩

/-- Each phase admits every fixed-length word at its budget. Concatenating
these choices gives a lower bound on the product of phase capacities. -/
theorem pow_sum_le_capacity_prod (q : ℕ) (budgets : List ℕ) :
    q ^ budgets.sum ≤ (budgets.map (capacity q)).prod := by
  induction budgets with
  | nil => simp
  | cons b bs ih =>
    have lastTerm : q ^ b ≤ capacity q b :=
      Finset.single_le_sum (f := fun i : Fin (b+1) => q ^ i.val)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ (Fin.last b))
    simpa [pow_add] using Nat.mul_le_mul lastTerm ih

/-- With k label bits, a product-of-capacities test can certify only phase
budgets whose sum is strictly below k. Actual accepting runs may still use more steps. -/
theorem phase_budgets_lt_label_bits {q k : ℕ} (states : 2 ≤ q) (budgets : List ℕ)
    (room : (budgets.map (capacity q)).prod < 2 ^ k) : budgets.sum < k := by
  have bound := (Nat.pow_le_pow_left states budgets.sum).trans
    (pow_sum_le_capacity_prod q budgets)
  by_contra! tooMany
  exact (bound.trans_lt room).not_ge (Nat.pow_le_pow_right (by decide) tooMany)

end SignedEqualityCheckpoint

#print axioms SignedEqualityCheckpoint.checkpoint_within_clock
#print axioms SignedEqualityCheckpoint.shared_checkpoint
#print axioms SignedEqualityCheckpoint.phase_budgets_lt_label_bits
