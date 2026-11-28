import PallLean.SignedCrossingCount

/-!
# Saved information and returns on a deterministic tape

Two checkpoints may have different elapsed times and differ in every tape cell
outside a designated region. While the head reads only inside that region,
equality of the saved state, head, and regional contents determines the
continuation, including all writes.
-/

namespace SignedReturnOrCache

open TuringMachine SignedCrossingSplice

variable {M : DTM} {n : ℕ}

/-- Agreement on the machine's control and all tape cells in a region. -/
structure AgreeOn (R : Fin (tapeSize M n) → Prop) (a b : Cfg M n) : Prop where
  state : a.state = b.state
  head : a.headPos = b.headPos
  tape : ∀ p, R p → a.tape p = b.tape p

private theorem step_agree {R : Fin (tapeSize M n) → Prop} {a b : Cfg M n}
    (eq : AgreeOn R a b) (atHead : R a.headPos) :
    AgreeOn R (step M n a) (step M n b) := by
  obtain ⟨sa, ha, ta⟩ := a
  obtain ⟨sb, hb, tb⟩ := b
  obtain ⟨s, h, values⟩ := eq
  change sa = sb at s
  change ha = hb at h
  subst sb
  subst hb
  change ∀ p, R p → ta p = tb p at values
  have scanned := values ha atHead
  constructor
  · simp [step, scanned]
  · simp [step, scanned]
  · intro p hp
    by_cases hit : p = ha
    · subst p
      simp [step, scanned]
    · simp [step, hit, Function.update_of_ne, values p hp]

/-- Only the first run's scanned cells must lie in the region. The second
run follows it there for the entire prefix, including its final move. -/
theorem replay {R : Fin (tapeSize M n) → Prop} {a b : Cfg M n}
    (t : ℕ) (eq : AgreeOn R a b) (inside : ∀ j < t, R (run M n j a).headPos) :
    AgreeOn R (run M n t a) (run M n t b) := by
  induction t generalizing a b with
  | zero => exact eq
  | succ t ih =>
    apply ih (step_agree eq (inside 0 (Nat.zero_lt_succ _)))
    intro j hj
    exact inside (j + 1) (by omega)

/-- A false input reaching the same regional view earlier would be able to
replay any accepting continuation confined to the region before the deadline. -/
theorem must_visit_before_accept {R : Fin (tapeSize M n) → Prop} {a b : Cfg M n}
    {pa pb s T : ℕ} {q : Fin M.numStates}
    (eq : AgreeOn R (run M n pa a) (run M n pb b)) (earlier : pb ≤ pa)
    (budget : pa + s ≤ T) (accept : (run M n (pa + s) a).state = q)
    (reject : ∀ t ≤ T, (run M n t b).state ≠ q) :
    ∃ j < s, ¬R (run M n (pa + j) a).headPos := by
  by_contra! stays
  have eq' := replay s eq (fun j hj => by
    simpa only [run_append] using stays j hj)
  apply reject (pb + s) (by omega)
  rw [run_append pa s] at accept
  rw [run_append pb s, ← eq'.state, accept]

/-- What two physical runs observe on their first read of a cell whose
contents differ between their starting configurations. -/
structure DistinguishingRead (a b : Cfg M n) (j : ℕ) (p : Fin (tapeSize M n)) : Prop where
  headA : (run M n j a).headPos = p
  headB : (run M n j b).headPos = p
  state : (run M n j a).state = (run M n j b).state
  initial_ne : a.tape p ≠ b.tape p
  unreadA : ∀ u < j, (run M n u a).headPos ≠ p
  unreadB : ∀ u < j, (run M n u b).headPos ≠ p
  valueA : (run M n j a).tape p = a.tape p
  valueB : (run M n j b).tape p = b.tape p
  scanned_ne : (run M n j a).tape p ≠ (run M n j b).tape p
  prior : ∀ u < j, (run M n u a).state = (run M n u b).state ∧
    (run M n u a).headPos = (run M n u b).headPos ∧
    (run M n u a).tape (run M n u a).headPos = (run M n u b).tape (run M n u b).headPos

private theorem unread_value (c : Cfg M n) (j : ℕ) (p : Fin (tapeSize M n))
    (unread : ∀ u < j, (run M n u c).headPos ≠ p) :
    (run M n j c).tape p = c.tape p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have elsewhere := (unread j (Nat.lt_succ_self _)).symm
    rw [run_succ_right]
    change Function.update _ _ _ p = _
    rw [Function.update_of_ne elsewhere]
    exact ih (fun u hu => unread u (by omega))

/-- Before acceptance the two heads scan a specific cell where the earlier
checkpoint values differ. Both runs have the same control up to that read,
and neither has overwritten the distinguishing cell since its checkpoint. -/
theorem must_read_different_cell {R : Fin (tapeSize M n) → Prop} {a b : Cfg M n}
    {pa pb s T : ℕ} {q : Fin M.numStates}
    (eq : AgreeOn R (run M n pa a) (run M n pb b)) (earlier : pb ≤ pa)
    (budget : pa + s ≤ T) (accept : (run M n (pa + s) a).state = q)
    (reject : ∀ t ≤ T, (run M n t b).state ≠ q) :
    ∃ j < s, ∃ p, ¬ R p ∧ DistinguishingRead (run M n pa a) (run M n pb b) j p := by
  classical
  let A := run M n pa a
  let B := run M n pb b
  let shared := fun p => A.tape p = B.tape p
  have same : AgreeOn shared A B := ⟨eq.state, eq.head, fun _ h => h⟩
  have difference : ∃ j, j < s ∧ ¬shared (run M n j A).headPos := by
    simpa only [run_append, A] using must_visit_before_accept same earlier budget accept reject
  let j := Nat.find difference
  have first := Nat.find_spec difference
  change j < s ∧ ¬shared (run M n j A).headPos at first
  let p := (run M n j A).headPos
  have prior (u : ℕ) (h : u < j) : shared (run M n u A).headPos := by
    by_contra ne
    exact Nat.find_min difference h ⟨h.trans first.1, ne⟩
  have matched (u : ℕ) (hu : u ≤ j) := replay u same (fun v hv => prior v (hv.trans_le hu))
  have stop := matched j (Nat.le_refl _)
  have unreadA (u : ℕ) (hu : u < j) : (run M n u A).headPos ≠ p := by
    intro atP
    exact first.2 (atP ▸ prior u hu : shared p)
  have unreadB (u : ℕ) (hu : u < j) : (run M n u B).headPos ≠ p := by
    rw [← (matched u hu.le).head]
    exact unreadA u hu
  have valueA := unread_value A j p unreadA
  have valueB := unread_value B j p unreadB
  refine ⟨j, first.1, p, fun inside => first.2 (eq.tape p inside), rfl, stop.head.symm,
    stop.state, first.2, unreadA, unreadB, valueA, valueB, ?_, ?_⟩
  · change (run M n j A).tape p ≠ (run M n j B).tape p
    rw [valueA, valueB]
    exact first.2
  · intro u hu
    have now := matched u hu.le
    exact ⟨now.state, now.head,
      (now.tape _ (prior u hu)).trans (congrArg (run M n u B).tape now.head)⟩

/-- A one-tape head can reach a cell at most t places to the left of its start in t steps. -/
theorem head_left_displacement (c : Cfg M n) (t : ℕ) :
    c.headPos.val ≤ (run M n t c).headPos.val + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [run_succ_right]
    have := (step_head_bounds (run M n t c)).2
    omega

section Address

variable {m T : ℕ} {V : Type*} [Fintype V]

private abbrev Label (m : ℕ) := Fin m → Bool

/-- At most one label per saved view can answer *every* address without
reading outside the region. The earlier of two equal views can simulate the
later one's local accepting continuation with its own remaining clock. -/
theorem local_family_card_le
    (start : (Fin m → Bool) → Fin m → Bool → Cfg M n)
    (atTime : (Fin m → Bool) → ℕ) (view : (Fin m → Bool) → V)
    (R : Fin (tapeSize M n) → Prop) (q : Fin M.numStates)
    (same : ∀ x y i b, view x = view y →
      AgreeOn R (run M n (atTime x) (start x i b)) (run M n (atTime y) (start y i b)))
    (sound : ∀ x i b t, t ≤ T → (run M n t (start x i b)).state = q → x i = b)
    (family : Finset (Fin m → Bool))
    (localYes : ∀ y ∈ family, ∀ i, ∃ s, atTime y + s ≤ T ∧
      (run M n (atTime y + s) (start y i (y i))).state = q ∧
      ∀ j < s, R (run M n (atTime y + j) (start y i (y i))).headPos) :
    family.card ≤ Fintype.card V := by
  classical
  let key (x : family) := view x.val
  have compare (x y : Label m) (hy : y ∈ family) (eq : view x = view y)
      (early : atTime x ≤ atTime y) : x = y := by
    funext i
    obtain ⟨s, budget, accept, inside⟩ := localYes y hy i
    have eq' := replay s (same y x i (y i) eq.symm) (fun j hj => by
      simpa only [run_append] using inside j hj)
    apply sound x i (y i) (atTime x + s) (by omega)
    rw [run_append (atTime y) s] at accept
    rw [run_append (atTime x) s, ← eq'.state, accept]
  have inj : Function.Injective key := by
    intro x y eq
    rcases le_total (atTime x) (atTime y) with h | h
    · exact Subtype.ext (compare x y y.property eq h)
    · exact Subtype.ext (compare y x x.property eq.symm h).symm
  simpa using Fintype.card_le_of_injective key inj

/-- If the saved view has fewer than 2^m values, some positive address
query must read an unrepresented cell before it can accept. The view
agreement premise compares checkpoints reached on the same physical query. -/
theorem address_return_of_small_cache
    (start : (Fin m → Bool) → Fin m → Bool → Cfg M n)
    (atTime : (Fin m → Bool) → ℕ) (view : (Fin m → Bool) → V)
    (R : Fin (tapeSize M n) → Prop) (q : Fin M.numStates)
    (same : ∀ x y i b, view x = view y →
      AgreeOn R (run M n (atTime x) (start x i b)) (run M n (atTime y) (start y i b)))
    (sound : ∀ x i b t, t ≤ T → (run M n t (start x i b)).state = q → x i = b)
    (small : Fintype.card V < 2 ^ m) :
    ∃ y i, ∀ s, atTime y + s ≤ T →
      (run M n (atTime y + s) (start y i (y i))).state = q →
      ∃ j < s, ¬ R (run M n (atTime y + j) (start y i (y i))).headPos := by
  classical
  by_contra! allLocal
  have total := local_family_card_le start atTime view R q same sound Finset.univ
    (fun y _ => allLocal y)
  simpa using (not_lt_of_ge total) (by simpa using small)

end Address

end SignedReturnOrCache

#print axioms SignedReturnOrCache.replay
#print axioms SignedReturnOrCache.must_read_different_cell
#print axioms SignedReturnOrCache.local_family_card_le
#print axioms SignedReturnOrCache.address_return_of_small_cache
