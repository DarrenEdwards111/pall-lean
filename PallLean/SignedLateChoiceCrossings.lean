import PallLean.SignedReturnOrCache

/-!
# First access to a late signed query

Fix one data table and vary the address and the polarity in the query block.
A correct machine must visit the query block before any in-clock acceptance.
At its first visit, the time, state, and contents of the entire data side are
independent of the query. Every cell on the query side still has its initial
contents. The machine may have made arbitrary writes on the data side.
-/

namespace SignedLateChoiceCrossings

open TuringMachine SignedCrossingSplice SignedReturnOrCache

/-- The common first-arrival event for all queries appended to one payload. -/
structure Arrival (M : DTM) (n k cut T : ℕ) (init : Fin k → Bool → Cfg M n) where
  time : ℕ
  within : time ≤ T
  before : ∀ i b t, t < time → (run M n t (init i b)).headPos.val < cut
  headAt : ∀ i b, (run M n time (init i b)).headPos.val = cut
  sameState : ∀ i b j d, (run M n time (init i b)).state = (run M n time (init j d)).state
  sameLeft : ∀ i b j d (p : Fin (tapeSize M n)), p.val < cut →
    (run M n time (init i b)).tape p = (run M n time (init j d)).tape p
  rightUnwritten : ∀ i b (p : Fin (tapeSize M n)), cut ≤ p.val →
    (run M n time (init i b)).tape p = (init i b).tape p
  acceptStrictlyAfter : ∀ i b t, t ≤ T → (run M n t (init i b)).state = acceptState M → time < t

theorem Arrival.acceptAfter {M : DTM} {n k cut T : ℕ} {init : Fin k → Bool → Cfg M n}
    (a : Arrival M n k cut T init) (i : Fin k) (b : Bool) (t : ℕ) (ht : t ≤ T)
    (accepts : (run M n t (init i b)).state = acceptState M) : a.time ≤ t :=
  (a.acceptStrictlyAfter i b t ht accepts).le

private theorem cell_untouched {M : DTM} {n : ℕ} (t : ℕ) (c : Cfg M n)
    (p : Fin (tapeSize M n)) (unread : ∀ j < t, p ≠ (run M n j c).headPos) :
    (run M n t c).tape p = c.tape p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ_right]
    calc
      (step M n (run M n t c)).tape p = (run M n t c).tape p := by
        simp [step, Function.update_of_ne (unread t (by omega))]
      _ = c.tape p := ih (fun j hj => unread j (by omega))

/-- First access for an arbitrary query family sharing the same data side. -/
structure QueryArrival {Q : Type*} (M : DTM) (n cut T : ℕ) (init : Q → Cfg M n) where
  time : ℕ
  within : time ≤ T
  before : ∀ i t, t < time → (run M n t (init i)).headPos.val < cut
  headAt : ∀ i, (run M n time (init i)).headPos.val = cut
  sameState : ∀ i j, (run M n time (init i)).state = (run M n time (init j)).state
  sameLeft : ∀ i j (p : Fin (tapeSize M n)), p.val < cut →
    (run M n time (init i)).tape p = (run M n time (init j)).tape p
  rightUnwritten : ∀ i (p : Fin (tapeSize M n)), cut ≤ p.val →
    (run M n time (init i)).tape p = (init i).tape p
  acceptStrictlyAfter : ∀ i t, t ≤ T → (run M n t (init i)).state = acceptState M → time < t

theorem QueryArrival.acceptAfter {Q : Type*} {M : DTM} {n cut T : ℕ} {init : Q → Cfg M n}
    (a : QueryArrival M n cut T init) (i : Q) (t : ℕ) (ht : t ≤ T)
    (accepts : (run M n t (init i)).state = acceptState M) : a.time ≤ t :=
  (a.acceptStrictlyAfter i t ht accepts).le

/-- One accepted and one rejected suffix force every suffix to share an
actual first visit to the split. Neither the saved tape nor the arrival time
is bounded before applying this lemma. -/
theorem query_arrival {Q : Type*} {M : DTM} {n cut T : ℕ} (init : Q → Cfg M n)
    (yes no : Q) (start : ∀ i, (init i).headPos.val < cut)
    (eqv : ∀ i j, AgreeOn (fun p => p.val < cut) (init i) (init j))
    (good : ∃ t ≤ T, (run M n t (init yes)).state = acceptState M)
    (bad : ¬ ∃ t ≤ T, (run M n t (init no)).state = acceptState M) :
    Nonempty (QueryArrival M n cut T init) := by
  classical
  let base := init yes
  have no_early (i : Q) (t : ℕ) (ht : t ≤ T)
      (seen : (run M n t (init i)).state = acceptState M)
      (stays : ∀ s < t, (run M n s (init i)).headPos.val < cut) : False := by
    have agree := replay t (eqv i no) stays
    exact bad ⟨t, ht, agree.state.symm.trans seen⟩
  obtain ⟨yesTime, clock, accepts⟩ := good
  have hit : ∃ t, t ≤ T ∧ cut ≤ (run M n t base).headPos.val := by
    by_contra! miss
    exact no_early yes yesTime clock accepts (fun s hs => miss s (by omega))
  let h := Nat.find hit
  have spec : h ≤ T ∧ cut ≤ (run M n h base).headPos.val := Nat.find_spec hit
  have pre (j : ℕ) (hj : j < h) : (run M n j base).headPos.val < cut := by
    by_contra! bad
    have : h ≤ j := Nat.find_min' hit ⟨by omega, bad⟩
    omega
  have atCut : (run M n h base).headPos.val = cut := by
    apply le_antisymm _ spec.2
    cases e : h with
    | zero => exact (start yes).le
    | succ t =>
      have last := pre t (by omega)
      rw [run_succ_right]
      exact (step_head_bounds _).1.trans (by omega)
  have eqRun (i : Q) (t : ℕ) (ht : t ≤ h) :
      AgreeOn (fun p => p.val < cut) (run M n t base) (run M n t (init i)) :=
    replay t (eqv yes i) (fun j hj => pre j (by omega))
  have early (i : Q) (t : ℕ) (ht : t < h) :
      (run M n t (init i)).headPos.val < cut := by
    rw [← (eqRun i t ht.le).head]
    exact pre t ht
  refine ⟨⟨h, spec.1, early, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    rw [← (eqRun i h (by rfl)).head]
    exact atCut
  · intro i j
    exact (eqRun i h (by rfl)).state.symm.trans (eqRun j h (by rfl)).state
  · intro i j p hp
    exact ((eqRun i h (by rfl)).tape p hp).symm.trans ((eqRun j h (by rfl)).tape p hp)
  · intro i p hp
    apply cell_untouched
    intro j hj same
    have before := early i j hj
    rw [← same] at before
    omega
  · intro i t ht accepts
    by_contra! soon
    exact no_early i t ht accepts (fun j hj => early i j (by omega))

/-- Opposite polarities provide the accepted and rejected queries. -/
theorem common_arrival {M : DTM} {n k cut T : ℕ} (x : Fin k → Bool)
    (init : Fin k → Bool → Cfg M n) (q : Fin k)
    (start : ∀ i b, (init i b).headPos.val < cut)
    (eqv : ∀ i b j d, AgreeOn (fun p => p.val < cut) (init i b) (init j d))
    (correct : ∀ i b, (∃ t ≤ T, (run M n t (init i b)).state = acceptState M) ↔ x i = b) :
    Nonempty (Arrival M n k cut T init) := by
  obtain ⟨a⟩ := query_arrival (fun u : Fin k × Bool => init u.1 u.2) (q, x q) (q, !(x q))
    (fun u => start u.1 u.2) (fun u v => eqv u.1 u.2 v.1 v.2) ((correct q (x q)).2 rfl)
    (fun h => by have wrong := (correct q (!(x q))).1 h; cases e : x q <;> simp [e] at wrong)
  exact ⟨⟨a.time, a.within, fun i b => a.before (i, b), fun i b => a.headAt (i, b),
    fun i b j d => a.sameState (i,b) (j,d), fun i b j d => a.sameLeft (i,b) (j,d),
    fun i b => a.rightUnwritten (i,b), fun i b => a.acceptStrictlyAfter (i,b)⟩⟩

end SignedLateChoiceCrossings

#print axioms SignedLateChoiceCrossings.common_arrival
