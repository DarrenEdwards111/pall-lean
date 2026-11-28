import PallLean.SignedReadSetReplay

/-!
# Distinct counterfactual observations on one accepting run

For each rejecting input of the same length, inspect the first scan of an
originally differing bit on the fixed accepting run. Until that scan, both
reachable configurations have identical control and share all writes. Pairwise
disjoint sets of changed bits therefore force distinct physical times and cells.
-/

namespace SignedInputDistinctions

open TuringMachine SignedCrossingSplice SignedReturnOrCache

variable {M : DTM} {n : ℕ}

/-- Common writes preserve every difference, and cannot create a new one. -/
structure AlignedAt (a b : Cfg M n) (u : ℕ) : Prop where
  state : (run M n u a).state = (run M n u b).state
  head : (run M n u a).headPos = (run M n u b).headPos
  equal : ∀ p, a.tape p = b.tape p → (run M n u a).tape p = (run M n u b).tape p
  untouched : ∀ p, a.tape p ≠ b.tape p →
    (run M n u a).tape p = a.tape p ∧ (run M n u b).tape p = b.tape p

/-- At every checkpoint up to the distinguishing read all common cells
agree, and all differing cells retain their initial bits on both runs. -/
theorem aligned_before_read {a b : Cfg M n} {j : ℕ} {p : Fin (tapeSize M n)}
    (r : DistinguishingRead a b j p) {u : ℕ} (hu : u ≤ j) : AlignedAt a b u := by
  have control (v : ℕ) (hv : v ≤ j) :
      (run M n v a).state = (run M n v b).state ∧
      (run M n v a).headPos = (run M n v b).headPos := by
    obtain before | last := lt_or_eq_of_le hv
    · exact ⟨(r.prior v before).1, (r.prior v before).2.1⟩
    · exact last ▸ ⟨r.state, r.headA.trans r.headB.symm⟩
  induction u with
  | zero => exact ⟨(control 0 (by omega)).1, (control 0 (by omega)).2,
      fun _ eq => eq, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ u ih =>
    let ca := run M n u a
    let cb := run M n u b
    have previous := ih (by omega)
    have sa : ca.state = cb.state := previous.state
    have ha : ca.headPos = cb.headPos := previous.head
    have symbol : ca.tape ca.headPos = cb.tape cb.headPos := (r.prior u (by omega)).2.2
    refine ⟨(control _ hu).1, (control _ hu).2, ?_, ?_⟩
    · intro cell eq
      rw [run_succ_right, run_succ_right]
      change (step M n ca).tape cell = (step M n cb).tape cell
      by_cases hit : cell = ca.headPos
      · have hr := hit.trans ha
        simp only [step, symbol, sa, Function.update_apply, if_pos hit, if_pos hr]
      · have hr : cell ≠ cb.headPos := fun e => hit (e.trans ha.symm)
        simpa [step, Function.update_of_ne, hit, hr] using previous.equal cell eq
    · intro cell neq
      obtain ⟨va, vb⟩ := previous.untouched cell neq
      have notHere : cell ≠ ca.headPos := by
        intro hit
        have same : ca.tape cell = cb.tape cell := by simpa [hit, ← ha] using symbol
        exact neq (va.symm.trans (same.trans vb))
      have notThere : cell ≠ cb.headPos := fun e => notHere (e.trans ha.symm)
      rw [run_succ_right, run_succ_right]
      change (step M n ca).tape cell = a.tape cell ∧ (step M n cb).tape cell = b.tape cell
      simpa [step, Function.update_of_ne, notHere, notThere] using And.intro va vb

/-- A read of an original input bit at a physical time strictly before acceptance. -/
structure Event (M : DTM) {n : ℕ} (hn : 0 < n) (yes no : Fin n → Bool) (t : ℕ) where
  tick : Fin t
  address : Fin n
  cell : Fin (tapeSize M n)
  atAddress : cell.val = address.val
  different : yes address ≠ no address
  read : DistinguishingRead (initialConfig M n hn yes) (initialConfig M n hn no) tick.val cell

theorem Event.aligned {hn : 0 < n} {yes no : Fin n → Bool} {t u : ℕ}
    (e : Event M hn yes no t) (hu : u ≤ e.tick.val) :
    AlignedAt (initialConfig M n hn yes) (initialConfig M n hn no) u :=
  aligned_before_read e.read hu

/-- Reanchor the same distinguishing observation in two actually reached
configurations. All writes made before the new checkpoint are retained. -/
theorem resume_read {a b : Cfg M n} {j u : ℕ} {p : Fin (tapeSize M n)}
    (r : DistinguishingRead a b j p) (hu : u ≤ j) :
    DistinguishingRead (run M n u a) (run M n u b) (j-u) p := by
  have span : u + (j-u) = j := by omega
  obtain ⟨oldA, oldB⟩ := (aligned_before_read r hu).untouched p r.initial_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← run_append, span] using r.headA
  · simpa only [← run_append, span] using r.headB
  · simpa only [← run_append, span] using r.state
  · simpa only [oldA, oldB] using r.initial_ne
  · intro v hv
    rw [← run_append]
    exact r.unreadA (u+v) (by omega)
  · intro v hv
    rw [← run_append]
    exact r.unreadB (u+v) (by omega)
  · simpa only [← run_append, span, oldA] using r.valueA
  · simpa only [← run_append, span, oldB] using r.valueB
  · simpa only [← run_append, span] using r.scanned_ne
  · intro v hv
    simp only [← run_append]
    exact r.prior (u+v) (by omega)

theorem Event.resume {hn : 0 < n} {yes no : Fin n → Bool} {t u : ℕ}
    (e : Event M hn yes no t) (hu : u ≤ e.tick.val) :
    DistinguishingRead (run M n u (initialConfig M n hn yes))
      (run M n u (initialConfig M n hn no)) (e.tick.val-u) e.cell :=
  resume_read e.read hu

/-- When the head starts on or above p and all larger cells agree, p must
be the first distinguishing read if its two starting bits differ. -/
theorem first_read_at_barrier {a b : Cfg M n} {j : ℕ} {p q : Fin (tapeSize M n)}
    (r : DistinguishingRead a b j q) (start : p.val ≤ a.headPos.val)
    (above : ∀ z : Fin (tapeSize M n), p.val < z.val → a.tape z = b.tape z)
    (different : a.tape p ≠ b.tape p) : q = p := by
  have le : q.val ≤ p.val := by
    by_contra! past
    exact r.initial_ne (above q past)
  by_contra ne
  have strict : q.val < p.val := lt_of_le_of_ne le (fun e => ne (Fin.ext e))
  obtain ⟨u, hu, atP⟩ := SignedReadSetReplay.visits_intermediate_cell a start
    (j := j) (by simpa only [r.headA] using le)
  have earlier : u < j := by
    by_contra! hp
    have eq : u = j := by omega
    rw [eq, r.headA] at atP
    omega
  have now := aligned_before_read r hu
  obtain ⟨va, vb⟩ := now.untouched p different
  have aa : (run M n u a).headPos = p := Fin.ext atP
  have bb := now.head.symm.trans aa
  have symbol := (r.prior u earlier).2.2
  rw [aa, bb, va, vb] at symbol
  exact different symbol

theorem event_exists (M : DTM) {n t : ℕ} (hn : 0 < n) (yes no : Fin n → Bool)
    (bound : t ≤ timeSteps M n)
    (accept : (run M n t (initialConfig M n hn yes)).state = acceptState M)
    (reject : ¬ accepts M n hn no) : Nonempty (Event M hn yes no t) := by
  let a := initialConfig M n hn yes
  let b := initialConfig M n hn no
  have start : AgreeOn (fun _ => False) a b := ⟨rfl, rfl, fun _ bad => False.elim bad⟩
  obtain ⟨j, hj, cell, _, first⟩ := must_read_different_cell
    (a := a) (b := b) (pa := 0) (pb := 0) (s := t) start (by omega)
    (by simpa using bound) (by simpa using accept) (fun v hv stopped => reject ⟨v, hv, stopped⟩)
  have changed : a.tape cell ≠ b.tape cell := first.initial_ne
  have range : cell.val < n := by
    by_contra outside
    exact changed (by simp [a, b, initialConfig, outside])
  exact ⟨⟨⟨j, hj⟩, ⟨cell.val, range⟩, cell, rfl,
    by simpa [a, b, initialConfig, range] using changed, first⟩⟩

/-- A single accepting execution physically distinguishes all rejecting
alternatives. Disjoint supports force injectivity both into its clock and
into the original encoded positions, regardless of its chosen scan order. -/
theorem independent_reads {I : Type*} (M : DTM) {n t : ℕ} (hn : 0 < n) (yes : Fin n → Bool)
    (alt : I → Fin n → Bool) (bound : t ≤ timeSteps M n)
    (accept : (run M n t (initialConfig M n hn yes)).state = acceptState M)
    (reject : ∀ i, ¬ accepts M n hn (alt i))
    (apart : ∀ i j p, yes p ≠ alt i p → yes p ≠ alt j p → i = j) :
    ∃ events : ∀ i, Event M hn yes (alt i) t, Function.Injective (fun i => (events i).tick) ∧
      Function.Injective (fun i => (events i).address) := by
  let events (i : I) := Classical.choice (event_exists M hn yes (alt i) bound accept (reject i))
  have cells : Function.Injective (fun i => (events i).address) := by
    intro i j eq
    change (events i).address = (events j).address at eq
    exact apart i j _ (events i).different (by rw [eq]; exact (events j).different)
  refine ⟨events, ?_, cells⟩
  intro i j ht
  change (events i).tick = (events j).tick at ht
  have sameCell : (events i).cell = (events j).cell := by
    rw [← (events i).read.headA, ← (events j).read.headA, ht]
  exact cells (Fin.ext ((events i).atAddress.symm.trans
    ((congrArg Fin.val sameCell).trans (events j).atAddress)))

/-- Charging only disjoint original supports has a ceiling of n witnesses. -/
theorem independent_count {I : Type*} [Fintype I] (M : DTM) {n t : ℕ} (hn : 0 < n)
    (yes : Fin n → Bool) (alt : I → Fin n → Bool) (bound : t ≤ timeSteps M n)
    (accept : (run M n t (initialConfig M n hn yes)).state = acceptState M)
    (reject : ∀ i, ¬ accepts M n hn (alt i))
    (apart : ∀ i j p, yes p ≠ alt i p → yes p ≠ alt j p → i = j) :
    Fintype.card I ≤ t ∧ Fintype.card I ≤ n := by
  obtain ⟨events, times, cells⟩ := independent_reads M hn yes alt bound accept reject apart
  exact ⟨by simpa using Fintype.card_le_of_injective _ times,
    by simpa using Fintype.card_le_of_injective _ cells⟩

/-- For counterfactuals compared from the same checkpoint, the first
distinguishing times agree exactly when the distinguishing cells agree.
The true run visits a cell for the first time only once. -/
theorem same_time_iff_same_cell {a b c : Cfg M n} {j k : ℕ}
    {p q : Fin (tapeSize M n)} (ab : DistinguishingRead a b j p)
    (ac : DistinguishingRead a c k q) : j = k ↔ p = q := by
  constructor
  · rintro rfl
    exact ab.headA.symm.trans ac.headA
  · rintro rfl
    rcases lt_trichotomy j k with before | same | after
    · exact False.elim (ac.unreadA j before ab.headA)
    · exact same
    · exact False.elim (ab.unreadA k after ac.headA)

/-- This counts the distinct observation times for any finite family of
alternative runs. Many alternatives can yield the same observation. -/
theorem distinct_times_eq_addresses {I : Type*} (family : Finset I) {a : Cfg M n}
    {alt : I → Cfg M n} {tick : I → ℕ} {cell : I → Fin (tapeSize M n)}
    (first : ∀ i ∈ family, DistinguishingRead a (alt i) (tick i) (cell i)) :
    (family.image tick).card = (family.image fun i => (cell i).val).card := by
  apply Finset.card_bij (fun u _ => (run M n u a).headPos.val)
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨i, hi, congrArg Fin.val (first i hi).headA.symm⟩
  · intro u hu v hv eq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact (same_time_iff_same_cell (first i hi) (first k hk)).2
      ((first i hi).headA.symm.trans ((Fin.ext eq).trans (first k hk).headA))
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨tick i, Finset.mem_image_of_mem _ hi, congrArg Fin.val (first i hi).headA⟩

/-- A finite region containing every distinguishing address bounds the total
number of different timestamps, without a disjoint-support hypothesis. -/
theorem distinct_times_le_region {I : Type*} (family : Finset I) (region : Finset ℕ)
    {a : Cfg M n} {alt : I → Cfg M n} {tick : I → ℕ} {cell : I → Fin (tapeSize M n)}
    (first : ∀ i ∈ family, DistinguishingRead a (alt i) (tick i) (cell i))
    (inside : ∀ i ∈ family, (cell i).val ∈ region) : (family.image tick).card ≤ region.card := by
  rw [distinct_times_eq_addresses family first]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr inside)

/-- At the initial input even an unrestricted number of counterfactuals
can provide at most n different first-distinction times on the fixed run. -/
theorem input_times_le_length {I : Type*} (family : Finset I) {hn : 0 < n}
    {yes : Fin n → Bool} {alt : I → Fin n → Bool} {t : ℕ}
    (events : ∀ i, Event M hn yes (alt i) t) :
    (family.image fun i => (events i).tick.val).card ≤ n := by
  have bounded := distinct_times_le_region family (Finset.range n)
    (fun i _ => (events i).read) (fun i _ => Finset.mem_range.mpr
      ((events i).atAddress.trans_lt (events i).address.isLt))
  simpa only [Finset.card_range] using bounded

/-- If the accepting run has scanned every original input cell by a given
time, every first distinction against an alternative input has already occurred.
The claim includes scans made while copying or otherwise rewriting the input. -/
theorem Event.before_full_scan {hn : 0 < n} {yes no : Fin n → Bool} {t done : ℕ}
    (e : Event M hn yes no t)
    (swept : ∀ i : Fin n, ∃ u < done,
      (run M n u (initialConfig M n hn yes)).headPos.val = i.val) :
    e.tick.val < done := by
  obtain ⟨u, early, visit⟩ := swept e.address
  by_contra! late
  exact e.read.unreadA u (by omega) (Fin.ext (visit.trans e.atAddress.symm))

/-- Resuming each existing comparison at its own earlier checkpoint gives
an actual suffix read at the same absolute time. Reanchoring these witnesses
therefore retains the encoded-length bound on their distinct absolute times. -/
theorem resumed_input_times_le_length {I : Type*} (family : Finset I) {hn : 0 < n}
    {yes : Fin n → Bool} {alt : I → Fin n → Bool} {t : ℕ}
    (events : ∀ i, Event M hn yes (alt i) t) (start : I → ℕ)
    (earlier : ∀ i ∈ family, start i ≤ (events i).tick.val) :
    (∀ i ∈ family, DistinguishingRead (run M n (start i) (initialConfig M n hn yes))
      (run M n (start i) (initialConfig M n hn (alt i))) ((events i).tick.val - start i)
      (events i).cell) ∧
    (family.image fun i => start i + ((events i).tick.val - start i)).card ≤ n := by
  refine ⟨fun i hi => (events i).resume (earlier i hi), ?_⟩
  have same : (family.image fun i => start i + ((events i).tick.val - start i)) =
      (family.image fun i => (events i).tick.val) :=
    Finset.image_congr fun i hi => Nat.add_sub_of_le (earlier i hi)
  rw [same]
  exact input_times_le_length family events

end SignedInputDistinctions

#print axioms SignedInputDistinctions.independent_reads
#print axioms SignedInputDistinctions.independent_count
#print axioms SignedInputDistinctions.first_read_at_barrier
#print axioms SignedInputDistinctions.distinct_times_le_region
#print axioms SignedInputDistinctions.input_times_le_length
#print axioms SignedInputDistinctions.resumed_input_times_le_length
