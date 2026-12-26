/-
  Individual observer target, prefix-walk simulation, and the shared-query equivalence.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import LSTScratch.ObserverKt.Query

namespace OH.Ktime.SAT

open OH.Ktime

/-- Clocked writer: timeout is `none`; a completed run returns a candidate assignment.
Timeouts count as failure. -/
abbrev WriterEval := (p : List Bool) → (t n : ℕ) → Inst n → Option (Fin n → Bool)

/-- Clocked decision procedure on queries. -/
abbrev DeciderEval := (p : List Bool) → (t n : ℕ) → Inst n → Option Bool

/-- `p` outputs a valid assignment for `s` within clock `t`. -/
def Succeeds (W : WriterEval) (p : List Bool) (t n : ℕ) (s : Inst n) : Prop :=
  ∃ x, W p t n s = some x ∧ verified s x = true

/-- Failure of a writer on a query: timeout, or an invalid output. -/
def Fails (W : WriterEval) (p : List Bool) (t n : ℕ) (s : Inst n) : Prop :=
  ¬ Succeeds W p t n s

/-- **`Individual W`.** Every program, exponent, and size threshold is defeated by
some later satisfiable query at the corresponding polynomial clock. -/
def Individual (W : WriterEval) : Prop :=
  ∀ (p : List Bool) (d N : ℕ),
    ∃ n, N ≤ n ∧ ∃ s : Inst n, permittedSat s = true ∧
      Fails W p (polyClock d n) n s

/-- Shared-query target: one satisfiable query defeats every short writer. -/
def SharedQuery (W : WriterEval) : Prop :=
  ∀ d N, ∃ n, N ≤ n ∧ ∃ s : Inst n, permittedSat s = true ∧
    ∀ p, p.length ≤ shortBudget n → Fails W p (polyClock d n) n s

/-- A fixed decision program succeeds on every query above some size. -/
def UniformPolyDecider (D : DeciderEval) : Prop :=
  ∃ (p : List Bool) (d n0 : ℕ),
    ∀ n, n0 ≤ n → ∀ s : Inst n,
      D p (polyClock d n) n s = some (permittedSat s)

/-- A fixed writer succeeds on every satisfiable query above some size. -/
def UniformPolyWriter (W : WriterEval) : Prop :=
  ∃ (p : List Bool) (d n0 : ℕ),
    ∀ n, n0 ≤ n → ∀ s : Inst n, permittedSat s = true →
      Succeeds W p (polyClock d n) n s

/-- **`Tracks`.** `W` can run the prefix-walk search with a polynomial total clock
whenever a decision program answers the walk's restricted queries correctly. -/
def Tracks (D : DeciderEval) (W : WriterEval) : Prop :=
  ∀ (p : List Bool) (d n0 : ℕ),
    (∀ n, n0 ≤ n → ∀ s : Inst n, D p (polyClock d n) n s = some (permittedSat s)) →
    ∃ (q : List Bool) (d' n1 : ℕ),
      ∀ n, n1 ≤ n → ∀ s : Inst n, permittedSat s = true →
        W q (polyClock d' n) n s = some (walk s)

/-- Enumeration assumption for short writers: a single polynomial-time writer
succeeds whenever some writer of length at most `⌊log₂ (n + 2)⌋` succeeds. -/
def EnumeratesShort (W : WriterEval) : Prop :=
  ∀ d, ∃ (e : List Bool) (d' n0 : ℕ),
    ∀ n, n0 ≤ n → ∀ s : Inst n, permittedSat s = true →
      (∃ p, p.length ≤ shortBudget n ∧ Succeeds W p (polyClock d n) n s) →
      Succeeds W e (polyClock d' n) n s

theorem succeeds_walk {n : ℕ} {s : Inst n} (hs : permittedSat s = true) :
    verified s (walk s) = true :=
  individual_walk hs

/-- A correct decision procedure plus `Tracks` yields a uniform writer. -/
theorem tracks_gives_writer {D : DeciderEval} {W : WriterEval} (hT : Tracks D W)
    (hD : UniformPolyDecider D) : UniformPolyWriter W := by
  obtain ⟨p, d, n0, hdec⟩ := hD
  obtain ⟨q, d', n1, hwalk⟩ := hT p d n0 hdec
  refine ⟨q, d', n1, ?_⟩
  intro n hn s hs
  exact ⟨walk s, hwalk n hn s hs, individual_walk hs⟩

/-- **`individual_excludes_solver`.** Under `Tracks`, the individual target rules
out every fixed polynomial-time decision program that succeeds on all queries
above some size. -/
theorem individual_excludes_solver {D : DeciderEval} {W : WriterEval}
    (hT : Tracks D W) (hI : Individual W) : ¬ UniformPolyDecider D := by
  intro hD
  obtain ⟨p, d, n0, hW⟩ := tracks_gives_writer hT hD
  obtain ⟨n, hn, s, hs, hfail⟩ := hI p d n0
  exact hfail (hW n hn s hs)

/-- Shared queries defeat every fixed program, because every fixed program is
eventually short. -/
theorem shared_implies_individual {W : WriterEval} (hS : SharedQuery W) :
    Individual W := by
  intro p d N
  obtain ⟨Nshort, hshort⟩ := eventually_short p
  obtain ⟨n, hn, s, hs, hfail⟩ := hS d (max N Nshort)
  refine ⟨n, le_trans (le_max_left _ _) hn, s, hs, ?_⟩
  exact hfail p (hshort n (le_trans (le_max_right _ _) hn))

/-- If the shared-query target fails, enumeration produces a uniform writer. -/
theorem not_shared_gives_writer {W : WriterEval} (hE : EnumeratesShort W)
    (hS : ¬ SharedQuery W) : UniformPolyWriter W := by
  -- Failure of `SharedQuery` gives a clock exponent that covers every large size.
  have hex : ∃ d N, ∀ n, N ≤ n → ∀ s : Inst n, permittedSat s = true →
      ∃ p, p.length ≤ shortBudget n ∧ Succeeds W p (polyClock d n) n s := by
    classical
    by_contra hnone
    refine hS ?_
    intro d N
    have : ¬ ∀ n, N ≤ n → ∀ s : Inst n, permittedSat s = true →
        ∃ p, p.length ≤ shortBudget n ∧ Succeeds W p (polyClock d n) n s := by
      intro hall
      exact hnone ⟨d, N, hall⟩
    push Not at this
    obtain ⟨n, hn, s, hs, hfail⟩ := this
    refine ⟨n, hn, s, hs, ?_⟩
    intro p hp hsucc
    exact hfail p hp hsucc
  obtain ⟨d, N, hcover⟩ := hex
  obtain ⟨e, d', n0, henum⟩ := hE d
  refine ⟨e, d', max N n0, ?_⟩
  intro n hn s hs
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : n0 ≤ n := le_trans (le_max_right _ _) hn
  exact henum n hn0 s hs (hcover n hN s hs)

/-- **`individual_iff`.** Under short-writer enumeration, the individual target is
equivalent to the shared-query target. `Tracks` is recorded as a hypothesis of the
surrounding development; the equivalence itself uses enumeration and the fact
that every fixed program is eventually short. -/
theorem individual_iff {W : WriterEval} (hE : EnumeratesShort W) :
    Individual W ↔ SharedQuery W := by
  constructor
  · intro hI
    by_contra hS
    obtain ⟨p, d, n0, hW⟩ := not_shared_gives_writer hE hS
    obtain ⟨n, hn, s, hs, hfail⟩ := hI p d n0
    exact hfail (hW n hn s hs)
  · exact shared_implies_individual

/-- The same equivalence, packaged with the `Tracks` hypothesis named in the note. -/
theorem individual_iff_tracks {D : DeciderEval} {W : WriterEval}
    (_hT : Tracks D W) (hE : EnumeratesShort W) :
    Individual W ↔ SharedQuery W :=
  individual_iff hE

end OH.Ktime.SAT
