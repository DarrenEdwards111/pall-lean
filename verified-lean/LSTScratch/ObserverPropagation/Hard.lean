/-
  The observer-model hardness equivalence `Guard.hard_iff_no_solver`.
  The equivalence assumes the two simulation hypotheses stated in the note.
  Existence of the required hard inputs is open; this file does not prove `P ≠ NP`.
-/
import LSTScratch.ObserverPropagation.Guard

namespace LSTScratch.ObserverPropagation
namespace Guard

open Classical

/-- Short writer codes: bitstrings of length at most `⌊log₂ (m + 2)⌋`. -/
def CodeLen (m : ℕ) : ℕ := Nat.log 2 (m + 2)

abbrev Code (m : ℕ) := { p : List Bool // p.length ≤ CodeLen m }

/-- A clocked witness writer: code, step budget, and the whole transformed query. -/
structure Writer where
  run : ∀ n, Code (size n) → ℕ → Query (size n) → Assign (size n)

/-- The writer produces a valid witness of `G(q)` within the budget. -/
def WriterSucceeds (W : Writer) {n : ℕ} (p : Code (size n)) (steps : ℕ)
    (q : Query n) : Prop :=
  Valid (G q) (W.run n p steps (G q))

/-- Hard guarded instances at exponent `d` and threshold `n0`. -/
def HardAt (W : Writer) (d n0 : ℕ) : Prop :=
  ∃ n ≥ n0, ∃ q : Query n,
    Satisfiable (G q) ∧
      ∀ p : Code (size n),
        ¬ WriterSucceeds W p ((size n + 2) ^ d) q

/-- Hardness for every exponent and threshold. -/
def Hard (W : Writer) : Prop :=
  ∀ d n0, HardAt W d n0

/-- An eventual polynomial-time decision program for dense SAT. -/
def EventualPolySAT : Prop :=
  ∃ _d n0 : ℕ, ∃ decideSAT : ∀ n, Query n → Bool,
    ∀ n ≥ n0, ∀ q : Query n, decideSAT n q = true ↔ Satisfiable q

/-- Simulation 1: witness recovery from any fixed decision program.
If an eventual SAT solver exists, some short writer recovers witnesses of
satisfiable guarded instances in polynomial time. -/
def SimulatesRecovery (W : Writer) : Prop :=
  EventualPolySAT →
    ∃ d n0 : ℕ, ∀ n ≥ n0, ∀ q : Query n, Satisfiable (G q) →
      ∃ p : Code (size n), WriterSucceeds W p ((size n + 2) ^ d) q

/-- Simulation 2: uniform polynomial-time enumeration and verification of the
short-writer list on projected inputs. If hardness fails at some `d, n0`, the
enumerator decides original SAT for all large `n`. -/
def EnumeratesWriters (W : Writer) : Prop :=
  (∃ d n0 : ℕ, ¬ HardAt W d n0) → EventualPolySAT

/-- `hard_iff_no_solver`: under the two simulation assumptions, hard guarded
instances exist iff there is no eventual polynomial-time SAT decision program. -/
theorem hard_iff_no_solver (W : Writer)
    (hrec : SimulatesRecovery W) (henum : EnumeratesWriters W) :
    Hard W ↔ ¬ EventualPolySAT := by
  constructor
  · intro hhard hsat
    obtain ⟨d, n0, hrec'⟩ := hrec hsat
    obtain ⟨n, hn, q, hqsat, hfail⟩ := hhard d n0
    obtain ⟨p, hp⟩ := hrec' n hn q hqsat
    exact hfail p hp
  · intro hnosat
    -- if hardness fails, enumeration yields a solver, contradiction
    by_contra hnothard
    have : ∃ d n0, ¬ HardAt W d n0 := by
      simpa [Hard] using hnothard
    exact hnosat (henum this)

end Guard
end LSTScratch.ObserverPropagation
