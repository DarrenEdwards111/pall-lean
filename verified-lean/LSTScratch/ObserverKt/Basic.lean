/-
  Clocked evaluators, short programs, and polynomial clocks.
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.
-/
import Mathlib

namespace OH.Ktime

/-- A clocked decision evaluator: `none` on timeout, `some b` on completion. -/
abbrev ClockedEval := List Bool → ℕ → List Bool → Option Bool

/-- Successful answers persist when the clock is increased. -/
def ClockPersistent (U : ClockedEval) : Prop :=
  ∀ (p : List Bool) (t1 t2 : ℕ) (x : List Bool) (b : Bool),
    t1 ≤ t2 → U p t1 x = some b → U p t2 x = some b

/-- Polynomial clock `(n + 2) ^ d`. -/
def polyClock (d n : ℕ) : ℕ := (n + 2) ^ d

/-- Short-writer budget `⌊log₂ (n + 2)⌋`. -/
def shortBudget (n : ℕ) : ℕ := Nat.log 2 (n + 2)

/-- All bitstrings of length exactly `k`. -/
def listsOfLen (k : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

theorem mem_listsOfLen {k : ℕ} {p : List Bool} : p ∈ listsOfLen k ↔ p.length = k := by
  constructor
  · intro hp
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hp
    simp
  · intro hp
    refine Finset.mem_image.mpr ⟨fun i => p.get ⟨i, by simp [hp]⟩, Finset.mem_univ _, ?_⟩
    apply List.ext_get
    · simp [hp]
    · intro i hi hi'
      simp

theorem card_listsOfLen (k : ℕ) : (listsOfLen k).card = 2 ^ k := by
  unfold listsOfLen
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- All bitstrings of length at most `b`, including the empty string. -/
def programsLe (b : ℕ) : Finset (List Bool) :=
  (Finset.range (b + 1)).biUnion listsOfLen

theorem mem_programsLe {b : ℕ} {p : List Bool} : p ∈ programsLe b ↔ p.length ≤ b := by
  constructor
  · intro hp
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
    have : p.length = k := (mem_listsOfLen).1 hpk
    have : k < b + 1 := Finset.mem_range.mp hk
    omega
  · intro hp
    refine Finset.mem_biUnion.mpr ⟨p.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hp), ?_⟩
    exact (mem_listsOfLen).2 rfl

theorem listsOfLen_disjoint {k l : ℕ} (h : k ≠ l) :
    Disjoint (listsOfLen k) (listsOfLen l) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hpk hpl
  exact h (((mem_listsOfLen).1 hpk).symm.trans ((mem_listsOfLen).1 hpl))

theorem sum_two_pow (b : ℕ) : ∑ k ∈ Finset.range (b + 1), 2 ^ k = 2 ^ (b + 1) - 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by decide)
    have : 2 ^ (b + 1) - 1 + 2 ^ (b + 1) = 2 ^ (b + 2) - 1 := by
      have : 2 ^ (b + 2) = 2 ^ (b + 1) * 2 := by rw [pow_succ]
      omega
    exact this

theorem card_programsLe (b : ℕ) : (programsLe b).card = 2 ^ (b + 1) - 1 := by
  unfold programsLe
  rw [Finset.card_biUnion]
  · simp_rw [card_listsOfLen]
    exact sum_two_pow b
  · intro k _ l _ hkl
    exact listsOfLen_disjoint hkl

/-- Every fixed program is eventually short: `|p| ≤ ⌊log₂ (n + 2)⌋` for large `n`. -/
theorem eventually_short (p : List Bool) : ∃ N, ∀ n, N ≤ n → p.length ≤ shortBudget n := by
  refine ⟨2 ^ p.length, ?_⟩
  intro n hn
  have hpow : 2 ^ p.length ≤ n + 2 := by omega
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hpow

theorem shortBudget_96 : shortBudget 96 = 6 := by
  decide

theorem programsLe_six_card : (programsLe 6).card = 127 := by
  simp [card_programsLe]

end OH.Ktime
