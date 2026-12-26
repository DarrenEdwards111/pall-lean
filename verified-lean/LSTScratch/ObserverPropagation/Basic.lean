/-
  Dense SAT queries for "What a SAT observer can infer".
  Box-local scratch. No `sorry`, no `admit`, no `native_decide`, no custom axioms.

  This development does **not** prove `P ≠ NP`. Gap G remains open.
-/
import Mathlib

namespace LSTScratch.ObserverPropagation

open Finset Function

/-- Boolean assignments on `n` coordinates. -/
abbrev Assign (n : ℕ) := Fin n → Bool

/-- Dense CNF: `n` clauses over `n` variables, plus a permission mask. -/
structure Query (n : ℕ) where
  /-- `M i j b` is true when clause `i` contains the literal `y_j = b`. -/
  M : Fin n → Fin n → Bool → Bool
  /-- `A j b` is true when value `b` is permitted for variable `j`. -/
  A : Fin n → Bool → Bool

variable {n : ℕ}

/-- Packed input length `N = 2 n (n + 1)`. -/
def inputBits (n : ℕ) : ℕ := 2 * n * (n + 1)

lemma inputBits_eq (n : ℕ) : inputBits n = 2 * n * n + 2 * n := by
  simp [inputBits]; ring

/-- Literal `(j, b)` holds of assignment `y`. -/
def litHolds (y : Assign n) (j : Fin n) (b : Bool) : Prop := y j = b

/-- Clause `i` is satisfied by `y`. -/
def clauseSat (q : Query n) (y : Assign n) (i : Fin n) : Prop :=
  ∃ j b, q.M i j b = true ∧ y j = b

/-- Every coordinate of `y` is permitted by the mask. -/
def permSat (q : Query n) (y : Assign n) : Prop :=
  ∀ j, q.A j (y j) = true

/-- `y` is a valid witness for `q`. -/
def Valid (q : Query n) (y : Assign n) : Prop :=
  permSat q y ∧ ∀ i, clauseSat q y i

/-- `q` has at least one valid witness. -/
def Satisfiable (q : Query n) : Prop := ∃ y, Valid q y

lemma Valid.perm {q : Query n} {y : Assign n} (h : Valid q y) : permSat q y := h.1

lemma Valid.clause {q : Query n} {y : Assign n} (h : Valid q y) (i : Fin n) :
    clauseSat q y i := h.2 i

/-- The query with every permission bit true and no clause literals. -/
def emptyQuery (n : ℕ) : Query n where
  M := fun _ _ _ => false
  A := fun _ _ => true

/-- Unit-clause query forcing the string `x`, with every value permitted. -/
def forcedQuery (x : Assign n) : Query n where
  M := fun i j b => decide (i = j ∧ b = x i)
  A := fun _ _ => true

lemma forcedQuery_clause (x y : Assign n) (i : Fin n) :
    clauseSat (forcedQuery x) y i ↔ y i = x i := by
  constructor
  · rintro ⟨j, b, hM, hy⟩
    have : i = j ∧ b = x i := by
      simpa [forcedQuery] using hM
    rcases this with ⟨rfl, rfl⟩
    exact hy
  · intro hy
    refine ⟨i, x i, ?_, hy⟩
    simp [forcedQuery]

lemma forcedQuery_valid_iff (x y : Assign n) :
    Valid (forcedQuery x) y ↔ y = x := by
  constructor
  · intro h
    funext i
    exact (forcedQuery_clause x y i).1 (h.2 i)
  · intro h
    subst h
    refine ⟨fun _ => rfl, fun i => (forcedQuery_clause y y i).2 rfl⟩

lemma forcedQuery_satisfiable (x : Assign n) : Satisfiable (forcedQuery x) :=
  ⟨x, (forcedQuery_valid_iff x x).2 rfl⟩

/-- Complement every coordinate. -/
def compl (x : Assign n) : Assign n := fun i => !(x i)

lemma compl_compl (x : Assign n) : compl (compl x) = x := by
  funext i; simp [compl]

lemma compl_ne_self {n : ℕ} (hn : 0 < n) (x : Assign n) : compl x ≠ x := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp [compl] at this

/-- Simultaneous permutation of variable slots and clause slots. -/
def permute (q : Query n) (σv σc : Equiv.Perm (Fin n)) : Query n where
  M := fun i j b => q.M (σc.symm i) (σv.symm j) b
  A := fun j b => q.A (σv.symm j) b

lemma permute_clauseSat (q : Query n) (σv σc : Equiv.Perm (Fin n))
    (y : Assign n) (i : Fin n) :
    clauseSat (permute q σv σc) (y ∘ σv.symm) (σc i) ↔ clauseSat q y i := by
  constructor
  · rintro ⟨j, b, hM, hy⟩
    refine ⟨σv.symm j, b, ?_, ?_⟩
    · simpa [permute] using hM
    · simpa using hy
  · rintro ⟨j, b, hM, hy⟩
    refine ⟨σv j, b, ?_, ?_⟩
    · simpa [permute] using hM
    · simpa using hy

lemma permute_valid (q : Query n) (σv σc : Equiv.Perm (Fin n)) (y : Assign n) :
    Valid (permute q σv σc) (y ∘ σv.symm) ↔ Valid q y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j
      have := h.1 (σv j)
      simpa [permute] using this
    · intro i
      exact (permute_clauseSat q σv σc y i).1 (h.2 (σc i))
  · intro h
    refine ⟨?_, ?_⟩
    · intro j
      have := h.1 (σv.symm j)
      simpa [permute] using this
    · intro i
      have hi : i = σc (σc.symm i) := (σc.apply_symm_apply i).symm
      rw [hi]
      exact (permute_clauseSat q σv σc y (σc.symm i)).2 (h.2 _)

lemma permute_satisfiable (q : Query n) (σv σc : Equiv.Perm (Fin n)) :
    Satisfiable (permute q σv σc) ↔ Satisfiable q := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ σv, ?_⟩
    have : (y ∘ σv) ∘ σv.symm = y := by
      funext j; simp
    have hy' : Valid (permute q σv σc) (((y ∘ σv) ∘ σv.symm)) := by
      simpa [this] using hy
    exact (permute_valid q σv σc (y ∘ σv)).1 hy'
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ σv.symm, (permute_valid q σv σc y).2 hy⟩

end LSTScratch.ObserverPropagation
