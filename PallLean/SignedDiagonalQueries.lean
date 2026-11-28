import PallLean.Paper93.DeepMath.PathB.ComputationalDepthRung4ParityDecisionTreeCore
import PallLean.SignedEqualityWireCircuit

/-!
# Entry queries to a signed SAT assignment diagonal

An entry query chooses one assignment and receives its satisfaction bit. On
unit-clause equality instances every singleton diagonal and the zero diagonal
occur at the same encoded length. A deterministic adaptive entry observer
must visit every assignment on its zero-answer path. The existing circuit
reading the formula bits decides these same instances in linear gate count.
-/

namespace SignedDiagonalQueries

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFIndex

abbrev Assignment (n : ℕ) := Fin n → Bool

/-- Finite indexing lets the decision tree query an arbitrary assignment. -/
noncomputable def index (n : ℕ) : Assignment n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp [Assignment])

/-- The truth value at a diagonal position is the conjunction evaluated on
that assignment. -/
noncomputable def diagonal {n : ℕ} (cs : List (SignedClause3 n))
    (i : Fin (2 ^ n)) : Bool := cs.all (SignedClause3.eval ((index n).symm i))

private theorem equality_entry {n : ℕ} (x y : Assignment n) (i : Fin (2 ^ n)) :
    diagonal (equalityFormula x y).clauses i = true ↔
      (index n).symm i = x ∧ (index n).symm i = y := by
  have pinned (z : Assignment n) : (aliceClauses z).all
      (SignedClause3.eval ((index n).symm i)) = true ↔ (index n).symm i = z :=
    List.all_eq_true.trans (satisfies_alice_iff z _)
  simp only [diagonal, equalityFormula, List.all_append, Bool.and_eq_true, pinned]

/-- A matching pair of pinning formulas realizes the singleton at x. -/
theorem equal_diagonal {n : ℕ} (x : Assignment n) :
    diagonal (equalityFormula x x).clauses = oneHotInput (index n x) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [equality_entry, oneHotInput, Equiv.symm_apply_eq]

/-- Conflicting pinning formulas realize the identically zero diagonal. -/
theorem unequal_diagonal {n : ℕ} {x y : Assignment n} (hxy : x ≠ y) :
    diagonal (equalityFormula x y).clauses = falseInput (2 ^ n) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [equality_entry, falseInput, Bool.false_eq_true, iff_false]
  exact fun ⟨hx, hy⟩ => hxy (hx.symm.trans hy)

/-- Even with the promise of equality instances, every assignment occurs on
one specific path of an exact adaptive decision tree. -/
theorem all_zero_path {n : ℕ} (hn : 0 < n) (T : BoolDecisionTree (2 ^ n))
    (correct : ∀ x y : Assignment n, T.eval (diagonal (equalityFormula x y).clauses) = true ↔
      (equalityFormula x y).IsSatisfiable) : T.falsePathVars = Finset.univ := by
  let x : Assignment n := fun _ => false
  let y : Assignment n := fun _ => true
  have different : x ≠ y := by
    intro he
    exact Bool.noConfusion (congrFun he ⟨0, hn⟩)
  have no := correct x y
  rw [unequal_diagonal different, equalityFormula_satisfiable_iff] at no
  apply Finset.eq_univ_of_forall
  intro i
  by_contra omitted
  have same := T.eval_falseInput_eq_eval_oneHotInput_of_not_mem_falsePathVars omitted
  have yes := (correct ((index n).symm i) _).mpr ((equalityFormula_satisfiable_iff ..).mpr rfl)
  rw [equal_diagonal, Equiv.apply_symm_apply, ← same] at yes
  exact different (no.mp yes)

/-- The same formula family takes at least 2^n diagonal queries in the worst
case, and admits a circuit of size at most 10n+1 on the actual encoded words. -/
theorem diagonal_queries_and_wire_circuit {n : ℕ} (hn : 0 < n) (T : BoolDecisionTree (2 ^ n))
    (correct : ∀ x y : Assignment n, T.eval (diagonal (equalityFormula x y).clauses) = true ↔
      (equalityFormula x y).IsSatisfiable) :
    2 ^ n ≤ T.depth ∧ (SignedEqualityWireCircuit.circuit n).size ≤ 10 * n + 1 ∧
    ∀ x y : Assignment n, (SignedEqualityWireCircuit.circuit n).eval (SignedEqualityWire.input x y) = true ↔
      (equalityFormula x y).IsSatisfiable := by
  have h := T.falsePathVars_card_le_depth
  rw [all_zero_path hn T correct, Finset.card_univ, Fintype.card_fin] at h
  exact ⟨h, SignedEqualityWireCircuit.size_circuit n, SignedEqualityWireCircuit.correct⟩

private def scan {N : ℕ} : List (Fin N) → BoolDecisionTree N
  | [] => .leaf false
  | i :: tail => .query i (scan tail) (.leaf true)

private theorem scan_depth {N : ℕ} (xs : List (Fin N)) : (scan xs).depth = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [scan, BoolDecisionTree.depth, ih]

private theorem scan_eval {N : ℕ} (xs : List (Fin N)) (f : Fin N → Bool) :
    (scan xs).eval f = xs.any f := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : f i <;> simp [scan, BoolDecisionTree.eval, h, ih]

/-- Scanning all entries meets the bound and decides every signed clause list. -/
theorem exhaustive_attains (n : ℕ) : ∃ T : BoolDecisionTree (2 ^ n), T.depth = 2 ^ n ∧
    ∀ cs : List (SignedClause3 n), T.eval (diagonal cs) = true ↔ (SignedThreeCNF.mk n cs).IsSatisfiable := by
  refine ⟨scan (List.finRange (2 ^ n)), by simp [scan_depth], ?_⟩
  intro cs
  rw [scan_eval, List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨(index n).symm i, List.all_eq_true.mp hi⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨index n σ, List.mem_finRange _, ?_⟩
    simpa [diagonal] using (List.all_eq_true.mpr hσ : cs.all (SignedClause3.eval σ) = true)

end SignedDiagonalQueries

#print axioms SignedDiagonalQueries.all_zero_path
#print axioms SignedDiagonalQueries.diagonal_queries_and_wire_circuit
#print axioms SignedDiagonalQueries.exhaustive_attains
