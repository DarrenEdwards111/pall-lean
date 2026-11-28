import PallLean.GodMoveTargetMoment
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Selecting sample columns for a target-aware moment certificate

Scan a supplied list from right to left. Keep a column precisely when
adjoining it preserves independence. The decision is an exact rational Gram
determinant. The scan records one such test per supplied point, including
repeated points.
-/

namespace GodMoveMomentSelection

open Matrix
open scoped Matrix

variable {X : Type*} {m : ℕ}

/-- Column vectors at these sample points, in list order. -/
def columns (A : Matrix (Fin m) X ℚ) (pts : List X) (i : Fin pts.length) : Fin m → ℚ :=
  A.col (pts.get i)

private theorem columns_cons (A : Matrix (Fin m) X ℚ) (x : X) (pts : List X) :
    columns A (x :: pts) = Fin.cons (A.col x) (columns A pts) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem independent_iff_rank {n : Nat} (B : Matrix (Fin m) (Fin n) ℚ) :
    LinearIndependent ℚ B.col ↔ B.rank = n := by
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_cols]
  simp [Set.finrank, eq_comm]

def gramIndependent (A : Matrix (Fin m) X ℚ) (pts : List X) : Bool :=
  let B := A.submatrix id pts.get
  decide ((Bᵀ * B).det ≠ 0)

theorem gramIndependent_iff (A : Matrix (Fin m) X ℚ) (pts : List X) :
    gramIndependent A pts = true ↔ LinearIndependent ℚ (columns A pts) := by
  let B := A.submatrix id pts.get
  change decide ((Bᵀ * B).det ≠ 0) = true ↔ LinearIndependent ℚ B.col
  rw [decide_eq_true_eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit, independent_iff_rank, independent_iff_rank,
    Matrix.rank_transpose_mul_self]

/-- Greedy support and number of independence tests. -/
def scan (A : Matrix (Fin m) X ℚ) : List X → List X × Nat
  | [] => ([], 0)
  | x :: xs =>
    let previous := scan A xs
    (if gramIndependent A (x :: previous.1) then x :: previous.1 else previous.1,
      previous.2 + 1)

theorem scan_tests (A : Matrix (Fin m) X ℚ) (pts : List X) :
    (scan A pts).2 = pts.length := by
  induction pts with
  | nil => rfl
  | cons x xs ih => simp [scan, ih]

private def colSpan (A : Matrix (Fin m) X ℚ) (pts : List X) :=
  Submodule.span ℚ (Set.range (columns A pts))

private theorem colSpan_cons (A : Matrix (Fin m) X ℚ) (x : X) (pts : List X) :
    colSpan A pts ≤ colSpan A (x :: pts) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i.succ, rfl⟩

private theorem scan_invariant (A : Matrix (Fin m) X ℚ) (pts : List X) :
    LinearIndependent ℚ (columns A (scan A pts).1) ∧
    (∀ x ∈ pts, A.col x ∈ colSpan A (scan A pts).1) ∧
    (scan A pts).1.Sublist pts := by
  induction pts with
  | nil =>
    simp only [scan]
    letI : IsEmpty (Fin ([] : List X).length) := (inferInstance : IsEmpty (Fin 0))
    exact ⟨linearIndependent_empty_type, fun _ h => by simp at h, List.Sublist.slnil⟩
  | cons x xs ih =>
    obtain ⟨indep, spans, sub⟩ := ih
    by_cases test : gramIndependent A (x :: (scan A xs).1) = true
    · have kept : (scan A (x :: xs)).1 = x :: (scan A xs).1 := if_pos test
      rw [kept]
      refine ⟨(gramIndependent_iff ..).mp test, ?_, sub.cons₂ x⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact colSpan_cons A x _ (spans y h)
    · have kept : (scan A (x :: xs)).1 = (scan A xs).1 := if_neg test
      rw [kept]
      refine ⟨indep, ?_, sub.cons x⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · by_contra escaped
        have added : LinearIndependent ℚ (columns A (y :: (scan A xs).1)) := by
          rw [columns_cons, linearIndependent_fin_cons]
          exact ⟨indep, escaped⟩
        exact test ((gramIndependent_iff ..).mpr added)
      · exact spans y h

/-- Return the selected sample map if it has the requested number of columns. -/
def select (A : Matrix (Fin m) X ℚ) (pts : List X) : Option (Fin m → X) :=
  let kept := (scan A pts).1
  if h : kept.length = m then some (fun i => kept.get (Fin.cast h.symm i)) else none

/-- Independent rows produce a nonsingular minor from any complete supplied list. -/
theorem select_spec [Fintype X] (A : Matrix (Fin m) X ℚ) (pts : List X)
    (complete : ∀ x, x ∈ pts) (rows : LinearIndependent ℚ A.row) :
    ∃ cols : Fin m → X, select A pts = some cols ∧
      (∀ i, cols i ∈ pts) ∧ (A.submatrix id cols).det ≠ 0 := by
  let kept := (scan A pts).1
  obtain ⟨indep, spans, sub⟩ := scan_invariant A pts
  have eqSpan : colSpan A kept = Submodule.span ℚ (Set.range A.col) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨kept.get i, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact spans x (complete x)
  have size : kept.length = m := calc
    kept.length = Module.finrank ℚ (colSpan A kept) := by
      simpa [colSpan, Set.finrank, kept] using linearIndependent_iff_card_eq_finrank_span.mp indep
    _ = A.rank := by rw [eqSpan, Matrix.rank_eq_finrank_span_cols]
    _ = m := by simpa using rows.rank_matrix
  let e := finCongr size.symm
  let cols (i : Fin m) : X := kept.get (e i)
  refine ⟨cols, ?_, fun i => sub.subset (List.get_mem ..), ?_⟩
  · unfold select
    rw [dif_pos size]
    rfl
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact (linearIndependent_equiv e).mpr indep

end GodMoveMomentSelection

#print axioms GodMoveMomentSelection.select_spec
