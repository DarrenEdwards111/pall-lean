import PallLean.GodMoveGateRank
import PallLean.GodMoveShiftMoment

/-!
# All binary translates of the activated signed unit-clause sheet

For a signed 3-CNF with one positive unit per variable, each activated clause
contributes the factor `1 - (1 - X i)^6`. At the three possible sums of two
bits the factor takes values zero, one, zero. Hence the full family of shifts
contains the point mass at every assignment. The triple shifts tested in
Theorem 54 of the paper can all vanish on a common two-point support.
-/

namespace GodMoveSignedUnitTranslations

open MvPolynomial GodMoveGateRank GodMoveBooleanSheetDegree GodMoveShiftMoment
open PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

def complement {n : ℕ} (x : Cube n) : Cube n := fun i => !(x i)

private theorem complement_complement {n : ℕ} (x : Cube n) : complement (complement x) = x := by
  funext i
  simp [complement]

noncomputable def unitRow {n : ℕ} (h : Fin n → ℚ) (x : Cube n) : ℚ :=
  eval (fun i => bit (x i) + h i) (sheet (units n) (fun _ => 1))

theorem unitRow_eq_point {n : ℕ} (e x : Cube n) :
    unitRow (bit ∘ e) x = if x = complement e then 1 else 0 := by
  classical
  simp only [unitRow, sheet_units, map_prod, factor, map_sub, map_one, map_pow,
    eval_X, Function.comp_apply]
  by_cases eq : x = complement e
  · rw [if_pos eq, eq]
    apply Finset.prod_eq_one
    intro i _
    cases hi : e i <;> norm_num [bit, complement, hi]
  · rw [if_neg eq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp eq
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases he : e i <;> simp_all [bit, complement]
    norm_num

/-- The moment at a shift reads one coefficient of the dual vector. -/
theorem moment_unitRow {n : ℕ} (w : Cube n → ℚ) (e : Cube n) :
    dotProduct w (unitRow (bit ∘ e)) = w (complement e) := by
  classical
  simp [dotProduct, unitRow_eq_point, mul_ite]

theorem annihilates_unitRow_iff {n : ℕ} (w : Cube n → ℚ) :
    (∀ e : Cube n, dotProduct w (unitRow (bit ∘ e)) = 0) ↔ w = 0 := by
  constructor
  · intro h
    funext x
    simpa only [moment_unitRow, complement_complement] using h (complement x)
  · rintro rfl e
    simp

private theorem unitRow_zero_of_untouched {n : ℕ} {h : Fin n → ℚ} {x : Cube n}
    (i : Fin n) (hx : x i = false) (hh : h i = 0) : unitRow h x = 0 := by
  simp only [unitRow, sheet_units, map_prod, factor, map_sub, map_one, map_pow, eval_X]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by norm_num [bit, hx, hh])

/-- All triple shifts vanish simultaneously at zero and the chosen one-hot
assignment. This also allows repeated coordinates in the triple. -/
theorem triple_rows_vanish_on_pair {n : ℕ} (hn : 5 ≤ n) (j a b c : Fin n) :
    unitRow (tripleShift a b c) (fun _ => false) = 0 ∧
    unitRow (tripleShift a b c) (fun i => decide (i = j)) = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({j,a,b,c} : Finset (Fin n))) (t := Finset.univ) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_four (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have hh : tripleShift a b c i = 0 := by simp [tripleShift, hi.2.1, hi.2.2.1, hi.2.2.2]
  exact ⟨unitRow_zero_of_untouched i rfl hh,
    unitRow_zero_of_untouched i (by simp [hi.1]) hh⟩

end GodMoveSignedUnitTranslations

#print axioms GodMoveSignedUnitTranslations.annihilates_unitRow_iff
#print axioms GodMoveSignedUnitTranslations.triple_rows_vanish_on_pair
