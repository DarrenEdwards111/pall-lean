import PallLean.Paper93.DeepMath.PathB.ComputationalDepthEqualityUpperBounds
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFBitCodec
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFIndex
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthVerifierNormalForm
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# An identity matrix of canonical signed SAT answers

Row and column labels each fix all variables by unit clauses. A common
satisfying assignment exists exactly on the diagonal. This gives exponential
answer rank even though a linear-size Boolean formula computes these entries
from the two labels.
-/

namespace SignedEqualityAnswerRank

open PallLean.Paper93.DeepMath.PathB SignedThreeCNFBitCodec SignedThreeCNFIndex

abbrev Label (k : ℕ) := Fin k → Bool

noncomputable def truthTable (k : ℕ) : Matrix (Label k) (Label k) ℚ := by
  classical
  exact fun x y => if (equalityFormula x y).IsSatisfiable then 1 else 0

theorem truthTable_eq_identity (k : ℕ) : truthTable k = 1 := by
  ext x y
  simp only [truthTable, equalityFormula_satisfiable_iff, Matrix.one_apply]

theorem rank_truthTable (k : ℕ) : (truthTable k).rank = 2 ^ k := by
  rw [truthTable_eq_identity, Matrix.rank_one]
  simp [Label]

private theorem length_pos {k : ℕ} (x y : Label k) :
    1 ≤ (encode (equalityFormula x y)).length := by
  simp only [encode, List.length_append, CookLevinEmit.encodeNat_length]
  omega

noncomputable def answers (M : TuringMachine.DTM) (k : ℕ) :
    Matrix (Label k) (Label k) ℚ := by
  classical
  exact fun x y => if TuringMachine.accepts M _ (length_pos x y)
    (encode (equalityFormula x y)).get then 1 else 0

/-- The acceptance matrix reads canonical binary inputs to the actual machine. -/
theorem answers_eq_identity (M : TuringMachine.DTM) (hM : SignedDTMDecidesSAT encoding M)
    (k : ℕ) : answers M k = 1 := by
  classical
  rw [← truthTable_eq_identity]
  ext x y
  exact if_congr (hM (length_pos x y) _ _ (encodes_self (equalityFormula x y))) rfl rfl

theorem rank_answers (M : TuringMachine.DTM) (hM : SignedDTMDecidesSAT encoding M)
    (k : ℕ) : (answers M k).rank = 2 ^ k := by
  rw [answers_eq_identity M hM, Matrix.rank_one]
  simp [Label]

/-- A linear-size formula on the two labels computes every entry of the
exponential-rank signed SAT truth table. -/
theorem linear_formula_on_labels (k : ℕ) :
    ∃ f : SplitFormula k, f.size ≤ 10 * k + 1 ∧
      ∀ x y, f.eval x y = true ↔ (equalityFormula x y).IsSatisfiable := by
  refine ⟨SplitFormula.equalityFormula k, SplitFormula.equalityFormula_size_le k, ?_⟩
  intro x y
  rw [SplitFormula.equalityFormula_computesEquality k x y, equalityFormula_satisfiable_iff]
  simp

end SignedEqualityAnswerRank

#print axioms SignedEqualityAnswerRank.rank_truthTable
#print axioms SignedEqualityAnswerRank.rank_answers
#print axioms SignedEqualityAnswerRank.linear_formula_on_labels
