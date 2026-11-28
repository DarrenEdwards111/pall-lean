import PallLean.SignedTseitinRankCriterion

/-!
# The Gram determinant of the common signed Tseitin minor

At unit scale, `det (I + AᵀA)` is at least `2 ^ rank A` for the actual
coefficient minor `A`. Its diagonal entries are products of signed nonzero
integer weights. The same determinant occurs on the repaired yes-instance.
-/

namespace SignedMinorGramBarrier

open SignedTseitinRankCriterion PallLean.SignedTranslatedSheetMinor
open SignedTseitinDecision Tseitin NPWitness CookLevinSquaredSheetMinor SignedTseitinOneBit
open scoped Matrix

/-- The determinant quantity used by Bridge B of §28.3, at unit scale. -/
noncomputable def regularizedGramDet {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℚ) : ℚ := (1 + A.transpose * A).det

/-- Evaluate the regularized Gram determinant on the diagonal entries. -/
theorem regularizedGramDet_diagonal {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℚ) :
    regularizedGramDet (Matrix.diagonal w) = ∏ i, (1 + w i ^ 2) := by
  rw [regularizedGramDet, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
  simp only [sq]

/-- The unnormalized reciprocal-free coefficient matrix has determinant barrier
at least one factor of two per independent row. -/
theorem common_minor_det_ge (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    (2 : ℚ) ^ (commonMinor n hn heven).rank ≤ regularizedGramDet (commonMinor n hn heven) := by
  classical
  let I := KSets (n / 30) (Nat.log 2 n)
  let c := signedClause (tseitinAt n)
  let e := commonPacking n hn heven
  let w (S : I) : ℚ := ∏ i ∈ S.val, -weight (c (e i))
  have hdiag : commonMinor n hn heven = Matrix.diagonal w := by
    ext S T
    change minor c e _ translate S T = _
    rw [minor, projected_entry_eq _ _ (commonPacking_disjoint n hn heven) _ _
      (S.property.trans T.property.symm)]
    by_cases h : S = T
    · subst T
      simp [w, c, e]
    · have hval : S.val ≠ T.val := fun heq => h (Subtype.ext heq)
      simp [Matrix.diagonal, h, hval]
  have hsq (S : I) : 1 ≤ w S ^ 2 := by
    apply (one_le_sq_iff_one_le_abs _).2
    unfold w
    rw [Finset.abs_prod]
    apply Finset.one_le_prod
    intro i
    obtain ⟨m, hpos, _, hm⟩ := weight_bounded_integer (c (e i))
    simpa [hm] using (show (1 : ℚ) ≤ (m : ℚ) by exact_mod_cast hpos)
  have hcard : Fintype.card I = (n / 30).choose (Nat.log 2 n) := by simp [I, KSets]
  rw [commonMinor_rank, ← hcard, hdiag, regularizedGramDet_diagonal]
  simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : I => (2 : ℚ))
    (g := fun S => 1 + w S ^ 2) (fun _ _ => by norm_num) (fun S _ => by linarith [hsq S]))

/-- Taking logarithms gives a linear lower bound in the rank. -/
theorem common_minor_logDet_ge (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    ((commonMinor n hn heven).rank : ℝ) * Real.log 2 ≤
      Real.log (regularizedGramDet (commonMinor n hn heven) : ℝ) := by
  have h := common_minor_det_ge n hn heven
  have hcast : (2 : ℝ) ^ (commonMinor n hn heven).rank ≤
      (regularizedGramDet (commonMinor n hn heven) : ℝ) := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hcast

/-- The lower bound uses precisely the Gram operator shared by both SAT answers. -/
theorem repaired_regularizedGramDet_eq (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    regularizedGramDet (minor (repair ∘ signedClause (tseitinAt n))
      (commonPacking n hn heven) (Nat.log 2 n) translate) =
      regularizedGramDet (commonMinor n hn heven) := by
  rw [commonMinor_eq_repaired]

end SignedMinorGramBarrier

#print axioms SignedMinorGramBarrier.common_minor_logDet_ge
#print axioms SignedMinorGramBarrier.repaired_regularizedGramDet_eq
