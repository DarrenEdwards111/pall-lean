import PallLean.Paper93.DeepMath.PathB.ComputationalDepthGodMoveSelectorRows
import PallLean.MultilinearSPDP

/-!
# Squarefree projection of squared clause rows

A negative literal contributes its variable to the ordinary violation
polynomial. Squaring introduces a factor that kills the selector-constant
row under the squarefree coefficient filter, even after a clause-variable shift.
-/

namespace SignedSquaredClauseProjection

open MvPolynomial MultilinearSPDP SPDP PallLean.Paper93.DeepMath.PathB

theorem mlProj_zero_of_X_sq_dvd {n : ℕ} (x : Fin n) (P : MvPolynomial (Fin n) ℚ)
    (h : X x ^ 2 ∣ P) : mlProj P = 0 := by
  classical
  obtain ⟨q, rfl⟩ := h
  ext e
  by_cases he : MultilinearSPDP.Finsupp.IsMultilinear e
  · rw [coeff_mlProj_of_isMultilinear_mono _ _ he, X_pow_eq_monomial, coeff_monomial_mul']
    have hsmall := he x
    have hle : ¬Finsupp.single x 2 ≤ e := by
      rw [Finsupp.single_le_iff]
      omega
    simp [hle]
  · change (Finsupp.filter _ _ e) = _
    simp [he]

/-- A squared clause with a negative literal annihilates all the squarefree
clause-variable columns of every selector row that selects it. -/
theorem signed_selector_row_at_zero (φ : SignedThreeCNF)
    (ds : List (Fin φ.clauses.length)) (hn : ds.Nodup)
    {j : Fin φ.clauses.length} (hj : j ∈ ds) {x : Fin φ.numVars}
    (hneg : φ.clauses[j.val].lit1 = .neg x ∨ φ.clauses[j.val].lit2 = .neg x ∨
      φ.clauses[j.val].lit3 = .neg x) (shift : MvPolynomial (Fin φ.numVars) ℚ) :
    let V := fun i : Fin φ.clauses.length => SignedCoupledSheetSemantics.violation φ.clauses[i.val]
    mlProj (shift * eval (fun _ => 0) (iterDerivList ds (GodMoveSelectorRows.sheet Finset.univ V))) = 0 := by
  intro V
  have hrow := GodMoveSelectorRows.row_at_zero V ds Finset.univ 1 hn (by simp)
  simp only [map_one, one_mul] at hrow
  rw [hrow]
  apply mlProj_zero_of_X_sq_dvd x
  apply dvd_mul_of_dvd_right _ _
  have hdiv : X x ∣ V j := by
    change _ ∣ SignedCoupledSheetSemantics.violation _
    rcases hneg with h | h | h <;>
      rw [SignedCoupledSheetSemantics.violation, h]
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have hw : X x ^ 2 ∣ -(V j ^ 2) := by simpa using pow_dvd_pow_of_dvd hdiv 2
  exact hw.trans (List.dvd_prod (List.mem_map.mpr ⟨j, hj, rfl⟩))

end SignedSquaredClauseProjection

#print axioms SignedSquaredClauseProjection.signed_selector_row_at_zero
