import PallLean.Paper93.DeepMath.PathB.ComputationalDepthGodMoveSelectorRows

/-!
# Retaining one selector in the coupled sheet

Send selector `i` to a formal indeterminate and the other selectors to zero.
Each discarded factor becomes one, so the restricted sheet remembers the
squared weight of precisely the retained clause.
-/

namespace PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows

variable {A : Type*} [CommRing A] {n : Nat}

/-- The substitution that retains one selector as a polynomial variable. -/
noncomputable def oneLiveSelector (i : Fin n) : MvPolynomial (Fin n) A →ₐ[A] Polynomial A :=
  MvPolynomial.aeval (fun j => if j = i then Polynomial.X else 0)

theorem oneLiveSelector_sheet (s : Finset (Fin n)) (V : Fin n → A)
    {i : Fin n} (hi : i ∈ s) :
    oneLiveSelector i (sheet s V) = 1 - Polynomial.X * Polynomial.C (V i ^ 2) := by
  classical
  unfold oneLiveSelector sheet
  rw [map_prod]
  rw [Finset.prod_eq_single i]
  · simp [Polynomial.algebraMap_eq]
  · intro j _ hji
    simp [hji]
  · exact fun hn => (hn hi).elim

/-- Over a domain, a retained nonzero clause weight makes this specialization
have degree exactly one. -/
theorem natDegree_oneLiveSelector_sheet [IsDomain A] (s : Finset (Fin n))
    (V : Fin n → A) {i : Fin n} (hi : i ∈ s) (hV : V i ≠ 0) :
    (oneLiveSelector i (sheet s V)).natDegree = 1 := by
  rw [oneLiveSelector_sheet s V hi, mul_comm Polynomial.X]
  have hd := Polynomial.natDegree_C_mul_X _ (pow_ne_zero 2 hV)
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt, hd]
  rw [Polynomial.natDegree_one, hd]
  decide

/-- A remainder independent of the selectors contributes only a constant after
specialization and leaves the live selector's degree equal to one. -/
theorem natDegree_oneLiveSelector_sheet_add_C [IsDomain A] (s : Finset (Fin n))
    (V : Fin n → A) {i : Fin n} (hi : i ∈ s) (hV : V i ≠ 0) (a : A) :
    (oneLiveSelector i (sheet s V + MvPolynomial.C a)).natDegree = 1 := by
  have hC : oneLiveSelector i (MvPolynomial.C a) = Polynomial.C a := by
    simp [oneLiveSelector, Polynomial.algebraMap_eq]
  have hdeg := natDegree_oneLiveSelector_sheet s V hi hV
  rw [map_add, hC, Polynomial.natDegree_add_eq_left_of_natDegree_lt, hdeg]
  simp [hdeg]

end PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows

#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows.natDegree_oneLiveSelector_sheet

#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows.natDegree_oneLiveSelector_sheet_add_C
