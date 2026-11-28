import PallLean.CoupledSquaredSheetMinor
import PallLean.SignedClauseSquaredTag

/-! # Selector derivative coefficients for a disjoint packing of signed 3-clauses -/

namespace PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

open IdentityMinorReal MvPolynomial SPDP

variable {v l b : ℕ}

/-- Compound body monomial labeling the column for a subset of the packing. -/
noncomputable def packedTag (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (T : Finset (Fin b)) : Fin v →₀ ℕ :=
  ∑ i ∈ T, squaredTag (c (e i))

/-- The squared violation polynomials of disjoint signed clauses form a
disjoint clause system with a private coefficient-one tag in each clause. -/
noncomputable def signedDisjointClauseSystem (c : Fin l → SignedClause3 v)
    (e : Fin b ↪ Fin l)
    (hdisj : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j)))) :
    DisjointClauseSystem ℚ where
  numVars := v
  numClauses := b
  clauseVars i := clauseVars (c (e i))
  disjoint := hdisj
  gadgets i := (violation (c (e i))) ^ 2
  gadget_vars i d hd x hx :=
    violation_sq_vars_subset (c (e i)) ((mem_vars x).mpr ⟨d, hd, hx⟩)
  tagMonomial i := squaredTag (c (e i))
  tag_in_clause i _ hx := squaredTag_support_subset (c (e i)) hx
  tag_nonzero i := squaredTag_ne_zero (c (e i))
  tag_coeff i := Or.inl (coeff_squaredTag_violation_sq (c (e i)))

/-- At zero selectors, the packed signed clause rows have a signed identity
coefficient matrix on the compound squared tags. -/
theorem coeff_packed_signed_sheet (c : Fin l → SignedClause3 v) (e : Fin b ↪ Fin l)
    (hdisj : ∀ i j, i ≠ j → Disjoint (clauseVars (c (e i))) (clauseVars (c (e j))))
    (S T : Finset (Fin b)) (hcard : S.card = T.card) :
    coeff (packedTag c e T)
      (eval (fun _ => 0) (iterDerivList (S.toList.map e)
        (GodMoveSelectorRows.sheet Finset.univ (fun j => violation (c j))))) =
      if S = T then (-1 : ℚ) ^ S.card else 0 := by
  let sys := signedDisjointClauseSystem c e hdisj
  have htag : compoundTag sys T.toList = packedTag c e T := by
    unfold compoundTag
    rw [← List.sum_eq_foldl, Finset.sum_map_toList]
    rfl
  rw [← htag]
  exact GodMoveSelectorRows.coeff_squared_sheet_packing sys e (fun j => violation (c j))
    (fun _ => rfl) (fun i => coeff_squaredTag_violation_sq (c (e i))) S T hcard

end PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

#print axioms PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics.coeff_packed_signed_sheet
