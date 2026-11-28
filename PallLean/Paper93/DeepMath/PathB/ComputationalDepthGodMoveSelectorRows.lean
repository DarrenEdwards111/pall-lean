import PallLean.ProductDeriv
import PallLean.IterDerivHelpers
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedCoupledSheetSemantics

/-!
# Selector rows before and after the God-Move restriction

Definition 38 of the desktop manuscript uses formal selectors in its coupled
product. Lemma 124 differentiates in those selectors before reading the
selector-constant coefficient. Lemmas 205–206 extract a sheet with all
selectors evaluated at zero or one. The following identities compare these
orders of operations. The coefficient ring can itself be a polynomial ring
in the clause variables.
-/

namespace PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows

open MvPolynomial SPDP

variable {A : Type*} [CommRing A] {n : Nat}

/-- A clause contributes its squared violation polynomial to the selector factor. -/
noncomputable def sheet (s : Finset (Fin n)) (V : Fin n → A) : MvPolynomial (Fin n) A :=
  ∏ j ∈ s, (1 - X j * C (V j ^ 2))

private theorem deriv_sheet {s : Finset (Fin n)} (V : Fin n → A) {i : Fin n} (hi : i ∈ s) :
    pderiv i (sheet s V) = C (-(V i ^ 2)) * sheet (s.erase i) V := by
  unfold sheet
  rw [ProductDeriv.pderiv_prod_single hi]
  · simp
  · intro j hj hji
    simp [pderiv_X_of_ne hji]

/-- The selector-constant coefficient of each distinct-selector row on the
formal product is the signed product of its selected clause weights. -/
theorem row_at_zero (V : Fin n → A) (ds : List (Fin n)) (s : Finset (Fin n))
    (a : A) (hn : ds.Nodup) (hs : ∀ i ∈ ds, i ∈ s) :
    eval (fun _ => 0) (iterDerivList ds (C a * sheet s V)) =
      a * (ds.map (fun i => -(V i ^ 2))).prod := by
  induction ds generalizing s a with
  | nil => simp [iterDerivList, sheet]
  | cons i ds ih =>
    change eval _ (iterDerivList ds (pderiv i (C a * sheet s V))) = _
    rw [pderiv_C_mul, deriv_sheet V (hs i (by simp)), ← mul_assoc, ← map_mul]
    rw [ih _ _ (List.nodup_cons.mp hn).2 (by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => (List.nodup_cons.mp hn).1 (h ▸ hj),
        hs j (List.mem_cons_of_mem _ hj)⟩)]
    simp [mul_assoc]

/-- Set only the tableau variables to zero. Under the full coupled
decomposition of Lemma 224 the remainder is independent of every selector,
so even its constant term drops out in every positive-order selector row. -/
theorem extract_coupled_row {τ : Type*} (V : Fin n → A) (s : Finset (Fin n))
    (bulk : MvPolynomial τ (MvPolynomial (Fin n) A)) (R : MvPolynomial τ A)
    (hbulk : bulk = C (sheet s V) + MvPolynomial.map C R)
    (i : Fin n) (ds : List (Fin n)) (hn : (i :: ds).Nodup)
    (hs : ∀ j ∈ i :: ds, j ∈ s) :
    eval (fun _ => 0) (iterDerivList (i :: ds) (constantCoeff bulk)) =
      ((i :: ds).map (fun j => -(V j ^ 2))).prod := by
  have hrow : pderiv i (constantCoeff bulk) = pderiv i (sheet s V) := by
    simp [hbulk]
  change eval _ (iterDerivList ds (pderiv i (constantCoeff bulk))) = _
  rw [hrow]
  simpa only [map_one, one_mul] using row_at_zero V (i :: ds) s 1 hn hs

/-- Once the selectors are specialized, embedding the result back in the
same ambient ring leaves every positive-order selector row zero. -/
theorem row_after_wiring (P : MvPolynomial (Fin n) A) (wire : Fin n → A)
    (i : Fin n) (ds : List (Fin n)) :
    iterDerivList (i :: ds) (C (eval wire P)) = 0 := by
  change iterDerivList ds (pderiv i (C (eval wire P))) = 0
  rw [pderiv_C]
  induction ds with
  | nil => rfl
  | cons j ds ih => simpa [iterDerivList, map_zero] using ih

/-- Specializing the abstract clause weights to signed Boolean violation
polynomials gives precisely the wired sheet used by the acceptance theorem. -/
theorem eval_signed_sheet (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ) :
    eval (fun i => C (z i))
      (sheet Finset.univ (fun i : Fin φ.clauses.length => SignedCoupledSheetSemantics.violation
        φ.clauses[i.val])) = SignedCoupledSheetSemantics.sheet φ z := by
  simp [sheet, SignedCoupledSheetSemantics.sheet]

/-- Changing the Boolean acceptance test to `1 − Q = 0` only changes the
sign of each positive-order derivative row of the formal sheet. -/
theorem row_of_complement (P : MvPolynomial (Fin n) A) (i : Fin n) (ds : List (Fin n)) :
    iterDerivList (i :: ds) (1 - P) = -iterDerivList (i :: ds) P := by
  change iterDerivList ds (pderiv i (1 - P)) = -iterDerivList ds (pderiv i P)
  simp [IterDerivHelpers.iterDerivList_neg]

/-- A private nonconstant tag `t` already distinguishes the operations for
one clause: before wiring, the row has coefficient `-1` at `t²`. -/
theorem one_clause_order_matters (wire : Fin 1 → Polynomial ℚ) :
    let P := sheet Finset.univ (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ))
    (eval (fun _ => 0) (iterDerivList [0] P)).coeff 2 = -1 ∧
      iterDerivList [0] (C (eval wire P)) = (0 : MvPolynomial (Fin 1) (Polynomial ℚ)) := by
  constructor
  · have h := row_at_zero (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ))
      [0] Finset.univ 1 (by simp) (by simp)
    simpa using congrArg (fun p : Polynomial ℚ => p.coeff 2) h
  · exact row_after_wiring _ wire 0 []

end PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows

#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows.row_at_zero
#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows.extract_coupled_row
#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveSelectorRows.one_clause_order_matters
