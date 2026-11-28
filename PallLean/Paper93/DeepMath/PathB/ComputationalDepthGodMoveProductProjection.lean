import PallLean.CookLevinBooleanFactor
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthGodMoveLiveSelector

/-!
# Polynomial substitution on the actual Cook–Levin product

Every source coordinate contributes a Booleanity factor. Under a substitution
in one free selector, a nonconstant image of a coordinate forces a factor of
degree at least two. This prevents an exact polynomial image of degree one.
The statement concerns equality in ordinary polynomial rings.
-/

namespace PallLean.Paper93.DeepMath.PathB.GodMoveProductProjection

open MvPolynomial PaperFaithfulSeparation

variable {A : Type*} [CommRing A] [IsDomain A]

private theorem factor_degree (f : Polynomial A) (hf : 0 < f.natDegree) :
    (1 - f * (1 - f)).natDegree = 2 * f.natDegree := by
  have h₁ : (1 - f).natDegree = f.natDegree :=
    Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simpa using hf)
  have hne : f ≠ 0 := fun h => by simp [h] at hf
  have hne' : 1 - f ≠ 0 := fun h => by simp [h] at h₁; omega
  have h₂ := Polynomial.natDegree_mul hne hne'
  rw [h₁] at h₂
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by
    rw [Polynomial.natDegree_one, h₂]; omega), h₂]
  omega

/-- Any coefficient-constant polynomial substitution of a product containing
all the Booleanity factors omits degree one. -/
theorem image_degree_ne_one {R σ : Type*} [CommRing R]
    (P : MvPolynomial σ R) (H : MvPolynomial σ R →+* Polynomial A)
    (hC : ∀ r, (H (C r)).natDegree = 0)
    (factors : ∀ i : σ, (1 - X i * (1 - X i)) ∣ P) :
    (H P).natDegree ≠ 1 := by
  intro hone
  by_cases hall : ∀ i : σ, (H (X i)).natDegree = 0
  · have zero_degree (p : MvPolynomial σ R) : (H p).natDegree = 0 := by
      induction p using MvPolynomial.induction_on with
      | C r => exact hC r
      | add p q hp hq =>
        rw [map_add]
        exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_add_le ..).trans (by simp [hp, hq]))
      | mul_X p i hp =>
        rw [map_mul]
        exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_mul_le ..).trans (by simp [hp, hall]))
    have := zero_degree P
    omega
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have hd := map_dvd H (factors i)
    simp only [map_sub, map_mul, map_one] at hd
    have hne : H P ≠ 0 := fun h => by simp [h] at hone
    have h := Polynomial.natDegree_le_of_dvd hd hne
    rw [factor_degree _ (Nat.pos_of_ne_zero hi), hone] at h
    omega

/-- Even a selector-independent remainder cannot give the product compiler
a degree-one specialization in a live selector. -/
theorem compiledPoly_substitution_ne_sheet_add_C (M : TuringMachine.DTM)
    (n : Nat) (hn : 2 ≤ n) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    {m : Nat} (s : Finset (Fin m)) (V : Fin m → A)
    {i : Fin m} (hi : i ∈ s) (hV : V i ≠ 0) (c : ℚ →+* A)
    (g : Fin n → MvPolynomial (Fin m) A) (a : A) :
    eval₂Hom (C.comp c) g (compiledPoly (cook_levin_compilation M n hn htb hns)) ≠
      GodMoveSelectorRows.sheet s V + C a := by
  let H := (GodMoveSelectorRows.oneLiveSelector (A := A) i).toRingHom.comp
    (eval₂Hom (C.comp c) g)
  have hc (r : ℚ) : (H (C r)).natDegree = 0 := by
    simp [H, GodMoveSelectorRows.oneLiveSelector, Polynomial.algebraMap_eq]
  have h := image_degree_ne_one _ H hc (boolFactor_dvd_compiledPoly M n hn htb hns)
  intro heq
  apply h
  change (GodMoveSelectorRows.oneLiveSelector i ((eval₂Hom (C.comp c) g) _)).natDegree = 1
  rw [heq]
  exact GodMoveSelectorRows.natDegree_oneLiveSelector_sheet_add_C s V hi hV a

private theorem falseLiteral_ne_zero {m : Nat} (l : SignedLiteral m) :
    SignedCoupledSheetSemantics.falseLiteral l ≠ 0 := by
  intro h
  have hv := congrArg (MvPolynomial.eval (fun _ : Fin m => (2 : ℚ))) h
  cases l <;> norm_num [SignedCoupledSheetSemantics.falseLiteral] at hv

/-- For every nonempty signed 3-CNF the obstruction persists after adding
any polynomial in the clause variables alone. -/
theorem compiledPoly_substitution_ne_signed_sheet_add_C (M : TuringMachine.DTM)
    (n : Nat) (hn : 2 ≤ n) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (φ : SignedThreeCNF) (hφ : 0 < φ.clauses.length)
    (g : Fin n → MvPolynomial (Fin φ.clauses.length) (MvPolynomial (Fin φ.numVars) ℚ))
    (a : MvPolynomial (Fin φ.numVars) ℚ) :
    eval₂Hom (C.comp C) g (compiledPoly (cook_levin_compilation M n hn htb hns)) ≠
      GodMoveSelectorRows.sheet Finset.univ
        (fun j : Fin φ.clauses.length => SignedCoupledSheetSemantics.violation φ.clauses[j.val]) + C a := by
  apply compiledPoly_substitution_ne_sheet_add_C M n hn htb hns _ _ (i := ⟨0, hφ⟩) (Finset.mem_univ _)
  simp only [SignedCoupledSheetSemantics.violation]
  exact mul_ne_zero (mul_ne_zero (falseLiteral_ne_zero _) (falseLiteral_ne_zero _))
    (falseLiteral_ne_zero _)

/-- In particular no polynomial substitution gives the full signed sheet exactly. -/
theorem compiledPoly_substitution_ne_signed_sheet (M : TuringMachine.DTM)
    (n : Nat) (hn : 2 ≤ n) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (φ : SignedThreeCNF) (hφ : 0 < φ.clauses.length)
    (g : Fin n → MvPolynomial (Fin φ.clauses.length) (MvPolynomial (Fin φ.numVars) ℚ)) :
    eval₂Hom (C.comp C) g (compiledPoly (cook_levin_compilation M n hn htb hns)) ≠
      GodMoveSelectorRows.sheet Finset.univ
        (fun j : Fin φ.clauses.length => SignedCoupledSheetSemantics.violation φ.clauses[j.val]) := by
  simpa using compiledPoly_substitution_ne_signed_sheet_add_C M n hn htb hns φ hφ g 0

end PallLean.Paper93.DeepMath.PathB.GodMoveProductProjection

#print axioms PallLean.Paper93.DeepMath.PathB.GodMoveProductProjection.compiledPoly_substitution_ne_signed_sheet
