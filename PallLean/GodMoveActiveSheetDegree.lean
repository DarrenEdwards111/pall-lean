import PallLean.Step4Compiler
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthGodMoveAffineDegree
import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedCoupledSheetSemantics
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Degree of the signed clause product after fixing selectors

Each nonzero selector contributes exactly six to ordinary total degree.
Consequently an affine extraction of the degree-twelve sum-of-squares compiler
cannot produce a signed sheet with three active clauses.
-/

namespace PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

open MvPolynomial

private theorem nonzero_of_degree_pos {n : ℕ} {p : MvPolynomial (Fin n) ℚ}
    (hp : 0 < p.totalDegree) : p ≠ 0 := by
  rintro rfl
  simp at hp

private theorem one_sub_degree {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (hp : 0 < p.totalDegree) : (1 - p).totalDegree = p.totalDegree := by
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt, totalDegree_neg]
  simpa only [totalDegree_one, totalDegree_neg] using hp

private theorem falseLiteral_degree {n : ℕ} (l : SignedLiteral n) :
    (falseLiteral l).totalDegree = 1 := by
  cases l with
  | pos i =>
    rw [falseLiteral, one_sub_degree (X i) (by rw [totalDegree_X]; decide), totalDegree_X]
  | neg i => simp [falseLiteral]

/-- A signed triple has a degree-three violation polynomial, including when
the same coordinate appears in more than one literal. -/
theorem violation_degree {n : ℕ} (c : SignedClause3 n) : (violation c).totalDegree = 3 := by
  have hn (l : SignedLiteral n) : falseLiteral l ≠ 0 :=
    nonzero_of_degree_pos (by rw [falseLiteral_degree]; decide)
  rw [violation, totalDegree_mul_of_isDomain (mul_ne_zero (hn _) (hn _)) (hn _),
    totalDegree_mul_of_isDomain (hn _) (hn _)]
  simp [falseLiteral_degree]

private theorem factor_degree {n : ℕ} (c : SignedClause3 n) {a : ℚ} (ha : a ≠ 0) :
    (1 - C a * violation c ^ 2).totalDegree = 6 := by
  have hv : violation c ≠ 0 := nonzero_of_degree_pos (by rw [violation_degree]; decide)
  have h : (C a * violation c ^ 2).totalDegree = 6 := by
    rw [totalDegree_mul_of_isDomain (by simpa using ha) (pow_ne_zero 2 hv), totalDegree_C,
      pow_two, totalDegree_mul_of_isDomain hv hv, violation_degree]
  rw [one_sub_degree _ (by omega), h]

/-- Ordinary total degree after fixing every selector, for arbitrary rational
selector values and without any hypothesis on shared or repeated literals. -/
theorem totalDegree_sheet (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ) :
    (sheet φ z).totalDegree = 6 * (Finset.univ.filter (fun i => z i ≠ 0)).card := by
  classical
  let f := fun i : Fin φ.clauses.length => 1 - C (z i) * violation φ.clauses[i.val] ^ 2
  have hf (i) : f i ≠ 0 := by
    by_cases hz : z i = 0
    · simp [f, hz]
    · exact nonzero_of_degree_pos (by dsimp [f]; rw [factor_degree _ hz]; decide)
  have h (s : Finset (Fin φ.clauses.length)) :
      (∏ i ∈ s, f i).totalDegree = 6 * (s.filter (fun i => z i ≠ 0)).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, totalDegree_mul_of_isDomain (hf _) (Finset.prod_ne_zero_iff.mpr
        (fun j _ => hf j)), ih]
      by_cases hz : z i = 0
      · simp [f, hz, Finset.filter_insert]
      · simp [f, factor_degree _ hz, hz, Finset.filter_insert, hi, Nat.mul_add]
        omega
  exact h Finset.univ

/-- A degree-bounded coordinate substitution followed by any deletion of
monomials has degree budget equal to the source degree times the coordinate
degree bound. Each active clause consumes six units of that budget. -/
theorem degree_required_for_sheet {ι : Type*} (P : MvPolynomial ι ℚ)
    (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ)
    (g : ι → MvPolynomial (Fin φ.numVars) ℚ) (d : ℕ) (hg : ∀ i, (g i).totalDegree ≤ d)
    (h : (sheet φ z).support ⊆ (aeval g P).support) :
    6 * (Finset.univ.filter (fun i => z i ≠ 0)).card ≤ P.totalDegree * d := by
  rw [← totalDegree_sheet]
  exact (totalDegree_le_of_support_subset h).trans
    (ACC0DegreeCompose.totalDegree_bind₁_le g P d hg)

/-- For the concrete SoS compiler, keeping `m` active clauses requires at
least one coordinate image of degree at least `⌈m / 2⌉`. -/
theorem activeClauses_le_twice_step232_coordinate_degree (M : TuringMachine.DTM) (n : ℕ)
    (hn : 2 ≤ n) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ)
    (g : (PaperFaithfulCompilation.cookLevinUVSplit M n).Idx → MvPolynomial (Fin φ.numVars) ℚ)
    (d : ℕ) (hg : ∀ i, (g i).totalDegree ≤ d)
    (h : (sheet φ z).support ⊆ (aeval g
      (Step4Compiler.Step232.PMn_extraction_faithful_SoS M n hn htb hns)).support) :
    (Finset.univ.filter (fun i => z i ≠ 0)).card ≤ 2 * d := by
  have hdeg := degree_required_for_sheet _ φ z g d hg h
  have hmax := Nat.mul_le_mul_right d
    (Step4Compiler.Step232.PMn_extraction_faithful_SoS_totalDegree M n hn htb hns)
  omega

/-- Even allowing a monomial projection after the affine map, three nonzero
selectors exclude extraction from the concrete degree-twelve SoS source. -/
theorem no_step232_affine_sheet (M : TuringMachine.DTM) (n : ℕ) (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ)
    (hz : 3 ≤ (Finset.univ.filter (fun i => z i ≠ 0)).card)
    (A : Matrix (PaperFaithfulCompilation.cookLevinUVSplit M n).Idx (Fin φ.numVars) ℚ)
    (b : (PaperFaithfulCompilation.cookLevinUVSplit M n).Idx → ℚ) :
    ¬ (sheet φ z).support ⊆ (aeval (GodMoveAffineDegree.affineCoordinate A b)
      (Step4Compiler.Step232.PMn_extraction_faithful_SoS M n hn htb hns)).support := by
  intro h
  have hdeg := activeClauses_le_twice_step232_coordinate_degree M n hn htb hns φ z _ 1
    (GodMoveAffineDegree.affineCoordinate_totalDegree_le_one A b) h
  omega

/-- The paper's implemented `T_Phi` on the SoS source obeys the same
obstruction for every instance index set. An affine map to the signed clause
coordinates and any subsequent monomial filter are both allowed. -/
theorem no_step232_TPhi_sheet (M : TuringMachine.DTM) (n : ℕ) (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (Φ : Finset (PaperFaithfulCompilation.cookLevinUVSplit M n).Idx)
    (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ)
    (hz : 3 ≤ (Finset.univ.filter (fun i => z i ≠ 0)).card)
    (A : Matrix (PaperFaithfulCompilation.cookLevinUVSplit M n).Idx (Fin φ.numVars) ℚ)
    (b : (PaperFaithfulCompilation.cookLevinUVSplit M n).Idx → ℚ) :
    ¬ (sheet φ z).support ⊆ (aeval (GodMoveAffineDegree.affineCoordinate A b)
      (Step4Compiler.T_Phi _ Φ
        (Step4Compiler.Step232.PMn_extraction_faithful_SoS M n hn htb hns))).support := by
  intro h
  have hdeg := degree_required_for_sheet _ φ z _ 1
    (GodMoveAffineDegree.affineCoordinate_totalDegree_le_one A b) h
  have hmax := (Step4Compiler.T_Phi_preserves_degree _ Φ _).trans
    (Step4Compiler.Step232.PMn_extraction_faithful_SoS_totalDegree M n hn htb hns)
  omega

end PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

#print axioms PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics.totalDegree_sheet
#print axioms PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics.activeClauses_le_twice_step232_coordinate_degree
#print axioms PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics.no_step232_affine_sheet
#print axioms PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics.no_step232_TPhi_sheet
