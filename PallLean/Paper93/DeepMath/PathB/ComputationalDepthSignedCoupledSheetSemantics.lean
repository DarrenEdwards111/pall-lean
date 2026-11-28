import PallLean.Paper93.DeepMath.PathB.ComputationalDepthSignedThreeCNFModel

/-!
# Boolean acceptance semantics of the coupled clause sheet

The manuscript's Definition 38 uses a product of factors `1 − z_C V_C²`,
where `V_C` indicates a violated clause. Here each factor is a polynomial
over ℚ and the variables receive a Boolean assignment. Activating every
selector gives a characteristic polynomial for satisfying assignments.
-/

noncomputable section

namespace PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

open MvPolynomial

/-- Embed a Boolean assignment coordinate into ℚ. -/
def bit (b : Bool) : ℚ := if b then 1 else 0

/-- The indicator that a signed literal is false, on the Boolean cube. -/
def falseLiteral {n : Nat} : SignedLiteral n → MvPolynomial (Fin n) ℚ
  | .pos i => 1 - X i
  | .neg i => X i

/-- A clause is violated when all three literals are false. -/
def violation {n : Nat} (c : SignedClause3 n) : MvPolynomial (Fin n) ℚ :=
  falseLiteral c.lit1 * falseLiteral c.lit2 * falseLiteral c.lit3

private theorem eval_falseLiteral {n : Nat} (l : SignedLiteral n) (σ : Fin n → Bool) :
    eval (bit ∘ σ) (falseLiteral l) = if l.eval σ then 0 else 1 := by
  cases l with
  | pos i => cases h : σ i <;> simp [falseLiteral, SignedLiteral.eval, bit, h]
  | neg i => cases h : σ i <;> simp [falseLiteral, SignedLiteral.eval, bit, h]

theorem eval_violation {n : Nat} (c : SignedClause3 n) (σ : Fin n → Bool) :
    eval (bit ∘ σ) (violation c) = if c.eval σ then 0 else 1 := by
  simp only [violation, map_mul, eval_falseLiteral, SignedClause3.eval]
  by_cases h₁ : c.lit1.eval σ = true <;> by_cases h₂ : c.lit2.eval σ = true <;>
    by_cases h₃ : c.lit3.eval σ = true <;> simp [h₁, h₂, h₃]

/-- Product sheet after assigning a rational selector to each clause occurrence. -/
def sheet (φ : SignedThreeCNF) (z : Fin φ.clauses.length → ℚ) :
    MvPolynomial (Fin φ.numVars) ℚ :=
  ∏ i, (1 - C (z i) * (violation φ.clauses[i.val]) ^ 2)

/-- Evaluation of the sheet at a Boolean assignment with every selector active. -/
def activeValue (φ : SignedThreeCNF) (σ : Fin φ.numVars → Bool) : ℚ :=
  eval (bit ∘ σ) (sheet φ (fun _ => 1))

/-- The all-active sheet is exactly the Boolean truth indicator, including for
a formula with zero clauses. -/
theorem activeValue_eq (φ : SignedThreeCNF) (σ : Fin φ.numVars → Bool) :
    activeValue φ σ = if φ.clauses.all (fun c => c.eval σ) then 1 else 0 := by
  classical
  simp only [activeValue, sheet, map_prod, map_sub, map_one, one_mul,
    map_pow, eval_violation]
  by_cases hall : φ.clauses.all (fun c => c.eval σ) = true
  · rw [if_pos hall]
    apply Finset.prod_eq_one
    intro i _
    simp [List.all_eq_true.mp hall _ (List.getElem_mem _)]
  · rw [if_neg hall]
    obtain ⟨c, hc, hbad⟩ : ∃ c ∈ φ.clauses, c.eval σ ≠ true := by
      simpa [List.all_eq_true] using hall
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin φ.clauses.length))
    simp [hbad]

theorem satisfiable_iff_exists_active_one (φ : SignedThreeCNF) :
    φ.IsSatisfiable ↔ ∃ σ, activeValue φ σ = 1 := by
  simp [SignedThreeCNF.IsSatisfiable, activeValue_eq, SignedClause3.Satisfied,
    List.all_eq_true]

/-- Every assignment makes the all-active product zero on an unsatisfiable formula. -/
theorem activeValue_zero_of_unsatisfiable {φ : SignedThreeCNF} (h : ¬ φ.IsSatisfiable)
    (σ : Fin φ.numVars → Bool) : activeValue φ σ = 0 := by
  have hn : ¬ φ.clauses.all (fun c => c.eval σ) = true :=
    fun hall => h ⟨σ, List.all_eq_true.mp hall⟩
  simp [activeValue_eq, hn]

/-- A zero test for SAT can instead be performed on the complementary sheet. -/
theorem satisfiable_iff_exists_one_sub_active_zero (φ : SignedThreeCNF) :
    φ.IsSatisfiable ↔ ∃ σ, 1 - activeValue φ σ = 0 := by
  rw [satisfiable_iff_exists_active_one]
  exact exists_congr fun _ => eq_comm.trans sub_eq_zero.symm

/-- The signed contradiction has a zero on every assignment with all selectors
active. In particular it refutes the existential zero criterion on page 171,
even when unrestricted selector choices are permitted. -/
theorem unsatisfiable_with_sheet_zero :
    ¬ signedContradictionFormula.IsSatisfiable ∧
      ∃ (σ : Fin signedContradictionFormula.numVars → Bool)
        (z : Fin signedContradictionFormula.clauses.length → ℚ),
        eval (bit ∘ σ) (sheet signedContradictionFormula z) = 0 := by
  refine ⟨signedContradictionFormula_unsatisfiable, fun _ => false, fun _ => 1, ?_⟩
  change activeValue signedContradictionFormula (fun _ => false) = 0
  exact activeValue_zero_of_unsatisfiable signedContradictionFormula_unsatisfiable _

end PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics

#print axioms PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics.satisfiable_iff_exists_active_one
#print axioms PallLean.Paper93.DeepMath.PathB.SignedCoupledSheetSemantics.unsatisfiable_with_sheet_zero
