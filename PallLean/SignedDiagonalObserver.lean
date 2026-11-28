import Mathlib.Analysis.InnerProductSpace.PiL2
import PallLean.SignedTseitinRankCriterion

/-!
# A simultaneous diagonal test for signed SAT

There is one coordinate per Boolean assignment. A clause removes the
coordinates that falsify it. The commuting clause projections define an
operator with norm exactly zero or one according to satisfiability.
-/

namespace SignedDiagonalObserver

open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics

abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n → Bool)

/-- The all-active coupled sheet acting diagonally on assignment amplitudes. -/
def project (φ : SignedThreeCNF) (v : State φ.numVars) : State φ.numVars :=
  WithLp.toLp 2 fun σ => if φ.clauses.all (fun c => c.eval σ) then v σ else 0

theorem project_apply (φ : SignedThreeCNF) (v : State φ.numVars) (σ : Fin φ.numVars → Bool) :
    project φ v σ = if φ.clauses.all (fun c => c.eval σ) then v σ else 0 := rfl

theorem project_eq_sheet (φ : SignedThreeCNF) (v : State φ.numVars) (σ : Fin φ.numVars → Bool) :
    project φ v σ = (activeValue φ σ : ℝ) * v σ := by
  rw [project_apply, activeValue_eq]
  split <;> simp

/-- Concatenating clause lists composes their diagonal operators. -/
theorem project_append {n : ℕ} (a b : List (SignedClause3 n)) (v : State n) :
    project ⟨n, a ++ b⟩ v = project ⟨n, a⟩ (project ⟨n, b⟩ v) := by
  ext σ
  simp only [project_apply, List.all_append, Bool.and_eq_true]
  split_ifs <;> simp_all

theorem project_commute {n : ℕ} (a b : List (SignedClause3 n)) (v : State n) :
    project ⟨n, a⟩ (project ⟨n, b⟩ v) = project ⟨n, b⟩ (project ⟨n, a⟩ v) := by
  ext σ
  simp only [project_apply]
  split_ifs <;> rfl

theorem project_idempotent (φ : SignedThreeCNF) (v : State φ.numVars) :
    project φ (project φ v) = project φ v := by
  ext σ
  simp only [project_apply]
  split_ifs <;> rfl

private theorem contractive (φ : SignedThreeCNF) (v : State φ.numVars) :
    ‖project φ v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro σ _
  rw [project_apply]
  split_ifs <;> simp [sq_nonneg]

/-- Continuous linear map with its ordinary Euclidean operator norm. -/
noncomputable def operator (φ : SignedThreeCNF) : State φ.numVars →L[ℝ] State φ.numVars :=
  let f : State φ.numVars →ₗ[ℝ] State φ.numVars :=
    { toFun := project φ
      map_add' := by
        intro u v
        ext σ
        change project φ (u + v) σ = project φ u σ + project φ v σ
        simp only [project_apply]
        split_ifs <;> simp
      map_smul' := by
        intro a u
        ext σ
        change project φ (a • u) σ = a * project φ u σ
        simp only [project_apply]
        split_ifs <;> simp }
  f.mkContinuous 1 fun v => by simpa using contractive φ v

theorem operator_apply (φ : SignedThreeCNF) (v : State φ.numVars) :
    operator φ v = project φ v := rfl

theorem operator_zero_of_unsat {φ : SignedThreeCNF} (h : ¬φ.IsSatisfiable) :
    operator φ = 0 := by
  ext v σ
  change project φ v σ = 0
  rw [project_eq_sheet, activeValue_zero_of_unsatisfiable h]
  simp

/-- One fixed state suffices for every formula on these variables if all its
coordinates are nonzero. This test requires only nonvanishing of its image. -/
theorem survives_iff (φ : SignedThreeCNF) (v : State φ.numVars)
    (full : ∀ σ, v σ ≠ 0) : project φ v ≠ 0 ↔ φ.IsSatisfiable := by
  constructor
  · intro survives
    by_contra unsat
    apply survives
    rw [← operator_apply, operator_zero_of_unsat unsat]
    rfl
  · rintro ⟨σ, hs⟩ zero
    have hall := List.all_eq_true.mpr hs
    have hz := congrArg (fun w : State φ.numVars => w σ) zero
    exact full σ (by simpa [project_apply, hall] using hz)

/-- Illuminate every coordinate with amplitude one, independently of the input. -/
def allOnes (n : ℕ) : State n := WithLp.toLp 2 fun _ => 1

theorem allOnes_survives_iff (φ : SignedThreeCNF) :
    project φ (allOnes φ.numVars) ≠ 0 ↔ φ.IsSatisfiable :=
  survives_iff _ _ fun _ => one_ne_zero

/-- A satisfying basis assignment passes every clause filter. -/
theorem fixes_satisfying_assignment (φ : SignedThreeCNF) (σ : Fin φ.numVars → Bool)
    (hs : ∀ c ∈ φ.clauses, SignedClause3.Satisfied σ c) :
    operator φ (EuclideanSpace.single σ 1) = EuclideanSpace.single σ 1 := by
  have hall := List.all_eq_true.mpr hs
  ext τ
  rw [operator_apply, project_apply]
  by_cases hτσ : τ = σ
  · subst τ
    simp [hall]
  · simp [EuclideanSpace.single_apply, hτσ]

/-- A satisfying assignment supplies a unit vector fixed by the global projection. -/
theorem unit_fixed_of_sat {φ : SignedThreeCNF} (h : φ.IsSatisfiable) :
    ∃ v : State φ.numVars, ‖v‖ = 1 ∧ operator φ v = v := by
  obtain ⟨σ, hs⟩ := h
  exact ⟨EuclideanSpace.single σ 1, by simp, fixes_satisfying_assignment φ σ hs⟩

/-- After reading the whole formula, a correct signed SAT machine can select
a basis assignment by decision-to-search. Its projected norm is one on every
yes-instance and zero on every no-instance. The summed query clocks for this
choice are bounded by `SignedMachineVerifierSearch.total_query_clock`. -/
theorem recovered_state_norm (M : TuringMachine.DTM)
    (correct : SignedDTMDecidesSAT SignedThreeCNFBitCodec.encoding M) (φ : SignedThreeCNF) :
    let σ := (SignedMachineVerifierSearch.recover M φ).assignment
    ‖operator φ (EuclideanSpace.single σ 1)‖ =
      if SignedMachineVerifierSearch.query M φ then 1 else 0 := by
  dsimp only
  split_ifs with answer
  · have sat := (SignedMachineVerifierSearch.query_iff M correct φ).mp answer
    rw [fixes_satisfying_assignment φ _
      (SignedMachineVerifierSearch.recovered_satisfies M correct sat)]
    simp
  · have unsat : ¬ φ.IsSatisfiable :=
      fun hs => answer ((SignedMachineVerifierSearch.query_iff M correct φ).mpr hs)
    simp [operator_zero_of_unsat unsat]

/-- Testing whether anything survives requires no count of satisfying assignments.
The optimum defining the norm ranges over all unit inputs to the operator. -/
theorem operator_norm (φ : SignedThreeCNF) [Decidable φ.IsSatisfiable] :
    ‖operator φ‖ = if φ.IsSatisfiable then 1 else 0 := by
  split_ifs with h
  · obtain ⟨v, hnorm, fixed⟩ := unit_fixed_of_sat h
    apply le_antisymm
    · exact (operator φ).opNorm_le_bound zero_le_one
        (fun x => by simpa [operator_apply] using contractive φ x)
    · have bound := (operator φ).le_opNorm v
      simpa [fixed, hnorm] using bound
  · simp [operator_zero_of_unsat h]

theorem satisfiable_iff_operator_nonzero (φ : SignedThreeCNF) :
    φ.IsSatisfiable ↔ operator φ ≠ 0 := by
  classical
  rw [← norm_ne_zero_iff, operator_norm]
  split_ifs <;> simp_all

open NPWitness SignedTseitinDecision SignedTseitinOneBit

/-- The global projection distinguishes the one-sign neighbors whose selected
SPDP minors coincide. -/
theorem neighbor_operator_norms (n : ℕ) :
    ‖operator (signedFormula (tseitinAt n))‖ = 0 ∧ ‖operator (yesInstance n)‖ = 1 := by
  classical
  obtain ⟨_, hno, hyes⟩ := neighboring_answers n
  simp [operator_norm, hno, hyes]

open SignedTseitinRankCriterion

/-- The coefficient matrix of the diagonal test in the assignment basis. -/
noncomputable def assignmentDiagonal (φ : SignedThreeCNF) :
    Matrix (Fin φ.numVars → Bool) (Fin φ.numVars → Bool) ℚ :=
  Matrix.diagonal (activeValue φ)

/-- On the unsatisfiable family the semantic diagonal is identically zero
while the selected signed SPDP minor exceeds any fixed polynomial. Thus
extracting that minor from this diagonal cannot preserve a rank upper bound,
even if the extraction is chosen after the entire formula is known. -/
theorem zero_diagonal_large_minor (C d : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ hn : 100 ≤ n, ∀ heven : 2 ∣ n,
      assignmentDiagonal (signedFormula (tseitinAt n)) = 0 ∧
      C * inputLength n ^ d < (commonMinor n hn heven).rank := by
  obtain ⟨N, large⟩ := eventually_exceeds_polynomial C d
  refine ⟨N, fun n hnN hn heven => ⟨?_, large n hnN hn heven⟩⟩
  have zero := funext (activeValue_zero_of_unsatisfiable (signed_unsatisfiable n))
  simp [assignmentDiagonal, zero]

end SignedDiagonalObserver

#print axioms SignedDiagonalObserver.project_eq_sheet
#print axioms SignedDiagonalObserver.allOnes_survives_iff
#print axioms SignedDiagonalObserver.recovered_state_norm
#print axioms SignedDiagonalObserver.operator_norm
#print axioms SignedDiagonalObserver.neighbor_operator_norms
#print axioms SignedDiagonalObserver.zero_diagonal_large_minor
