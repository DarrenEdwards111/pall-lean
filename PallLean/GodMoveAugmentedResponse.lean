import PallLean.Step4Compiler
import PallLean.CookLevinBooleanLanguage
import PallLean.GodMoveSignedUnitTranslations

/-!
# Responses of the additively separated tableau in §34.1 and Lemma 224

In the paper's instrumented polynomial the clause sheet and the tableau
residual use disjoint variables. Freezing the latter adds the same constant
to every sheet evaluation. The parameter `R` below is an actual polynomial
in the tableau variables; renaming it enforces that disjointness.
-/

namespace GodMoveAugmentedResponse

open MvPolynomial Matrix PaperFaithfulCompilation Step4Compiler.Step235
open GodMoveShiftMoment GodMoveSignedUnitTranslations GodMoveBooleanSheetDegree
open PallLean.Paper93.DeepMath.PathB SignedCoupledSheetSemantics

variable {m n : ℕ}

/-- Evaluate the paper's existing augmented polynomial with the residual
variables frozen at `v` and the sheet variables set to `u`. -/
noncomputable def frozen (Q : MvPolynomial (Fin m) ℚ) (R : MvPolynomial (Fin n) ℚ)
    (v : Fin n → ℚ) (u : Fin m → ℚ) : ℚ :=
  let σ : UVSplit := ⟨m, n⟩
  eval (Fin.addCases u v)
    (PLemma224_poly σ Q (rename σ.inlV R))

theorem frozen_eq (Q : MvPolynomial (Fin m) ℚ) (R : MvPolynomial (Fin n) ℚ)
    (v : Fin n → ℚ) (u : Fin m → ℚ) :
    frozen Q R v u = eval u Q + eval v R := by
  let σ : UVSplit := ⟨m,n⟩
  have hu : Fin.addCases u v ∘ σ.inlU = u := by
    funext i
    change Fin.addCases (motive := fun _ => ℚ) u v (Fin.castAdd n i) = _
    simp
  have hv : Fin.addCases u v ∘ σ.inlV = v := by
    funext i
    change Fin.addCases (motive := fun _ => ℚ) u v (Fin.natAdd m i) = _
    simp
  change eval (Fin.addCases u v) (rename σ.inlU Q + rename σ.inlV R) = _
  rw [map_add]
  exact congrArg₂ (· + ·) ((eval_rename σ.inlU _ Q).trans (congrArg (fun a => eval a Q) hu))
    ((eval_rename σ.inlV _ R).trans (congrArg (fun a => eval a R) hv))

/-- Every zero-sum observation of the frozen tableau has exactly the same
value on the extracted target, for any choice of sample points. -/
theorem centered_moment {X : Type*} [Fintype X] (w : X → ℚ) (zeroSum : ∑ x, w x = 0)
    (points : X → Fin m → ℚ) (Q : MvPolynomial (Fin m) ℚ)
    (R : MvPolynomial (Fin n) ℚ) (v : Fin n → ℚ) :
    dotProduct w (fun x => frozen Q R v (points x)) = dotProduct w (fun x => eval (points x) Q) := by
  simp [dotProduct, frozen_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, zeroSum]

/-- All binary shifts of the actual signed-unit sheet in the augmented
polynomial, on the same cube before and after freezing the residual. -/
noncomputable def unitResponses (m : ℕ) (R : MvPolynomial (Fin n) ℚ) (v : Fin n → ℚ) :
    Matrix (Cube m) (Cube m) ℚ := fun e x =>
  frozen (sheet (units m) (fun _ => 1)) R v (fun i => bit (x i) + bit (e i))

theorem unit_response_moment (R : MvPolynomial (Fin n) ℚ) (v : Fin n → ℚ)
    (w : Cube m → ℚ) (e : Cube m) :
    dotProduct w ((unitResponses m R v).row e) = w (complement e) + (∑ x, w x) * eval v R := by
  have entry (x : Cube m) :
      (unitResponses m R v).row e x = unitRow (bit ∘ e) x + eval v R :=
    frozen_eq _ _ _ _
  calc
    _ = dotProduct w (unitRow (bit ∘ e)) + (∑ x, w x) * eval v R := by
      simp only [dotProduct, entry, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by rw [moment_unitRow]

/-- The only offset at which a nonzero common annihilator could exist
is the negative reciprocal of the number of sample points. -/
theorem unit_annihilator_zero (R : MvPolynomial (Fin n) ℚ) (v : Fin n → ℚ)
    (offset : 1 + (2^m : ℚ) * eval v R ≠ 0) (w : Cube m → ℚ)
    (kills : ∀ e, dotProduct w ((unitResponses m R v).row e) = 0) : w = 0 := by
  let s := ∑ x, w x
  have point (x : Cube m) : w x = -(s * eval v R) := by
    have h := kills (complement x)
    rw [unit_response_moment] at h
    have negneg : complement (complement x) = x := by funext i; simp [complement]
    rw [negneg] at h
    exact eq_neg_of_add_eq_zero_left h
  have sum : s = (2^m : ℚ) * -(s * eval v R) := by
    calc
      s = ∑ _x : Cube m, -(s * eval v R) := Finset.sum_congr rfl (fun x _ => point x)
      _ = _ := by simp [Cube]
  have hz : s * (1 + (2^m : ℚ) * eval v R) = 0 := by linarith only [sum]
  have hs := (mul_eq_zero.mp hz).resolve_right offset
  funext x
  simp [point x, hs]

theorem rank_unit_responses (m : ℕ) (R : MvPolynomial (Fin n) ℚ) (v : Fin n → ℚ)
    (offset : 1 + (2^m : ℚ) * eval v R ≠ 0) : (unitResponses m R v).rank = 2^m := by
  let A := unitResponses m R v
  have kernel : A.mulVecLin.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    change w = 0
    apply unit_annihilator_zero R v offset
    intro e
    rw [dotProduct_comm]
    exact congrFun (LinearMap.mem_ker.mp hw) e
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp kernel)
  simpa [Cube] using A.rank_of_isUnit hu

open TuringMachine PaperFaithfulSeparation SignedThreeCNFBitCodec

/-- With the Turing-machine sum of squared local violations as the residual,
every rational pin gives full rank, for every clock exponent and every local
constraint list. -/
theorem rank_with_violation_residual (m : ℕ) (M : DTM) (n κ : ℕ)
    (cs : List (TuringMachine.LocalConstraint M n κ ℚ)) (v : Fin (numVars M n κ) → ℚ) :
    (unitResponses m (violationPoly ℚ M n κ cs) v).rank = 2^m := by
  apply rank_unit_responses
  have nonneg : 0 ≤ eval v (violationPoly ℚ M n κ cs) := by
    induction cs with
    | nil => simp [violationPoly]
    | cons c cs ih =>
      simpa only [violationPoly, List.map_cons, List.sum_cons, map_add, map_mul] using
        add_nonneg (mul_self_nonneg (eval v c.poly)) ih
  positivity

/-- Any supported machine's canonical compiled polynomial may be inserted as
the residual. At every Boolean tableau pin its value is zero or one, so the
full rank statement survives on the augmented signed-unit family. -/
theorem rank_with_compiled_residual (m : ℕ) (M : DTM) (n : ℕ) (hn : 2 ≤ n)
    (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ n) (p : Fin n → Bool) :
    (unitResponses m (compiledPoly (cook_levin_compilation M n hn ht hs)) (bit ∘ p)).rank = 2^m := by
  classical
  apply rank_unit_responses
  have val := CookLevinBooleanLanguage.eval_compiled M n hn ht hs p
  have hnneg : 0 ≤ eval (bit ∘ p) (compiledPoly (cook_levin_compilation M n hn ht hs)) := by
    simpa only [val] using
      (show (0 : ℚ) ≤ (if CookLevinBooleanLanguage.pathIndependent p then 1 else 0) by split <;> norm_num)
  positivity

/-- In particular, use the repository's canonical compiled polynomial as
the disjoint residual and freeze it at a legal nonempty signed CNF encoding.
Every augmented response then agrees pointwise with the chosen sheet. -/
theorem compiled_signed_response (M : DTM) (φ : SignedThreeCNF) (hφ : φ.clauses ≠ [])
    (hn : 2 ≤ (encode φ).length) (ht : M.timeBound ≤ 4) (hs : M.numStates ≤ (encode φ).length)
    (Q : MvPolynomial (Fin m) ℚ) (u : Fin m → ℚ) :
    frozen Q (compiledPoly (cook_levin_compilation M (encode φ).length hn ht hs))
      (bit ∘ (encode φ).get) u = eval u Q := by
  rw [frozen_eq]
  exact (congrArg (eval u Q + ·)
    (CookLevinBooleanLanguage.eval_nonempty_signed_code M φ hφ hn ht hs)).trans (add_zero _)

/-- On the same arbitrary sample points, a space containing the augmented
response at a signed input pin also contains the exact hard target. -/
theorem target_mem_of_compiled_response {X : Type*} (M : DTM) (φ : SignedThreeCNF)
    (hφ : φ.clauses ≠ []) (hn : 2 ≤ (encode φ).length) (ht : M.timeBound ≤ 4)
    (hs : M.numStates ≤ (encode φ).length) (Q : MvPolynomial (Fin m) ℚ)
    (points : X → Fin m → ℚ) (W : Submodule ℚ (X → ℚ))
    (covered : (fun x => frozen Q (compiledPoly (cook_levin_compilation M (encode φ).length hn ht hs))
      (bit ∘ (encode φ).get) (points x)) ∈ W) :
    (fun x => eval (points x) Q) ∈ W := by
  exact (congrArg (· ∈ W) (funext (fun x => compiled_signed_response M φ hφ hn ht hs Q (points x)))).mp covered

end GodMoveAugmentedResponse

#print axioms GodMoveAugmentedResponse.centered_moment
#print axioms GodMoveAugmentedResponse.unit_annihilator_zero
#print axioms GodMoveAugmentedResponse.rank_with_compiled_residual
#print axioms GodMoveAugmentedResponse.rank_with_violation_residual
#print axioms GodMoveAugmentedResponse.compiled_signed_response
#print axioms GodMoveAugmentedResponse.target_mem_of_compiled_response
