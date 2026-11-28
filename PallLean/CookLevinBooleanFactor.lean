import PallLean.CookLevinDefs

/-!
# Booleanity factors under polynomial substitution

The product Cook–Levin compiler includes the constraint `Xᵢ(1−Xᵢ)` for
every source variable. Its complementary factor divides the compiled
polynomial and therefore survives as a divisor under polynomial substitution.
-/

namespace PaperFaithfulSeparation

open MvPolynomial

/-- Each source coordinate contributes a mandatory quadratic factor to the
canonical product compiler. -/
theorem boolFactor_dvd_compiledPoly (M : TuringMachine.DTM) (n : ℕ) (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n) (i : Fin n) :
    (1 - X i * (1 - X i) : MvPolynomial (Fin n) ℚ) ∣
      compiledPoly (cook_levin_compilation M n hn htb hns) := by
  rw [compiledPoly_factored, boolConstraintFactors_eq]
  apply dvd_mul_of_dvd_left
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- If all images of the variables are constant polynomials, evaluating at
these images gives the constant polynomial of their ordinary evaluation. -/
theorem aeval_eq_C_eval_of_constants {R σ : Type*} [CommSemiring R]
    (q : MvPolynomial σ R) (f : σ → Polynomial R) (c : σ → R)
    (h : ∀ i, f i = Polynomial.C (c i)) :
    aeval f q = Polynomial.C (eval c q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, h, hp]

#print axioms boolFactor_dvd_compiledPoly
#print axioms aeval_eq_C_eval_of_constants

end PaperFaithfulSeparation
