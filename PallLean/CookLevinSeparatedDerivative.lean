import PallLean.CrossTermVanishing

/-!
# Constant term of a mixed derivative of the Cook–Levin product

Differentiating once in each of a set of first-of-block variables contributes
one factor of `-1` per derivative to the constant term. Every adjacency or
transition constraint touches a coordinate outside that set.
-/

namespace CookLevinSeparatedDerivative

open MvPolynomial SPDP SymmetricPower PaperFaithfulSeparation TuringMachine

theorem coeff_zero_iterDeriv_compiledPoly
    (M : DTM) {n : ℕ} (hn : 2 ≤ n) (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (S : Finset (Fin n)) (hS : ∀ v ∈ S, 3 ∣ v.val) :
    coeff 0 (iterDerivList S.toList (compiledPoly (cook_levin_compilation M n hn htb hns))) =
      (-1 : ℚ) ^ S.card := by
  have h := CrossTermVanishing.coeff_iterDeriv_compiledPoly_eq_boolFactor
    M hn htb hns S.toList ∅ S (by simp) (by simp) hS
  rw [← boolFactorDerivProd_eq_iterDerivList S, coeff_tagMonomial_boolFactorDerivProd_general] at h
  simpa [tagMonomial] using h

end CookLevinSeparatedDerivative

#print axioms CookLevinSeparatedDerivative.coeff_zero_iterDeriv_compiledPoly
