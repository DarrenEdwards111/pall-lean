import PallLean.CookLevinSeparatedDerivative
import PallLean.SPDPOwnSupportCoeff
import PallLean.SPDPOwnSupportRow

/-!
# An identity minor in the canonical compiler's shifted derivative matrix

Index the rows and columns by sets of equally many first-of-block variables.
Shift each mixed derivative by the product of its own variables. At a column
of the same degree, this shift survives only on its own support. The compiler's
Booleanity factors determine the diagonal sign, independently of the machine.
-/

namespace CookLevinShiftedIdentityMinor

open MvPolynomial MultilinearSPDP SymmetricPower PaperFaithfulSeparation GodMoveReal

variable (M : TuringMachine.DTM) {n : ℕ} (hn : 2 ≤ n)
  (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)

/-- Entries of the normalized coefficient minor, with the compiler and its
derivative variables fixed before selecting the columns. -/
theorem coeff_row (κ : ℕ) (S T : fobFamily n κ) :
    coeff (tagMonomial T.val) (ownSupportRow
      (compiledPoly (cook_levin_compilation M n hn htb hns)) S.val ((-1 : ℚ) ^ κ)) =
        if S = T then 1 else 0 := by
  have hS := fobFamily_mem_card n κ S.val S.property
  have hT := fobFamily_mem_card n κ T.val T.property
  rw [ownSupportRow, coeff_mlProj_tagMonomial_shift _ _ (hS.trans hT.symm),
    CookLevinSeparatedDerivative.coeff_zero_iterDeriv_compiledPoly M hn htb hns S.val
      (fobFamily_mem_fob n κ S.val S.property), hS, ← mul_pow]
  by_cases heq : S = T
  · subst T
    simp
  · simp only [if_neg heq, if_neg (fun h => heq (Subtype.ext h))]

/-- There is a binomial-sized identity minor for every derivative order,
as soon as the allowed shift degree is at least that order. -/
theorem choose_le_compiled_rank (κ ℓ : ℕ) (hshift : κ ≤ ℓ) :
    (n / 3).choose κ ≤ mlBlockedSpdpRank
      (cook_levin_compilation M n hn htb hns).partition κ ℓ
      (compiledPoly (cook_levin_compilation M n hn htb hns)) := by
  classical
  let C := cook_levin_compilation M n hn htb hns
  let row (S : fobFamily n κ) : mlBlockedSpdpSubspace C.partition κ ℓ (compiledPoly C) :=
    ⟨ownSupportRow (compiledPoly C) S.val ((-1 : ℚ) ^ κ),
      ownSupportRow_fob_mem M n hn htb hns κ ℓ hshift _ S.val S.property _⟩
  have hli : LinearIndependent ℚ row := by
    rw [linearIndependent_iff']
    intro s w hzero i hi
    let read := (MvPolynomial.lcoeff ℚ (tagMonomial i.val)).comp
      (mlBlockedSpdpSubspace C.partition κ ℓ (compiledPoly C)).subtype
    have hentry (j : fobFamily n κ) : read (row j) = if j = i then 1 else 0 :=
      coeff_row M hn htb hns κ j i
    have h := congrArg read hzero
    simpa [map_sum, map_smul, hentry, Finset.sum_ite_eq', hi] using h
  simpa only [Fintype.card_coe, fobFamily_card] using hli.fintype_card_le_finrank

/-- At logarithmic order this same minor outgrows each fixed power, including
for a fixed machine compiling a trivial language. -/
theorem pow_lt_compiled_rank (d : ℕ) (hscale : 2 ^ 20 ≤ n)
    (hdegree : 4 * (d + 1) ≤ Nat.log 2 n) :
    n ^ d < mlBlockedSpdpRank (cook_levin_compilation M n hn htb hns).partition
      (Nat.log 2 n) (Nat.log 2 n) (compiledPoly (cook_levin_compilation M n hn htb hns)) := by
  calc
    n ^ d < n ^ (Nat.log 2 n / 4) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ ≤ (n / 30).choose (Nat.log 2 n) := BinomialBound.binomial_lower_bound_concrete n hscale
    _ ≤ (n / 3).choose (Nat.log 2 n) := Nat.choose_le_choose _ (by omega)
    _ ≤ _ := choose_le_compiled_rank M hn htb hns _ _ le_rfl

end CookLevinShiftedIdentityMinor

#print axioms CookLevinShiftedIdentityMinor.coeff_row
#print axioms CookLevinShiftedIdentityMinor.pow_lt_compiled_rank
