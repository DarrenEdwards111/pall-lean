import PallLean.BinomialBound2
import PallLean.SPDPDefs
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

/-!
# A lower bound from shifting one nonzero derivative

Definition 52 of the desktop paper (p. 203) allows shifts by every monomial
of degree at most `ℓ`. In the ordinary polynomial ring, multiplying the
degree-`ℓ` monomials by a fixed nonzero derivative preserves linear independence.
These rows alone contribute a binomial lower bound to `SPDP.spdpRank`.

The argument uses all variables for the shifts and uses injectivity of
multiplication before any projection. Restricting the shifts to the variables
of the derivative or applying a multilinear projection requires a separate
rank argument.
-/

namespace SPDP

open MvPolynomial

/-- Homogeneous shifts of one nonzero derivative give independent SPDP rows. -/
theorem choose_le_spdpRank_of_iterDerivList_ne_zero {F : Type*} [Field F]
    {n ℓ : ℕ} (p : MvPolynomial (Fin n) F) (S : List (Fin n))
    (hderiv : iterDerivList S p ≠ 0) :
    (n + ℓ - 1).choose ℓ ≤ spdpRank S.length ℓ p := by
  classical
  let exponents := Sym.equivNatSum (Fin n) ℓ
  let shift (i : Sym (Fin n) ℓ) := monomial (exponents i).val (1 : F)
  have hinj : Function.Injective (fun i => (exponents i).val) :=
    Subtype.val_injective.comp exponents.injective
  have hshift : LinearIndependent F shift :=
    (basisMonomials (Fin n) F).linearIndependent.comp _ hinj
  let mulDeriv := LinearMap.mulRight F (iterDerivList S p)
  have hmul : Function.Injective mulDeriv :=
    fun _ _ heq => mul_right_cancel₀ hderiv heq
  let row (i : Sym (Fin n) ℓ) : spdpSubspace S.length ℓ p :=
    ⟨mulDeriv (shift i), Submodule.subset_span ⟨S, shift i, rfl,
      (totalDegree_monomial_le _ _).trans (exponents i).property.le, rfl⟩⟩
  have hrow : LinearIndependent F row :=
    (hshift.map' mulDeriv (LinearMap.ker_eq_bot.mpr hmul)).of_comp
      (spdpSubspace S.length ℓ p).subtype
  simpa only [Sym.card_sym_eq_choose, Fintype.card_fin] using hrow.fintype_card_le_finrank

/-- At logarithmic shift degree a single surviving derivative already
gives a rank bound whose exponent grows with the number of variables. -/
theorem logScale_le_spdpRank_of_iterDerivList_ne_zero {F : Type*} [Field F]
    {n : ℕ} (hn : 2 ^ 20 ≤ n) (p : MvPolynomial (Fin n) F) (S : List (Fin n))
    (hderiv : iterDerivList S p ≠ 0) :
    n ^ (Nat.log 2 n / 4) ≤ spdpRank S.length (Nat.log 2 n) p := by
  calc
    n ^ (Nat.log 2 n / 4) ≤ (n / 30).choose (Nat.log 2 n) :=
      BinomialBound.binomial_lower_bound_concrete n hn
    _ ≤ (n + Nat.log 2 n - 1).choose (Nat.log 2 n) :=
      Nat.choose_le_choose _ (by omega)
    _ ≤ spdpRank S.length (Nat.log 2 n) p :=
      choose_le_spdpRank_of_iterDerivList_ne_zero p S hderiv

#print axioms choose_le_spdpRank_of_iterDerivList_ne_zero
#print axioms logScale_le_spdpRank_of_iterDerivList_ne_zero

end SPDP
