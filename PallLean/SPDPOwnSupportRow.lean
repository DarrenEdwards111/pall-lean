import PallLean.GodMoveReal

/-! # Shifted derivative rows supported on the derivative variables -/

namespace MultilinearSPDP

open MvPolynomial SPDP SymmetricPower

variable {n κ ℓ : ℕ} {R : Type*} [CommRing R]

/-- Shift a derivative by the squarefree monomial in precisely the
variables differentiated, with an arbitrary coefficient. -/
noncomputable def ownSupportRow (p : MvPolynomial (Fin n) R)
    (S : Finset (Fin n)) (a : R) : MvPolynomial (Fin n) R :=
  mlProj (monomial (tagMonomial S) a * iterDerivList S.toList p)

theorem ownSupportRow_mem (B : BlockPartition n) (p : MvPolynomial (Fin n) R)
    (S : Finset (Fin n)) (a : R) (hcard : S.card = κ) (hshift : κ ≤ ℓ)
    (hadm : isBlockAdmissible B S.toList) :
    ownSupportRow p S a ∈ mlBlockedSpdpSubspace B κ ℓ p := by
  classical
  have hsupp : (tagMonomial S).support = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [Finsupp.mem_support_iff, tagMonomial_apply, hi]
  refine Submodule.subset_span ⟨S.toList, monomial (tagMonomial S) a,
    by simpa using hcard, ?_, ?_, hadm, rfl⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    simp only [Finsupp.sum, hsupp, id_eq]
    calc
      ∑ i ∈ S, tagMonomial S i = ∑ _i ∈ S, 1 := by
        exact Finset.sum_congr rfl fun i hi => by simp [tagMonomial_apply, hi]
      _ ≤ ℓ := by simpa [hcard] using hshift
  · by_cases ha : a = 0
    · simp [ha]
    · simp [vars_monomial ha, hsupp]

/-- Choosing first-of-block coordinates in the canonical compilation gives
admissible rows for every member of the standard binomial family. -/
theorem ownSupportRow_fob_mem (M : TuringMachine.DTM) (n : ℕ) (hn : 2 ≤ n)
    (htb : M.timeBound ≤ 4) (hns : M.numStates ≤ n)
    (κ ℓ : ℕ) (hshift : κ ≤ ℓ) (p : MvPolynomial (Fin n) R)
    (S : Finset (Fin n)) (hS : S ∈ GodMoveReal.fobFamily n κ) (a : R) :
    ownSupportRow p S a ∈ mlBlockedSpdpSubspace
      (PaperFaithfulSeparation.cook_levin_compilation M n hn htb hns).partition κ ℓ p :=
  ownSupportRow_mem _ p S a (GodMoveReal.fobFamily_mem_card n κ S hS)
    hshift (GodMoveReal.fobFamily_mem_blockAdmissible n hn κ M htb hns S hS)

end MultilinearSPDP
