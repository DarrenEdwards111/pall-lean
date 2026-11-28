import PallLean.SymmetricPower
import PallLean.MultilinearSPDP

namespace SymmetricPower

open MvPolynomial MultilinearSPDP

/-- A shift by the squarefree monomial on `S` isolates its own column
among squarefree columns of the same degree. Its diagonal entry reads
the constant coefficient of the shifted polynomial. -/
theorem coeff_mlProj_tagMonomial_shift {n : ℕ} {R : Type*} [CommRing R]
    (S T : Finset (Fin n)) (hcard : S.card = T.card)
    (c : R) (p : MvPolynomial (Fin n) R) :
    coeff (tagMonomial T) (mlProj (monomial (tagMonomial S) c * p)) =
      if S = T then c * coeff 0 p else 0 := by
  rw [coeff_mlProj_of_isMultilinear_mono _ _ (tagMonomial_isMultilinear T),
    coeff_monomial_mul']
  by_cases hST : S = T
  · subst T
    simp
  · have hnot : ¬ tagMonomial S ≤ tagMonomial T := by
      intro hle
      apply hST
      apply Finset.eq_of_subset_of_card_le _ hcard.ge
      intro i hi
      by_contra hout
      have h := hle i
      simp [tagMonomial_apply, hi, hout] at h
    simp [hST, hnot]

end SymmetricPower

namespace MultilinearSPDP

open MvPolynomial SPDP

/-- Every column containing a squared variable vanishes throughout the
projected row space, including arbitrary linear combinations of its rows. -/
theorem coeff_eq_zero_of_mem_mlBlockedSpdpSubspace_of_sq {n : ℕ} {R : Type*}
    [CommRing R] {B : BlockPartition n} {κ ℓ : ℕ} {p q : MvPolynomial (Fin n) R}
    (hq : q ∈ mlBlockedSpdpSubspace B κ ℓ p) (α : Fin n →₀ ℕ)
    (hsq : ∃ i, 2 ≤ α i) : coeff α q = 0 := by
  classical
  obtain ⟨r, _, rfl⟩ := Submodule.mem_map.mp (mlBlockedSpdpSubspace_le_map B κ ℓ p hq)
  obtain ⟨i, hi⟩ := hsq
  have hn (h : Finsupp.IsMultilinear α) : False := by
    have := h i
    omega
  change (Finsupp.filter (fun e => Finsupp.IsMultilinear e) r) α = 0
  rw [Finsupp.filter_apply, if_neg hn]

end MultilinearSPDP
