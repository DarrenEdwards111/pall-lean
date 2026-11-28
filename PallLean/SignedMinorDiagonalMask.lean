import PallLean.SignedTseitinRankCriterion

/-!
# Diagonal projection on the signed coefficient matrix

One fixed linear map retains every diagonal entry. Its matrix input may
have rank one even when its output has full rank. The number of ordinary
two-sided matrix products needed to implement the projection on *all*
matrices is exactly the number of coordinates.
-/

namespace SignedMinorDiagonalMask

open Matrix SignedTseitinRankCriterion PallLean.SignedTranslatedSheetMinor
open scoped Matrix

variable {I : Type*} [DecidableEq I]

/-- The pair of row and column indices determines whether the entry survives. -/
def retainDiagonal : Matrix I I ℚ →ₗ[ℚ] Matrix I I ℚ :=
  (Matrix.diagonalLinearMap I ℚ ℚ).comp (Matrix.diagLinearMap I ℚ ℚ)

theorem retain_idempotent (X : Matrix I I ℚ) :
    retainDiagonal (retainDiagonal X) = retainDiagonal X := by
  change diagonal (diag (diagonal X.diag)) = diagonal X.diag
  simp

/-- On the signed family the projection of a rank-at-most-one matrix is
the actual unnormalized minor, including its signed coefficients. Removing
the diagonal instead sends that same minor to zero. -/
theorem common_minor_mask (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let A := commonMinor n hn heven
    (∃ X, X.rank ≤ 1 ∧ retainDiagonal X = A) ∧ A - retainDiagonal A = 0 := by
  intro A
  have fixed : retainDiagonal A = A := by
    ext i j
    change diagonal A.diag i j = A i j
    by_cases h : i = j
    · subst j
      simp
    · have support : A i j ≠ 0 ↔ i = j := by
        simpa only [Subtype.ext_iff] using projected_entry_ne_zero_iff _ _
          (commonPacking_disjoint n hn heven) i.val j.val (i.property.trans j.property.symm)
      simp [h, not_not.mp (mt support.mp h)]
  refine ⟨⟨vecMulVec A.diag (fun _ => 1), rank_vecMulVec_le _ _, ?_⟩, by rw [fixed, sub_self]⟩
  change diagonal _ = A
  simpa [Matrix.diag, Matrix.vecMulVec] using fixed

/-- The exact length of a representation of the diagonal projection as a
sum of maps `X ↦ L X R`. The factors may be arbitrary square matrices. -/
theorem two_sided_terms_iff [Fintype I] {J : Type*} [Fintype J] :
    (∃ L R : J → Matrix I I ℚ, ∀ X, retainDiagonal X = ∑ a, L a * X * R a) ↔
      Fintype.card I ≤ Fintype.card J := by
  classical
  constructor
  · rintro ⟨L, R, h⟩
    let v : I → ℚ := fun _ => 1
    let B : Matrix I J ℚ := fun i a => (L a *ᵥ v) i
    let C : Matrix J I ℚ := fun a j => (v ᵥ* R a) j
    have test := h (vecMulVec v v)
    have left : retainDiagonal (vecMulVec v v) = (1 : Matrix I I ℚ) := by
      change diagonal (fun _ : I => (1 : ℚ) * 1) = 1
      simp
    rw [left] at test
    have factor : (1 : Matrix I I ℚ) = B * C := by
      rw [test]
      ext i j
      simp [Matrix.sum_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.vecMulVec_apply, Matrix.mul_apply, B, C]
    rw [← Matrix.rank_one (R := ℚ) (n := I), factor]
    exact (Matrix.rank_mul_le_left B C).trans B.rank_le_card_width
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    let P (a : J) : Matrix I I ℚ := diagonal (fun i => if e i = a then 1 else 0)
    refine ⟨P, P, fun X => ?_⟩
    ext i j
    change diagonal X.diag i j = _
    simp only [Matrix.sum_apply, P, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_mul,
      mul_ite, one_mul, zero_mul, mul_one, mul_zero]
    by_cases hij : i = j <;> simp_all [e.injective.eq_iff]

/-- At the signed minor's coordinates the minimum number of terms is its
full coefficient rank. -/
theorem common_minor_terms_iff (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) (r : ℕ) :
    let K := KSets (n / 30) (Nat.log 2 n)
    (∃ L R : Fin r → Matrix K K ℚ, ∀ X, retainDiagonal X = ∑ a, L a * X * R a) ↔
      (commonMinor n hn heven).rank ≤ r := by
  dsimp only
  rw [two_sided_terms_iff, commonMinor_rank]
  simp [KSets]

end SignedMinorDiagonalMask

#print axioms SignedMinorDiagonalMask.common_minor_mask
#print axioms SignedMinorDiagonalMask.two_sided_terms_iff
#print axioms SignedMinorDiagonalMask.common_minor_terms_iff
