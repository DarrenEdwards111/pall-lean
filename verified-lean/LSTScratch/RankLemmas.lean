/-
  LST scratch — generic matrix-rank lemmas needed for the LST measure.
  Box-local, not part of any repository.  No `sorry`, no custom axioms.

  These are pure linear algebra; in the LST paper (Limaye–Srinivasan–Tavenas, FOCS 2021,
  §3 "relative rank") they are used silently:
  * rank subadditivity          — `relrk(f+g) ≤ relrk f + relrk g`,
  * rank of a Kronecker product — `relrk(f·g) = relrk f · relrk g` for disjoint blocks
    (we prove the `≤` direction, which is all the lower-bound argument needs),
  * rank under arbitrary row/column re-indexing (Mathlib `Matrix.rank_submatrix_le`).
-/
import Mathlib

open Matrix
open scoped Kronecker

namespace LST

variable {K : Type*} [Field K]

/-- **Rank factorisation.** Every matrix `A` over a field factors as `A = U * W` through
`Fin A.rank`.  Proof: take a basis of the column span (whose dimension *is* `A.rank` by
definition in Mathlib) and write each column in that basis. -/
theorem exists_rank_factorization {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    ∃ (U : Matrix m (Fin A.rank) K) (W : Matrix (Fin A.rank) n K), A = U * W := by
  classical
  set V : Submodule K (m → K) := Submodule.span K (Set.range A.col) with hV
  have hfin : Module.finrank K V = A.rank := (Matrix.cRank_toNat_eq_finrank A).symm
  let b : Module.Basis (Fin A.rank) K V := Module.finBasisOfFinrankEq K V hfin
  have hmem : ∀ j, A.col j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨Matrix.of fun i k => (b k : m → K) i,
          Matrix.of fun k j => b.repr ⟨A.col j, hmem j⟩ k, ?_⟩
  ext i j
  have h := b.sum_repr ⟨A.col j, hmem j⟩
  have h2 := congrArg (fun v : V => (v : m → K) i) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h2
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [show A i j = A.col j i from rfl, ← h2]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Rank of a Kronecker product is at most the product of the ranks.**
(LST use multiplicativity of relative rank for products over disjoint block sets; this is the
matrix half of it.)  Proof: factor `A = U W`, `B = U' W'`; then
`A ⊗ B = (U ⊗ U')(W ⊗ W')` (`Matrix.mul_kronecker_mul`), whose rank is at most the inner
dimension `rank A · rank B`. -/
theorem rank_kronecker_le {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  obtain ⟨U, W, hA⟩ := exists_rank_factorization A
  obtain ⟨U', W', hB⟩ := exists_rank_factorization B
  -- generalise the inner dimensions to avoid dependent-type rewriting problems
  generalize hr : A.rank = r at U W
  generalize hr' : B.rank = r' at U' W'
  have hk : A ⊗ₖ B = (U ⊗ₖ U') * (W ⊗ₖ W') := by
    rw [← Matrix.mul_kronecker_mul, ← hA, ← hB]
  calc (A ⊗ₖ B).rank = ((U ⊗ₖ U') * (W ⊗ₖ W')).rank := by rw [hk]
    _ ≤ (U ⊗ₖ U').rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r × Fin r') := Matrix.rank_le_card_width _
    _ = r * r' := by simp

/-- **Rank is subadditive** (not in this Mathlib snapshot as a matrix lemma).
Used for LST's `relrk(f + g) ≤ relrk f + relrk g`. -/
theorem rank_add_le' {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  calc Module.finrank K (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

/-- A matrix whose only possibly-nonzero row is row `r₀` has rank at most `1`.
(Used for: the coefficient matrix of a single set-multilinear monomial.) -/
theorem rank_le_one_of_rows_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n K) (r₀ : m) (h : ∀ r, r ≠ r₀ → ∀ c, A r c = 0) : A.rank ≤ 1 := by
  have := Matrix.rank_le_card_of_support_subset A {r₀} (by
    intro r hr
    by_contra hne
    apply hr
    funext c
    exact h r (by simpa using hne) c)
  simpa using this

/-- If `φ : m → n` is injective, the 0/1 matrix `[φ r = c]` has full row rank `|m|`.
(Used for full relative rank of the "hard" polynomial: its coefficient matrix is a partial
permutation matrix.)  Proof: `M * Mᵀ = 1`. -/
theorem rank_injective_pattern {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (φ : m → n) (hφ : Function.Injective φ) :
    (Matrix.of fun r c => if φ r = c then (1 : K) else 0).rank = Fintype.card m := by
  set M : Matrix m n K := Matrix.of fun r c => if φ r = c then (1 : K) else 0
  have hMMt : M * Mᵀ = 1 := by
    ext r r'
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (φ r)]
    · by_cases hr : r = r'
      · subst hr; simp
      · have : φ r' ≠ φ r := fun h => hr (hφ h).symm
        simp [this, hr]
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  apply le_antisymm (Matrix.rank_le_card_height _)
  calc Fintype.card m = (1 : Matrix m m K).rank := (Matrix.rank_one).symm
    _ = (M * Mᵀ).rank := by rw [hMMt]
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _

end LST
