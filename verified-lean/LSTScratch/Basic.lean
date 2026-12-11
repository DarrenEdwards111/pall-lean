/-
  LST scratch: first definitions for set-multilinear polynomials and the
  (relative-rank) partial-derivative measure of Limaye–Srinivasan–Tavenas (FOCS 2021).
  Box-local scratch only; not part of any repository.  No `sorry`, no axioms.
-/
import Mathlib

open MvPolynomial

namespace LST

variable {F : Type*} [Field F]

/-- `d` blocks; block `i` has `n i` variables. A variable is a pair `⟨i, j⟩`. -/
abbrev Var {d : ℕ} (n : Fin d → ℕ) := Σ i : Fin d, Fin (n i)

/-- A *full selection* picks one variable from each block. -/
abbrev Sel {d : ℕ} (n : Fin d → ℕ) := (i : Fin d) → Fin (n i)

/-- The set-multilinear monomial `∏ᵢ x_{i, σ i}` as an exponent vector. -/
noncomputable def selMono {d : ℕ} {n : Fin d → ℕ} (σ : Sel n) : Var n →₀ ℕ :=
  ∑ i, Finsupp.single ⟨i, σ i⟩ 1

/-- `p` is set-multilinear (over all `d` blocks): every monomial in its support has
exactly one variable from every block. -/
def IsSetMultilinear {d : ℕ} {n : Fin d → ℕ} (p : MvPolynomial (Var n) F) : Prop :=
  ∀ m ∈ p.support, ∀ i : Fin d, (∑ j : Fin (n i), m ⟨i, j⟩) = 1

/-- A partition of the blocks into "positive" blocks (`pos i = true`, rows) and
"negative" blocks (columns), as in LST's word `w`. -/
abbrev Rows {d : ℕ} (n : Fin d → ℕ) (pos : Fin d → Bool) :=
  (i : {i : Fin d // pos i = true}) → Fin (n i)
abbrev Cols {d : ℕ} (n : Fin d → ℕ) (pos : Fin d → Bool) :=
  (i : {i : Fin d // pos i = false}) → Fin (n i)

/-- Glue a row selection and a column selection into a full selection. -/
def glue {d : ℕ} {n : Fin d → ℕ} {pos : Fin d → Bool}
    (r : Rows n pos) (c : Cols n pos) : Sel n :=
  fun i => if h : pos i = true then r ⟨i, h⟩ else c ⟨i, by simpa using h⟩

/-- The partial-derivative (coefficient) matrix `M_w(p)`: entry `(r, c)` is the
coefficient of the set-multilinear monomial determined by `r` and `c`. -/
noncomputable def pdMatrix {d : ℕ} {n : Fin d → ℕ} (pos : Fin d → Bool)
    (p : MvPolynomial (Var n) F) : Matrix (Rows n pos) (Cols n pos) F :=
  fun r c => p.coeff (selMono (glue r c))

/-- The (unnormalised) measure: rank of the partial-derivative matrix. -/
noncomputable def pdRank {d : ℕ} {n : Fin d → ℕ} (pos : Fin d → Bool)
    (p : MvPolynomial (Var n) F) : ℕ :=
  (pdMatrix pos p).rank

/-- LST's relative rank: `rank M_w(p) / sqrt(#rows · #cols)`. -/
noncomputable def relRank {d : ℕ} {n : Fin d → ℕ} (pos : Fin d → Bool)
    (p : MvPolynomial (Var n) F) : ℝ :=
  (pdRank pos p : ℝ) /
    Real.sqrt ((Fintype.card (Rows n pos) : ℝ) * (Fintype.card (Cols n pos) : ℝ))

/-! ### Linear-algebra helpers missing from this Mathlib snapshot -/

/-- Rank is subadditive. (Not in this Mathlib snapshot as `Matrix.rank_add_le`; proved here
from `finrank (range A.mulVecLin)` and `Submodule.finrank_add_le_finrank_add_finrank`.) -/
theorem matrix_rank_add_le {m n K : Type*} [Field K] [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  calc Module.finrank K (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

/-! ### First lemmas (all proved, no `sorry`) -/

variable {d : ℕ} {n : Fin d → ℕ} (pos : Fin d → Bool)

lemma pdMatrix_add (p q : MvPolynomial (Var n) F) :
    pdMatrix pos (p + q) = pdMatrix pos p + pdMatrix pos q := by
  ext r c; simp [pdMatrix]

lemma pdMatrix_smul (a : F) (p : MvPolynomial (Var n) F) :
    pdMatrix pos (a • p) = a • pdMatrix pos p := by
  ext r c; simp [pdMatrix]

lemma pdMatrix_zero : pdMatrix pos (0 : MvPolynomial (Var n) F) = 0 := by
  ext r c; simp [pdMatrix]

/-- Subadditivity of the measure (the property every rank method relies on). -/
lemma pdRank_add_le (p q : MvPolynomial (Var n) F) :
    pdRank pos (p + q) ≤ pdRank pos p + pdRank pos q := by
  unfold pdRank; rw [pdMatrix_add]; exact matrix_rank_add_le _ _

/-- The trivial "imbalance" bound: rank ≤ number of columns. -/
lemma pdRank_le_cols (p : MvPolynomial (Var n) F) :
    pdRank pos p ≤ Fintype.card (Cols n pos) :=
  Matrix.rank_le_card_width _

/-- … and rank ≤ number of rows. -/
lemma pdRank_le_rows (p : MvPolynomial (Var n) F) :
    pdRank pos p ≤ Fintype.card (Rows n pos) :=
  Matrix.rank_le_card_height _

lemma pdRank_smul_le (a : F) (p : MvPolynomial (Var n) F) :
    pdRank pos (a • p) ≤ pdRank pos p := by
  unfold pdRank; rw [pdMatrix_smul]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)]

end LST
