/-
  LST scratch — the set-multilinear coefficient-matrix measure on a *block subset* `S`,
  and Milestone 1 of the roadmap (AUDIT_AND_PLAN.md §4.2):
    * subadditivity of the measure,
    * a set-multilinear monomial has rank ≤ 1,
    * multiplicativity (≤) for products over disjoint block sets (Kronecker structure),
    * the imbalance bound  relrk_w(f) ≤ 2^{-|w_S|/2}.
  Box-local scratch, not part of any repository. No `sorry`, no custom axioms.

  Set-up (matches LST §2–3, "set-multilinear polynomials" and "relative rank"):
  * blocks are indexed by a finite type `ι`; block `i` has variable set `X i`
    (LST: `X_i`, with `|X_i| = 2^{|w_i|}` for a word `w`);
  * a variable is a pair `⟨i, x⟩ : Σ i, X i`;
  * `pos i` says block `i` is a "positive" block of the word (its variables index rows);
    the other blocks index columns (LST: `w_i > 0` vs `w_i < 0`);
  * for a block set `S`, a polynomial is set-multilinear on `S` if every monomial picks exactly
    one variable from each block in `S` and none from outside `S`.
  We encode "one variable per block of S" by a *total* selection `σ : ∀ i, X i`, of which only
  the values on `S` matter (`monoS_congr`). This avoids dependent sub-type sums.
-/
import LSTScratch.RankLemmas

open MvPolynomial Matrix
open scoped Kronecker

namespace LST.Blocks

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]

/-- The variables `x_{i,a}`, `a ∈ X i`. -/
abbrev Var (X : ι → Type*) := Σ i, X i

/-- The set-multilinear monomial `∏_{i ∈ S} x_{i, σ i}` (exponent vector).
LST: a set-multilinear monomial over the blocks of `S`. -/
noncomputable def monoS (S : Finset ι) (σ : ∀ i, X i) : Var X →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single ⟨i, σ i⟩ 1

/-- Exponent of `x_{i,a}` in `monoS S σ`: it is `1` iff `i ∈ S` and `σ i = a`. -/
lemma monoS_apply (S : Finset ι) (σ : ∀ i, X i) (i : ι) (a : X i) :
    monoS S σ ⟨i, a⟩ = if i ∈ S ∧ σ i = a then 1 else 0 := by
  classical
  unfold monoS
  rw [Finset.sum_apply']
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases ha : σ i = a
      · subst ha; simp [hi]
      · rw [Finsupp.single_apply, if_neg, if_neg]
        · simp [ha]
        · intro h; exact ha (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    · intro j _ hj
      rw [Finsupp.single_apply, if_neg]
      intro h; exact hj (Sigma.mk.inj_iff.mp h).1
  · rw [Finset.sum_eq_zero, if_neg]
    · simp [hi]
    · intro j hj
      rw [Finsupp.single_apply, if_neg]
      intro h; exact hi ((Sigma.mk.inj_iff.mp h).1 ▸ hj)

/-- Only the values of `σ` on `S` matter. -/
lemma monoS_congr (S : Finset ι) {σ τ : ∀ i, X i} (h : ∀ i ∈ S, σ i = τ i) :
    monoS S σ = monoS S τ :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

/-- For disjoint `S`, `T`: the monomial on `S ∪ T` is the product (sum of exponents). -/
lemma monoS_union {S T : Finset ι} (hST : Disjoint S T) (σ : ∀ i, X i) :
    monoS (S ∪ T) σ = monoS S σ + monoS T σ :=
  Finset.sum_union hST

/-- Unique decomposition: if `m_S(τ) + m_T(υ) = m_S(σ) + m_T(σ')` with `S`, `T` disjoint,
then `τ` and `σ` agree on `S`. (Exponent bookkeeping behind LST's Kronecker identity.) -/
lemma agree_of_add_eq {S T : Finset ι} (hST : Disjoint S T) {τ υ σ σ' : ∀ i, X i}
    (h : monoS S τ + monoS T υ = monoS S σ + monoS T σ') : ∀ i ∈ S, τ i = σ i := by
  intro i hi
  have hiT : i ∉ T := Finset.disjoint_left.mp hST hi
  have := congrArg (fun m => m ⟨i, τ i⟩) h
  simp only [Finsupp.add_apply, monoS_apply] at this
  by_contra hne
  have hne' : ¬ σ i = τ i := fun e => hne e.symm
  simp [hi, hiT, hne'] at this

/-- Injectivity on `S`: `m_S(τ) = m_S(σ)` forces `τ = σ` on `S`. -/
lemma agree_of_eq {S : Finset ι} {τ σ : ∀ i, X i} (h : monoS S τ = monoS S σ) :
    ∀ i ∈ S, τ i = σ i :=
  agree_of_add_eq (T := ∅) (Finset.disjoint_empty_right S) (υ := τ) (σ' := σ)
    (by
      rw [show monoS ∅ τ = (0 : Var X →₀ ℕ) from Finset.sum_empty,
        show monoS ∅ σ = (0 : Var X →₀ ℕ) from Finset.sum_empty, add_zero, add_zero]
      exact h)

/-- `f` is **set-multilinear on the block set `S`** (LST Def. of set-multilinear polynomial):
every monomial in its support is `∏_{i∈S} x_{i,σ i}` for some selection `σ`. -/
def IsSML (S : Finset ι) (f : MvPolynomial (Var X) F) : Prop :=
  ∀ m ∈ f.support, ∃ σ : ∀ i, X i, m = monoS S σ

/-- **Coefficient identity for products over disjoint blocks.** If `f` is set-multilinear on
`S` and `g` on `T`, with `S ∩ T = ∅`, then the coefficient of `∏_{i∈S∪T} x_{i,σ i}` in `f·g`
is the product of the coefficients of the `S`- and `T`-parts. This is the polynomial fact
behind LST's statement that `M_w(f·g)` is (a re-indexing of) `M_{w_S}(f) ⊗ M_{w_T}(g)`. -/
theorem coeff_mul_monoS {S T : Finset ι} (hST : Disjoint S T)
    {f g : MvPolynomial (Var X) F} (hf : IsSML S f) (hg : IsSML T g) (σ : ∀ i, X i) :
    (f * g).coeff (monoS (S ∪ T) σ) = f.coeff (monoS S σ) * g.coeff (monoS T σ) := by
  classical
  rw [coeff_mul, monoS_union hST]
  rw [Finset.sum_eq_single (monoS S σ, monoS T σ)]
  · rintro ⟨a, b⟩ hab hne
    by_contra hprod
    have ha : f.coeff a ≠ 0 := left_ne_zero_of_mul hprod
    have hb : g.coeff b ≠ 0 := right_ne_zero_of_mul hprod
    obtain ⟨τ, rfl⟩ := hf a (mem_support_iff.mpr ha)
    obtain ⟨υ, rfl⟩ := hg b (mem_support_iff.mpr hb)
    have hab' : monoS S τ + monoS T υ = monoS S σ + monoS T σ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have h1 : monoS S τ = monoS S σ := monoS_congr S (agree_of_add_eq hST hab')
    have hab'' : monoS T υ + monoS S τ = monoS T σ + monoS S σ := by
      rw [add_comm, hab', add_comm]
    have h2 : monoS T υ = monoS T σ := monoS_congr T (agree_of_add_eq hST.symm hab'')
    exact hne (by rw [h1, h2])
  · intro h; exact absurd (by simp only [Finset.HasAntidiagonal.mem_antidiagonal]) h

/-! ## The coefficient matrix `M_w(f)` on a block set `S` (LST §3) -/

variable (pos : ι → Prop) [DecidablePred pos]

/-- Row index set: selections on the positive blocks of `S` (LST: monomials over the
positive-word blocks). -/
abbrev Rows (S : Finset ι) := (i : ↥(S.filter pos)) → X i
/-- Column index set: selections on the non-positive blocks of `S`. -/
abbrev Cols (S : Finset ι) := (i : ↥(S.filter fun i => ¬ pos i)) → X i

/-- Glue a row selection and a column selection into a total selection (arbitrary outside `S`). -/
noncomputable def glue (S : Finset ι) (r : Rows (X := X) pos S) (c : Cols (X := X) pos S) :
    ∀ i, X i := fun i =>
  if h : i ∈ S.filter pos then r ⟨i, h⟩
  else if h' : i ∈ S.filter (fun i => ¬ pos i) then c ⟨i, h'⟩
  else Classical.arbitrary _

/-- **The LST coefficient matrix** `M_w(f)` of `f` relative to the block set `S`:
entry `(r, c)` is the coefficient of `∏_{i∈S} x_{i,(r ⊔ c) i}`. -/
noncomputable def coeffMat (S : Finset ι) (f : MvPolynomial (Var X) F) :
    Matrix (Rows (X := X) pos S) (Cols (X := X) pos S) F :=
  Matrix.of fun r c => f.coeff (monoS S (glue pos S r c))

/-- The measure (unnormalised): rank of `M_w(f)`. -/
noncomputable def rk (S : Finset ι) (f : MvPolynomial (Var X) F) : ℕ := (coeffMat pos S f).rank

/-- LST's **relative rank** `relrk_w(f) = rank M_w(f) / sqrt(#rows · #cols)`. -/
noncomputable def relRank (S : Finset ι) (f : MvPolynomial (Var X) F) : ℝ :=
  (rk pos S f : ℝ) / Real.sqrt ((Fintype.card (Rows (X := X) pos S) : ℝ) *
    (Fintype.card (Cols (X := X) pos S) : ℝ))

/-! ### Milestone 1, item: subadditivity (LST: `relrk(f+g) ≤ relrk(f) + relrk(g)`) -/

/-- `M_w` is additive. -/
lemma coeffMat_add (S : Finset ι) (f g : MvPolynomial (Var X) F) :
    coeffMat pos S (f + g) = coeffMat pos S f + coeffMat pos S g := by
  ext r c; simp [coeffMat]

/-- **Subadditivity of rank.** -/
theorem rk_add_le (S : Finset ι) (f g : MvPolynomial (Var X) F) :
    rk pos S (f + g) ≤ rk pos S f + rk pos S g := by
  unfold rk; rw [coeffMat_add]; exact LST.rank_add_le' _ _

/-- **Subadditivity of relative rank** (LST, used in the induction over sum gates). -/
theorem relRank_add_le (S : Finset ι) (f g : MvPolynomial (Var X) F) :
    relRank pos S (f + g) ≤ relRank pos S f + relRank pos S g := by
  unfold relRank
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact_mod_cast rk_add_le pos S f g

/-! ### Glue / restriction bookkeeping -/

lemma glue_pos {S : Finset ι} (r : Rows (X := X) pos S) (c : Cols (X := X) pos S) {i : ι}
    (h : i ∈ S.filter pos) : glue pos S r c i = r ⟨i, h⟩ := by
  simp [glue, h]

lemma glue_neg {S : Finset ι} (r : Rows (X := X) pos S) (c : Cols (X := X) pos S) {i : ι}
    (h : i ∈ S.filter fun i => ¬ pos i) : glue pos S r c i = c ⟨i, h⟩ := by
  have h1 : i ∉ S.filter pos := by
    simp only [Finset.mem_filter] at h ⊢; exact fun h2 => h.2 h2.2
  simp [glue, h1, h]

/-- Restrict a row selection from `U` to a sub-block-set `S ⊆ U`. -/
def resR {S U : Finset ι} (hSU : S ⊆ U) (r : Rows (X := X) pos U) : Rows (X := X) pos S :=
  fun i => r ⟨i.1, by
    have := i.2; simp only [Finset.mem_filter] at this ⊢; exact ⟨hSU this.1, this.2⟩⟩

/-- Restrict a column selection from `U` to `S ⊆ U`. -/
def resC {S U : Finset ι} (hSU : S ⊆ U) (c : Cols (X := X) pos U) : Cols (X := X) pos S :=
  fun i => c ⟨i.1, by
    have := i.2; simp only [Finset.mem_filter] at this ⊢; exact ⟨hSU this.1, this.2⟩⟩

/-- Gluing then restricting agrees with restricting then gluing, on `S`. -/
lemma glue_res {S U : Finset ι} (hSU : S ⊆ U) (r : Rows (X := X) pos U)
    (c : Cols (X := X) pos U) : ∀ i ∈ S, glue pos U r c i = glue pos S (resR pos hSU r) (resC pos hSU c) i := by
  intro i hi
  by_cases hp : pos i
  · have hU : i ∈ U.filter pos := Finset.mem_filter.mpr ⟨hSU hi, hp⟩
    have hS : i ∈ S.filter pos := Finset.mem_filter.mpr ⟨hi, hp⟩
    rw [glue_pos pos r c hU, glue_pos pos _ _ hS]; rfl
  · have hU : i ∈ U.filter (fun i => ¬ pos i) := Finset.mem_filter.mpr ⟨hSU hi, hp⟩
    have hS : i ∈ S.filter (fun i => ¬ pos i) := Finset.mem_filter.mpr ⟨hi, hp⟩
    rw [glue_neg pos r c hU, glue_neg pos _ _ hS]; rfl

/-! ### Milestone 1, item: multiplicativity over disjoint blocks (Kronecker) -/

/-- **LST product identity.** For `f` set-multilinear on `S`, `g` on `T`, `S ∩ T = ∅`,
`M_{w_{S∪T}}(f·g)` is a re-indexing (`submatrix`) of the Kronecker product
`M_{w_S}(f) ⊗ M_{w_T}(g)`. -/
theorem coeffMat_mul {S T : Finset ι} (hST : Disjoint S T)
    {f g : MvPolynomial (Var X) F} (hf : IsSML S f) (hg : IsSML T g) :
    coeffMat pos (S ∪ T) (f * g) =
      ((coeffMat pos S f) ⊗ₖ (coeffMat pos T g)).submatrix
        (fun r => (resR pos Finset.subset_union_left r, resR pos Finset.subset_union_right r))
        (fun c => (resC pos Finset.subset_union_left c, resC pos Finset.subset_union_right c)) := by
  ext r c
  simp only [coeffMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
  rw [coeff_mul_monoS hST hf hg]
  congr 2
  · exact monoS_congr S (glue_res pos Finset.subset_union_left r c)
  · exact monoS_congr T (glue_res pos Finset.subset_union_right r c)

/-- **Milestone 1: rank of a product over disjoint blocks is at most the product of ranks.**
(LST: `relrk_w(f·g) = relrk_{w_S}(f)·relrk_{w_T}(g)`; we prove the `≤` half used in the
lower bound.) -/
theorem rk_mul_le {S T : Finset ι} (hST : Disjoint S T)
    {f g : MvPolynomial (Var X) F} (hf : IsSML S f) (hg : IsSML T g) :
    rk pos (S ∪ T) (f * g) ≤ rk pos S f * rk pos T g := by
  unfold rk
  rw [coeffMat_mul pos hST hf hg]
  exact (Matrix.rank_submatrix_le _ _ _).trans (LST.rank_kronecker_le _ _)

/-! ### Milestone 1, item: a set-multilinear monomial has rank ≤ 1 -/

/-- A single set-multilinear monomial is set-multilinear. -/
lemma isSML_monomial (S : Finset ι) (σ : ∀ i, X i) (a : F) :
    IsSML S (monomial (monoS S σ) a : MvPolynomial (Var X) F) := by
  classical
  intro m hm
  exact ⟨σ, Finset.mem_singleton.mp (support_monomial_subset hm)⟩

/-- **Milestone 1: rank of a set-multilinear monomial is ≤ 1.** Its coefficient matrix has a
single possibly-nonzero row, the one given by `σ` on the positive blocks. (LST: the measure
of a monomial is `2^{-(Σ|w_i|)/2}`; this is the "fix (1)" analogue that failed for SPDP.) -/
theorem rk_monomial_le_one (S : Finset ι) (σ : ∀ i, X i) (a : F) :
    rk pos S (monomial (monoS S σ) a : MvPolynomial (Var X) F) ≤ 1 := by
  classical
  unfold rk
  refine LST.rank_le_one_of_rows_zero (coeffMat pos S _)
    ((fun i => σ i.1 : Rows (X := X) pos S)) ?_
  intro r hr c
  simp only [coeffMat, Matrix.of_apply, coeff_monomial]
  rw [if_neg]
  intro heq
  apply hr
  funext i
  have := agree_of_eq heq.symm i.1 (Finset.mem_filter.mp i.2).1
  rw [glue_pos pos r c i.2] at this
  exact this

end LST.Blocks
