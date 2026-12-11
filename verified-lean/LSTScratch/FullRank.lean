/-
  LST scratch — full-rank set-multilinear polynomials (toward Milestone 2, item L7).
  Box-local, not part of any repository. No `sorry`, no custom axioms.

  LST (§3–4) need a polynomial `P_w`, set-multilinear on all blocks, whose coefficient matrix
  `M_w(P_w)` has *full rank*, i.e. rank = min(#rows, #cols); for a balanced word (w_S = 0)
  this is `relrk_w(P_w) = 1`. In LST, `M_w(P_w)` is a (partial) permutation matrix that
  "matches" positive-block bits with negative-block bits; they then show `P_w` is a
  projection of `IMM_{n,d}`.

  Here we prove: for **every** block set `S` (any sizes, any sign pattern) the explicit
  "matching polynomial"  `P_φ = Σ_r x^{(r, φ r)}`  for an injection `φ : rows ↪ cols`
  (or the transpose construction when `#cols < #rows`) is set-multilinear on `S` and
  attains rank exactly `min(#rows, #cols)`; and for balanced words `relrk = 1`.
  NOT proved here (see `WIP/IMM.lean`): that this `P_w` is a projection of IMM_{n,d}.
-/
import LSTScratch.Word

open MvPolynomial Matrix

namespace LST.Blocks

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
variable (pos : ι → Prop) [DecidablePred pos]

/-- Set-multilinearity is closed under finite sums. -/
lemma isSML_sum {α : Type*} (S : Finset ι) (s : Finset α) (f : α → MvPolynomial (Var X) F)
    (h : ∀ a ∈ s, IsSML S (f a)) : IsSML S (∑ a ∈ s, f a) := by
  classical
  intro m hm
  obtain ⟨a, ha, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm)
  exact h a ha m hm'

/-- `glue` is injective once seen through `monoS S`: the monomial determines both the row
and the column selection. -/
lemma glue_inj {S : Finset ι} {r r' : Rows (X := X) pos S} {c c' : Cols (X := X) pos S}
    (h : monoS S (glue pos S r c) = monoS S (glue pos S r' c')) : r = r' ∧ c = c' := by
  have hag := agree_of_eq h
  constructor
  · funext i
    have := hag i.1 (Finset.mem_filter.mp i.2).1
    rwa [glue_pos pos r c i.2, glue_pos pos r' c' i.2] at this
  · funext i
    have := hag i.1 (Finset.mem_filter.mp i.2).1
    rwa [glue_neg pos r c i.2, glue_neg pos r' c' i.2] at this

/-- The matching polynomial for a map `φ : rows → cols`: `Σ_r ∏_{i∈S} x_{i,(r ⊔ φ r) i}`. -/
noncomputable def matchPoly (S : Finset ι) (φ : Rows (X := X) pos S → Cols (X := X) pos S) :
    MvPolynomial (Var X) F :=
  ∑ r, monomial (monoS S (glue pos S r (φ r))) 1

/-- The transposed matching polynomial for `ψ : cols → rows`. -/
noncomputable def matchPolyT (S : Finset ι) (ψ : Cols (X := X) pos S → Rows (X := X) pos S) :
    MvPolynomial (Var X) F :=
  ∑ c, monomial (monoS S (glue pos S (ψ c) c)) 1

lemma isSML_matchPoly (S : Finset ι) (φ : Rows (X := X) pos S → Cols (X := X) pos S) :
    IsSML S (matchPoly (F := F) pos S φ) :=
  isSML_sum S _ _ fun r _ => isSML_monomial S _ _

lemma isSML_matchPolyT (S : Finset ι) (ψ : Cols (X := X) pos S → Rows (X := X) pos S) :
    IsSML S (matchPolyT (F := F) pos S ψ) :=
  isSML_sum S _ _ fun c _ => isSML_monomial S _ _

/-- The coefficient matrix of the matching polynomial is the 0/1 pattern `[φ r = c]`. -/
lemma coeffMat_matchPoly (S : Finset ι) (φ : Rows (X := X) pos S → Cols (X := X) pos S) :
    coeffMat pos S (matchPoly (F := F) pos S φ) =
      Matrix.of fun r c => if φ r = c then (1 : F) else 0 := by
  classical
  ext r c
  simp only [coeffMat, matchPoly, Matrix.of_apply, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single r]
  · by_cases h : φ r = c
    · simp [h]
    · rw [if_neg, if_neg h]
      intro h'; exact h (glue_inj pos h').2
  · intro r' _ hr'
    rw [if_neg]; intro h'; exact hr' (glue_inj pos h').1
  · simp

/-- Transposed version: the coefficient matrix is `[ψ c = r]`, i.e. the transpose of the
pattern matrix of `ψ`. -/
lemma coeffMat_matchPolyT (S : Finset ι) (ψ : Cols (X := X) pos S → Rows (X := X) pos S) :
    coeffMat pos S (matchPolyT (F := F) pos S ψ) =
      (Matrix.of fun c r => if ψ c = r then (1 : F) else 0)ᵀ := by
  classical
  ext r c
  simp only [coeffMat, matchPolyT, Matrix.of_apply, Matrix.transpose_apply, coeff_sum,
    coeff_monomial]
  rw [Finset.sum_eq_single c]
  · by_cases h : ψ c = r
    · simp [h]
    · rw [if_neg, if_neg h]
      intro h'; exact h (glue_inj pos h').1
  · intro c' _ hc'
    rw [if_neg]; intro h'; exact hc' (glue_inj pos h').2
  · simp

/-- **Full rank (L7, abstract form).** For every block set `S` there is an explicit
set-multilinear polynomial on `S` whose LST coefficient matrix has rank exactly
`min(#rows, #cols)` — the maximum possible. -/
theorem exists_fullRank (S : Finset ι) :
    ∃ f : MvPolynomial (Var X) F, IsSML S f ∧
      rk pos S f = min (Fintype.card (Rows (X := X) pos S)) (Fintype.card (Cols (X := X) pos S)) := by
  classical
  rcases le_total (Fintype.card (Rows (X := X) pos S)) (Fintype.card (Cols (X := X) pos S))
    with h | h
  · obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le h
    refine ⟨matchPoly pos S φ, isSML_matchPoly pos S φ, ?_⟩
    rw [min_eq_left h]
    unfold rk
    rw [coeffMat_matchPoly]
    exact LST.rank_injective_pattern φ φ.injective
  · obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le h
    refine ⟨matchPolyT pos S ψ, isSML_matchPolyT pos S ψ, ?_⟩
    rw [min_eq_right h]
    unfold rk
    rw [coeffMat_matchPolyT, Matrix.rank_transpose]
    exact LST.rank_injective_pattern ψ ψ.injective

end LST.Blocks

namespace LST.Word

open LST.Blocks

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)

/-- **Full relative rank for balanced words (LST: `relrk_w(P_w) = 1`).** If `w_S = 0`, there
is an explicit set-multilinear polynomial on `S` with `relrk_w = 1`. -/
theorem exists_relRank_eq_one (S : Finset ι) (hbal : wsum w S = 0) :
    ∃ f : MvPolynomial (Var (WX w)) F, IsSML S f ∧ relRank (wpos w) S f = 1 := by
  obtain ⟨f, hf, hrk⟩ := exists_fullRank (F := F) (X := WX w) (wpos w) S
  refine ⟨f, hf, ?_⟩
  have hPN : Ppos w S = Nneg w S := by have := wsum_eq w S; omega
  have hRC : Fintype.card (Rows (X := WX w) (wpos w) S) =
      Fintype.card (Cols (X := WX w) (wpos w) S) := by
    rw [card_rows, card_cols, hPN]
  unfold relRank
  rw [hrk, ← hRC, min_self]
  have hpos : (0 : ℝ) < Fintype.card (Rows (X := WX w) (wpos w) S) := by
    exact_mod_cast Fintype.card_pos
  rw [Real.sqrt_mul_self hpos.le, div_self hpos.ne']

/-- For **every** word, the full-rank polynomial attains the imbalance bound with equality:
`relrk_w = 2^{-|w_S|/2}` (squared form `relrk² = 2^{-|w_S|}`), so the bound of
`relRank_sq_le` is tight. -/
theorem exists_relRank_sq_eq (S : Finset ι) :
    ∃ f : MvPolynomial (Var (WX w)) F, IsSML S f ∧
      relRank (wpos w) S f ^ 2 = (1 / 2 : ℝ) ^ (wsum w S).natAbs := by
  obtain ⟨f, hf, hrk⟩ := exists_fullRank (F := F) (X := WX w) (wpos w) S
  refine ⟨f, hf, ?_⟩
  unfold relRank
  rw [hrk, card_rows, card_cols, wsum_eq]
  have hR : (0 : ℝ) < (2 : ℝ) ^ Ppos w S := by positivity
  have hC : (0 : ℝ) < (2 : ℝ) ^ Nneg w S := by positivity
  push_cast
  rw [div_pow, Real.sq_sqrt (by positivity)]
  rcases le_total (Ppos w S) (Nneg w S) with h | h
  · have hk : ((Ppos w S : ℤ) - (Nneg w S : ℤ)).natAbs = Nneg w S - Ppos w S := by omega
    rw [min_eq_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h), hk,
      show (2:ℝ) ^ (Nneg w S) = 2 ^ (Ppos w S) * 2 ^ (Nneg w S - Ppos w S) by
        rw [← pow_add]; congr 1; omega]
    field_simp
    rw [← mul_pow]; norm_num
  · have hk : ((Ppos w S : ℤ) - (Nneg w S : ℤ)).natAbs = Ppos w S - Nneg w S := by omega
    rw [min_eq_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h), hk,
      show (2:ℝ) ^ (Ppos w S) = 2 ^ (Nneg w S) * 2 ^ (Ppos w S - Nneg w S) by
        rw [← pow_add]; congr 1; omega]
    field_simp
    rw [← mul_pow]; norm_num

end LST.Word
