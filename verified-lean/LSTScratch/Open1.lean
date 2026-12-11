/-
  LST scratch — OPEN-1 at LST's actual width `2^b` (LST J. ACM 72(4) Art. 26, Lemma 8 p. 26:9,
  proved on p. 26:21 from Lemma 22 pp. 26:20–21). Box-local. No `sorry`, no custom axioms.

  Lemma 8 (paper): "Let w ∈ [−b,b]^d be b-unbiased. If there is a set-multilinear circuit C
  computing IMM_{2^b,d}, then there is a set-multilinear circuit of the same size and product-depth
  computing a polynomial P_w that has relrk_w(P_w) ≥ 2^{−b/2}."

  Its two ingredients are:
  * (Lemma 22) a set-multilinear ABP of width `2^b` computes a full-rank `P_w` —
    stated here as the named hypothesis `Lemma22` so that this file does not depend on the
    proof. It IS proved (checkpoint 3, no `sorry`) as `LST.L22.lst_lemma22` in
    `L22Rank.lean`; the unconditional corollary is `LST.L22.imm_restriction_fullRank` in
    `L22Final.lean`;
  * (ABP ⇒ IMM restriction) proved in `IMM.lean` (`abp_is_IMM_restriction`).
  This file proves, kernel-checked, that `Lemma22` implies the polynomial half of Lemma 8: a
  block-respecting linear restriction of `IMM_{2^b,d}` is set-multilinear and full-rank, so
  `relrk_w ≥ 2^{-b/2}` (stated squared: `relrk_w² ≥ 2^{-b}`).
  Not covered in this file: transporting a *formula* for IMM through the substitution (the
  "same size and product-depth" half of Lemma 8). That is done in `Transport.lean`
  (`ISMF.transport`, `lst_lemma15_formula_of_lemma22`); circuits are reduced to formulas in
  `Circuit.lean` and `GCircuit.lean`.
-/
import LSTScratch.Delta1

open MvPolynomial

namespace LST.Word

open LST.Blocks LST.IMM

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)

/-- **Full rank ⇒ relrk² = 2^{-|w_S|}** (LST p. 26:21: "Clearly, the matrices M_w(P_w) are
full-rank. So, relrk_w(P_w) = 2^{−|w_[d]|/2}"). -/
theorem relRank_sq_of_fullRank (S : Finset ι) (f : MvPolynomial (Var (WX w)) F)
    (hrk : rk (wpos w) S f = min (Fintype.card (Rows (X := WX w) (wpos w) S))
      (Fintype.card (Cols (X := WX w) (wpos w) S))) :
    relRank (wpos w) S f ^ 2 = (1 / 2 : ℝ) ^ (wsum w S).natAbs := by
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

/-- **LST Lemma 22 as a named hypothesis** (pp. 26:20–21): for every `b`-unbiased word with
nonzero letters (LST's alphabet `A ⊆ ℤ \ {0}`, §2 p. 26:8), there is a set-multilinear ABP of
width `2^b` (`m + 1 = 2^b`) whose polynomial has a full-rank coefficient matrix.
(The paper's `P_w = Σ_{σ(m⁺) ∼ σ(m⁻)} m` is one such polynomial.) -/
def Lemma22 (F : Type*) [Field F] (b : ℕ) : Prop :=
  ∀ (d : ℕ) (w : Fin d → ℤ), (∀ i, w i ≠ 0) → Unbiased b w →
    ∃ P : SMABP (F := F) w (2 ^ b - 1),
      rk (wpos w) Finset.univ P.poly = min (Fintype.card (Rows (X := WX w) (wpos w) Finset.univ))
        (Fintype.card (Cols (X := WX w) (wpos w) Finset.univ))

/-- **OPEN-1 at LST's width, conditional on Lemma 22 (kernel-checked).** If `Lemma22 F b`, then
for every `b`-unbiased word with nonzero letters, some block-respecting linear restriction `ρ`
of `IMM_{2^b,d}` (`IMM (2^b-1) d` has `2^b × 2^b` matrices) is set-multilinear on all blocks,
full-rank, and has `relrk_w² ≥ 2^{-b}` (i.e. `relrk_w ≥ 2^{-b/2}`, LST Lemma 8). -/
theorem imm_restriction_fullRank_of_lemma22 {b d : ℕ} (h22 : Lemma22 F b) (w : Fin d → ℤ)
    (hw0 : ∀ i, w i ≠ 0) (hU : Unbiased b w) :
    ∃ ρ : IVar (2 ^ b - 1) d → MvPolynomial (Var (WX w)) F,
      (∀ v : IVar (2 ^ b - 1) d, IsSML {v.1} (ρ v)) ∧
      IsSML Finset.univ (aeval ρ (IMM (F := F) (2 ^ b - 1) d)) ∧
      rk (wpos w) Finset.univ (aeval ρ (IMM (F := F) (2 ^ b - 1) d)) =
        min (Fintype.card (Rows (X := WX w) (wpos w) Finset.univ))
          (Fintype.card (Cols (X := WX w) (wpos w) Finset.univ)) ∧
      (1 / 2 : ℝ) ^ b ≤ relRank (wpos w) Finset.univ (aeval ρ (IMM (F := F) (2 ^ b - 1) d)) ^ 2 := by
  obtain ⟨P, hP⟩ := h22 d w hw0 hU
  obtain ⟨ρ, hρ, hIMM⟩ := abp_is_IMM_restriction P
  refine ⟨ρ, hρ, hIMM ▸ P.poly_isSML, hIMM ▸ hP, ?_⟩
  rw [hIMM, relRank_sq_of_fullRank w _ _ hP]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have h := hU d le_rfl
  rw [prefixSum_univ] at h
  have : ((wsum w Finset.univ).natAbs : ℤ) ≤ b := by rw [Int.natCast_natAbs]; exact h
  omega

/-- `2^b - 1 + 1 = 2^b`: the IMM used above really has `2^b × 2^b` matrices. -/
lemma width_eq (b : ℕ) : 2 ^ b - 1 + 1 = 2 ^ b := Nat.sub_add_cancel Nat.one_le_two_pow

end LST.Word
