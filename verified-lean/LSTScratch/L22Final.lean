/-
  Unconditional corollaries of LST Lemma 22 (`LST.L22.lst_lemma22`, L22Rank.lean).
  Box-local. No `sorry`, no custom axioms.
-/
import LSTScratch.L22Rank

open MvPolynomial

namespace LST.L22

open LST.Blocks LST.Word LST.IMM

variable {F : Type*} [Field F]

/-- **LST Lemma 8, polynomial half (unconditional).** For every `b`-unbiased word with nonzero
letters, a block-respecting linear restriction of `IMM_{2^b,d}` is set-multilinear, full-rank
and has `relrk_w² ≥ 2^{-b}`. -/
theorem imm_restriction_fullRank {b d : ℕ} (w : Fin d → ℤ) (hw0 : ∀ i, w i ≠ 0)
    (hU : Unbiased b w) :
    ∃ ρ : IVar (2 ^ b - 1) d → MvPolynomial (Var (WX w)) F,
      (∀ v : IVar (2 ^ b - 1) d, IsSML {v.1} (ρ v)) ∧
      IsSML Finset.univ (aeval ρ (IMM (F := F) (2 ^ b - 1) d)) ∧
      rk (wpos w) Finset.univ (aeval ρ (IMM (F := F) (2 ^ b - 1) d)) =
        min (Fintype.card (Rows (X := WX w) (wpos w) Finset.univ))
          (Fintype.card (Cols (X := WX w) (wpos w) Finset.univ)) ∧
      (1 / 2 : ℝ) ^ b ≤ relRank (wpos w) Finset.univ (aeval ρ (IMM (F := F) (2 ^ b - 1) d)) ^ 2 :=
  imm_restriction_fullRank_of_lemma22 (lst_lemma22 b) w hw0 hU

/-- **LST Lemma 15 for set-multilinear formulas (unconditional, kernel-checked).** For
`k ≥ 10d`, `k ≥ 2`, `Δ ≥ 1`, every set-multilinear formula of product-depth `≤ Δ` computing
`IMM_{2^k,d}` has size `≥ 2^{k·d^{1/(2^Δ−1)}/20 − k/2}` (J. ACM p. 26:14, before the
circuit-to-formula step). -/
theorem lst_lemma15_formula {d k Δ : ℕ} (hk : 10 * d ≤ k) (hk2 : 2 ≤ k) (hΔ : 1 ≤ Δ)
    (C : ISMF (F := F) (2 ^ k - 1) d Finset.univ) (hC : C.prodDepth ≤ Δ)
    (hCI : C.eval = IMM (F := F) (2 ^ k - 1) d) :
    (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤ C.size :=
  lst_lemma15_formula_of_lemma22 (lst_lemma22 k) hk hk2 hΔ C hC hCI

end LST.L22
