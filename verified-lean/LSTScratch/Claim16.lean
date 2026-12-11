/-
  LST scratch — LST Claim 16 interface, LST's word alphabet, unbiased words, and the
  conditional set-multilinear lower bound (checkpoint 2).
  Box-local, not part of any repository. No `sorry`, no custom axioms.

  Paper reference (checked against the published text):
    N. Limaye, S. Srinivasan, S. Tavenas, "Superpolynomial Lower Bounds Against Low-Depth
    Algebraic Circuits", J. ACM 72(4), Article 26, July 2025 (FOCS 2021; ECCC TR21-081;
    HAL hal-03367796 — the copy read, saved in refs/lst_hal.pdf).
    The paper is NOT on arXiv (the authors point to ECCC instead).
  * §2 (p. 26:8): words over an alphabet A ⊆ ℤ∖{0}; `w_S = Σ_{i∈S} w_i`;
    `w` is *b-unbiased* if `|w_{[t]}| ≤ b` for every prefix `t ≤ d`; `|X(w_i)| = 2^{|w_i|}`.
  * §2.1 (p. 26:8) Claim 7: imbalance, sub-additivity, multiplicativity of `relrk_w`.
  * §2.2 (p. 26:9) Lemma 8 / §8 (pp. 26:20–21) Lemma 22: for a b-unbiased word, a full-rank
    `P_w` with `relrk_w(P_w) = 2^{-|w_{[d]}|/2} ≥ 2^{-b/2}` is a set-multilinear restriction
    of `IMM_{2^b, d}` (via a width-`2^b` set-multilinear ABP).
  * §5 (p. 26:13) Lemma 15: `n ≥ 2^{10d+1}` ⇒ product-depth-Δ set-multilinear circuits for
    `IMM_{n,d}` have size `n^{Ω(d^{1/(2^Δ-1)}/Δ)}`.
  * §5 (p. 26:13) **Claim 16**: Let `k ≥ 10d`. Let `w` be ANY word of length `d` whose entries are
    `⌊αk⌋` and `−k`, `α = 1/√2`. Then for any `Δ ≥ 1`, any set-multilinear formula `C` of
    product depth `Δ` and size at most `s` satisfies
        `relrk_w(C) ≤ s · 2^{-k·d^{1/(2^Δ-1)}/20}`.
    (Proof pp. 26:14–15, induction on Δ, using Claim 17: `|aα − b| ≥ 1/(4|aα|+2)`.)
  * §5 (p. 26:14) proof of Lemma 15: fix `k = ⌊log₂ n⌋` and a k-unbiased word over
    `{⌊αk⌋, −k}` (greedy choice, as in §4 p. 26:12), then compare with `relrk_w(P_w)`.
-/
import LSTScratch.Formula

open MvPolynomial

namespace LST.Word

open LST.Blocks

variable {F : Type*} [Field F]

/-! ### `relrk ≤ 1` -/

/-- `relrk_w(f) ≤ 1` (LST §2.1, displayed definition on p. 26:8). -/
theorem relRank_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ) (S : Finset ι)
    (f : MvPolynomial (Var (WX w)) F) : relRank (wpos w) S f ≤ 1 := by
  refine (relRank_le w S f).trans ?_
  rw [Real.sqrt_le_one]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-! ### LST's alphabet `{⌊αk⌋, −k}`, `α = 1/√2` -/

/-- `a_k = ⌊k/√2⌋` (LST: `⌊αk⌋`, `α = 1/√2`). -/
noncomputable def ak (k : ℕ) : ℤ := ⌊(k : ℝ) / Real.sqrt 2⌋

lemma ak_pos {k : ℕ} (hk : 2 ≤ k) : 1 ≤ ak k := by
  unfold ak
  rw [Int.le_floor, Int.cast_one, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma ak_le {k : ℕ} : ak k ≤ k := by
  unfold ak
  rw [Int.floor_le_iff]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (k : ℝ) / Real.sqrt 2 ≤ k := div_le_self hk h1
  push_cast; linarith

/-- A word over LST's alphabet (the hypothesis of Claim 16). -/
def OnAlphabet (k : ℕ) {d : ℕ} (w : Fin d → ℤ) : Prop := ∀ i, w i = ak k ∨ w i = -(k : ℤ)

/-- Prefix sum `w_{[t]}` of a word on `Fin d` (entries with index `< t`). -/
def prefixSum {d : ℕ} (w : Fin d → ℤ) (t : ℕ) : ℤ :=
  ∑ i : Fin d, if (i : ℕ) < t then w i else 0

/-- `b`-unbiased (LST §2, p. 26:8): every prefix sum has absolute value `≤ b`. -/
def Unbiased (b : ℕ) {d : ℕ} (w : Fin d → ℤ) : Prop := ∀ t ≤ d, |prefixSum w t| ≤ b

/-! ### Greedy construction of a k-unbiased word (LST §4 p. 26:12, §5 p. 26:14) -/

/-- Greedy prefix sums: add `a` when the running sum is `≤ 0`, else add `−k`. -/
def greedyPrefix (a : ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => if greedyPrefix a k t ≤ 0 then greedyPrefix a k t + a else greedyPrefix a k t - k

/-- The greedy word. -/
def greedyWord (a : ℤ) (k d : ℕ) : Fin d → ℤ := fun i =>
  greedyPrefix a k (i + 1) - greedyPrefix a k i

lemma greedyPrefix_bounds {a : ℤ} {k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    ∀ t, -(k : ℤ) ≤ greedyPrefix a k t ∧ greedyPrefix a k t ≤ a := by
  intro t
  induction t with
  | zero => simp [greedyPrefix]; omega
  | succ t ih =>
    simp only [greedyPrefix]
    split_ifs with h <;> omega

lemma greedyWord_alphabet {a : ℤ} {k d : ℕ} (i : Fin d) :
    greedyWord a k d i = a ∨ greedyWord a k d i = -(k : ℤ) := by
  unfold greedyWord
  simp only [greedyPrefix]
  split_ifs <;> [left; right] <;> ring

lemma prefixSum_greedy {a : ℤ} {k d : ℕ} : ∀ t ≤ d,
    prefixSum (greedyWord a k d) t = greedyPrefix a k t := by
  intro t ht
  induction t with
  | zero => simp [prefixSum, greedyPrefix]
  | succ t ih =>
    have ht' : t < d := ht
    have key : prefixSum (greedyWord a k d) (t + 1) =
        prefixSum (greedyWord a k d) t + greedyWord a k d ⟨t, ht'⟩ := by
      unfold prefixSum
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨t, ht'⟩]
      · simp
      · intro i _ hi
        have hne : (i : ℕ) ≠ t := fun h => hi (Fin.ext h)
        by_cases h1 : (i : ℕ) < t
        · simp [h1, show (i : ℕ) < t + 1 by omega]
        · simp [h1, show ¬ (i : ℕ) < t + 1 by omega]
      · simp
    rw [key, ih (by omega)]
    simp [greedyWord]

/-- **LST's word choice exists:** for `k ≥ 2` there is a `k`-unbiased word of every length `d`
over the alphabet `{⌊k/√2⌋, −k}` (LST §5 p. 26:14, construction as in §4 p. 26:12). -/
theorem exists_unbiased_word (k d : ℕ) (hk : 2 ≤ k) :
    ∃ w : Fin d → ℤ, OnAlphabet k w ∧ Unbiased k w := by
  refine ⟨greedyWord (ak k) k d, fun i => greedyWord_alphabet i, fun t ht => ?_⟩
  rw [prefixSum_greedy t ht, abs_le]
  have := greedyPrefix_bounds (ak_pos hk) ak_le t
  have h2 := ak_le (k := k)
  constructor <;> omega

/-- The full prefix of length `d` is the total `w_{[d]}`. -/
lemma prefixSum_univ {d : ℕ} (w : Fin d → ℤ) : prefixSum w d = wsum w Finset.univ := by
  unfold prefixSum wsum
  exact Finset.sum_congr rfl fun i _ => by simp [i.2]

/-! ### Claim 16 as a precise, named hypothesis, and the conditional lower bound -/

/-- **LST Claim 16** (J. ACM 72(4) Art. 26, p. 26:13), transcribed for our formula model:
for every word `w` of length `d` over `{⌊k/√2⌋, −k}` and every set-multilinear formula `C`
(on all `d` blocks) of product-depth at most `Δ`,
`relrk_w(C) ≤ size(C) · 2^{-k·d^{1/(2^Δ-1)}/20}`.
Notes on the transcription:
* LST's formulas have unbounded fan-in gates; ours are binary. Our `prodDepth` counts
  product *layers* (`SMF.prodDepth`), and our `size` (all nodes of the binary tree) is at least
  the paper's size (gates + leaves of the flattened formula), so the paper's bound implies this
  one (the bound is increasing in `s`).
* "product depth Δ" is read as "≤ Δ" — the paper's induction (p. 26:14) applies the claim to
  sub-formulas of smaller product-depth, and smaller depth only improves the bound.
* Leaves are set-multilinear polynomials on one block = linear forms in that block, as in LST. -/
def Claim16 (F : Type*) [Field F] (k d Δ : ℕ) : Prop :=
  ∀ w : Fin d → ℤ, OnAlphabet k w →
    ∀ C : SMF (F := F) w Finset.univ, C.prodDepth ≤ Δ →
      relRank (wpos w) Finset.univ C.eval ≤
        (C.size : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1))) / 20)

/-- **Conditional LST set-multilinear lower bound (kernel-checked).** If Claim 16 holds for
`(k, d, Δ)` with `k ≥ 2`, then there is a `k`-unbiased word `w` over LST's alphabet and an
explicit full-rank set-multilinear polynomial `P` with `relrk_w(P) ≥ 2^{-k/2}` such that every
set-multilinear formula of product-depth `≤ Δ` computing `P` has size at least
`2^{k·d^{1/(2^Δ-1)}/20 − k/2}` (LST p. 26:14, proof of Lemma 15, before the substitution
`n = 2^k` and the IMM restriction of Lemma 8). -/
theorem lst_lower_bound_of_claim16 {k d Δ : ℕ} (hk : 2 ≤ k) (h16 : Claim16 F k d Δ) :
    ∃ w : Fin d → ℤ, OnAlphabet k w ∧ Unbiased k w ∧
      ∃ P : MvPolynomial (Var (WX w)) F, IsSML Finset.univ P ∧
        (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ relRank (wpos w) Finset.univ P ∧
        ∀ C : SMF (F := F) w Finset.univ, C.prodDepth ≤ Δ → C.eval = P →
          (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤ C.size := by
  obtain ⟨w, hwA, hwU⟩ := exists_unbiased_word k d hk
  obtain ⟨P, hP, hsq⟩ := exists_relRank_sq_eq (F := F) w Finset.univ
  have hrel : relRank (wpos w) Finset.univ P =
      Real.sqrt ((1 / 2 : ℝ) ^ (wsum w Finset.univ).natAbs) := by
    rw [← hsq, Real.sqrt_sq (relRank_nonneg w _ _)]
  -- |w_[d]| ≤ k
  have hb : (wsum w Finset.univ).natAbs ≤ k := by
    have := hwU d le_rfl
    rw [prefixSum_univ] at this
    have h' : ((wsum w Finset.univ).natAbs : ℤ) ≤ k := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h'
  have hlow : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ relRank (wpos w) Finset.univ P := by
    rw [hrel, Real.sqrt_eq_rpow, one_div, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : ((wsum w Finset.univ).natAbs : ℝ) ≤ k := by exact_mod_cast hb
    linarith
  refine ⟨w, hwA, hwU, P, hP, hlow, fun C hΔ hCP => ?_⟩
  have hC := h16 w hwA C hΔ
  rw [hCP] at hC
  set E : ℝ := (k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1))
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-E / 20) := by positivity
  -- 2^{-k/2} ≤ size · 2^{-E/20}  ⇒  2^{E/20 - k/2} ≤ size
  have := hlow.trans hC
  calc (2 : ℝ) ^ (E / 20 - (k : ℝ) / 2)
      = (2 : ℝ) ^ (-(k : ℝ) / 2) / (2 : ℝ) ^ (-E / 20) := by
        rw [← Real.rpow_sub (by norm_num)]; ring_nf
    _ ≤ (C.size : ℝ) * (2 : ℝ) ^ (-E / 20) / (2 : ℝ) ^ (-E / 20) := by gcongr
    _ = C.size := by field_simp

end LST.Word
