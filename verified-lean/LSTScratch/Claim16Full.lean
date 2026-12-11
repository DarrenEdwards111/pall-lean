/-
  LST scratch — **OPEN-2: LST Claim 16 for every product-depth Δ ≥ 1** (J. ACM 72(4) Art. 26,
  statement p. 26:13, proof pp. 26:14–15). Box-local. No `sorry`, no custom axioms.

  We prove the paper's induction in a slightly generalised form (needed to make the induction
  go through): for every block set `S`, every formula `C` on `S` of product-depth `≤ Δ` has
  `relrk_w(C) ≤ size(C) · 2^{−k |S|^{1/(2^Δ−1)}/20}`  (the paper's statement is `S = [d]`).
  The paper's proof applies the inductive hypothesis to factors `C_{i,1}` of degree
  `|S_{i,1}| ≥ T_Δ`, i.e. on sub-block-sets, so this generalisation is what it actually uses.

  Proof structure (mirrors pp. 26:14–15):
  * Δ = 1: `Delta1.lean`.
  * Δ → Δ+1: by subadditivity reduce to a product term `C_i` (in our binary model: a chain of
    `mul` gates whose maximal non-`mul` subformulas are the factors `C_{i,j}`, of product-depth
    `≤ Δ`). With `T = T_Δ = |S|^{(2^Δ−1)/(2^{Δ+1}−1)}`:
      - a factor with `|S_j| ≥ T` ("type 1"): induction gives `≤ s_j·2^{−k T^{1/(2^Δ−1)}/20}`;
      - a factor with `|S_j| < T` ("type 2"): imbalance + sub-word bound (Claim 17) give
        `≤ 2^{−k/(20T)} ≤ 2^{−k|S_j|/(20T²)}`.
    Instead of counting factors (`t_i > d/T_Δ`) we carry the multiplicative bound
    `2^{−k|S_j|/(20T²)}` through the chain, which multiplies to `2^{−k|S|/(20T²)}`; both
    `T^{1/(2^Δ−1)}` and `|S|/T²` equal `|S|^{1/(2^{Δ+1}−1)}`, giving the paper's bound.
-/
import LSTScratch.Claim17

open MvPolynomial

namespace LST.Word

open LST.Blocks

variable {F : Type*} [Field F]

/-- Exponent `1/(2^Δ − 1)` of Claim 16. -/
noncomputable def ex16 (Δ : ℕ) : ℝ := 1 / ((2 : ℝ) ^ Δ - 1)

/-- Generalised Claim 16 at depth `Δ` for a fixed word: every block set `S`. -/
def G16 (F : Type*) [Field F] (k : ℕ) {d : ℕ} (w : Fin d → ℤ) (Δ : ℕ) : Prop :=
  ∀ (S : Finset (Fin d)) (C : SMF (F := F) w S), C.prodDepth ≤ Δ →
    relRank (wpos w) S C.eval ≤ (C.size : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ ex16 Δ) / 20)

variable {k d : ℕ} {w : Fin d → ℤ}

lemma two_rpow_mono {x y : ℝ} (h : y ≤ x) : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-y) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Base case Δ = 1, generalised to every `S`.** -/
theorem G16_one (hw : OnAlphabet k w) (hk : 10 * d ≤ k) : G16 F k w 1 := by
  intro S C hC
  have hS := C.nonempty
  have hd : 0 < d := by rcases hS with ⟨i, _⟩; exact Fin.pos i
  have hk5 : 5 ≤ k := by omega
  refine (C.relRank_le_pd_one hC).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hN : S.card * k ≤ 2 * ∑ i ∈ S, (w i).natAbs := by
    rw [Finset.mul_sum]
    have : ∀ i : Fin d, k ≤ 2 * (w i).natAbs := by
      intro i
      rcases hw i with h | h
      · have := two_ak_ge hk5
        rw [h]; omega
      · rw [h]; omega
    calc S.card * k = ∑ _i ∈ S, k := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  unfold absBound
  rw [Real.sqrt_eq_rpow, one_div, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hN' : ((S.card : ℝ) * k) ≤ 2 * ((∑ i ∈ S, (w i).natAbs : ℕ) : ℝ) := by exact_mod_cast hN
  have hpow : (S.card : ℝ) ^ ex16 1 = S.card := by unfold ex16; norm_num
  rw [hpow]
  have : (0 : ℝ) ≤ (S.card : ℝ) * k := by positivity
  nlinarith

section chain

variable (Δ : ℕ) (T : ℝ)

/-- A factor (any formula of product-depth `≤ Δ`) on `S`: type 1 or type 2 bound. -/
lemma factor_bound (hw : OnAlphabet k w) (IH : G16 F k w Δ) (hΔ : 1 ≤ Δ) (hT1 : 1 ≤ T)
    (hkT : 10 * T ^ 2 ≤ k) {S : Finset (Fin d)} (C : SMF (F := F) w S) (hC : C.prodDepth ≤ Δ) :
    relRank (wpos w) S C.eval ≤
      max ((C.size : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * T ^ ex16 Δ) / 20))
        ((2 : ℝ) ^ (-((k : ℝ) / (20 * T ^ 2) * S.card))) := by
  have hex : 0 ≤ ex16 Δ := by
    unfold ex16
    have : (2 : ℝ) ≤ 2 ^ Δ := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Δ := pow_le_pow_right₀ (by norm_num) hΔ
    apply div_nonneg (by norm_num); linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_or_gt T (S.card : ℝ) with hbig | hsmall
  · -- type 1
    refine le_max_of_le_left ((IH S C hC).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [neg_div, neg_div]
    apply two_rpow_mono
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hk0
    exact Real.rpow_le_rpow (by linarith) hbig hex
  · -- type 2
    refine le_max_of_le_right ((relRank_le_rpow w S C.eval).trans ?_)
    have hsub := subword_bound hw S C.nonempty T hsmall.le hkT
    have hTpos : 0 < T := by linarith
    rw [neg_div]
    apply two_rpow_mono
    have habs : ((wsum w S).natAbs : ℝ) = |((wsum w S : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [habs]
    calc (k : ℝ) / (20 * T ^ 2) * S.card ≤ (k : ℝ) / (20 * T ^ 2) * T :=
          mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      _ = (k : ℝ) / (10 * T) / 2 := by field_simp; ring
      _ ≤ _ := by linarith

/-- **Chain lemma.** A product chain (`pd2.2 ≤ Δ`) on `S` satisfies
`relrk ≤ max(size · 2^{−kT^{1/(2^Δ−1)}/20}, 2^{−k|S|/(20T²)})`. -/
lemma chain_bound (hw : OnAlphabet k w) (IH : G16 F k w Δ) (hΔ : 1 ≤ Δ) (hT1 : 1 ≤ T)
    (hkT : 10 * T ^ 2 ≤ k) : {S : Finset (Fin d)} → (C : SMF (F := F) w S) → C.pd2.2 ≤ Δ →
    relRank (wpos w) S C.eval ≤
      max ((C.size : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * T ^ ex16 Δ) / 20))
        ((2 : ℝ) ^ (-((k : ℝ) / (20 * T ^ 2) * S.card)))
  | _, .leaf i p hp, _ =>
      factor_bound Δ T hw IH hΔ hT1 hkT (SMF.leaf i p hp) (by simp [SMF.prodDepth, SMF.pd2])
  | _, .add C D, h =>
      factor_bound Δ T hw IH hΔ hT1 hkT (SMF.add C D) (by
        simp only [SMF.prodDepth, SMF.pd2] at h ⊢; exact h)
  | _, .mul (S := S₁) (T := S₂) hST C D, h => by
      simp only [SMF.pd2] at h
      have hC := chain_bound hw IH hΔ hT1 hkT C (by omega)
      have hD := chain_bound hw IH hΔ hT1 hkT D (by omega)
      set B1 : ℝ := (2 : ℝ) ^ (-((k : ℝ) * T ^ ex16 Δ) / 20)
      have hB1 : 0 ≤ B1 := by positivity
      have r1 := relRank_nonneg w S₁ C.eval
      have r2 := relRank_nonneg w S₂ D.eval
      have o1 := relRank_le_one w S₁ (F := F) C.eval
      have o2 := relRank_le_one w S₂ (F := F) D.eval
      have hmul := relRank_mul_le w hST C.eval_isSML D.eval_isSML
      simp only [SMF.eval, SMF.size]
      refine hmul.trans ?_
      have hsz : ((C.size + D.size + 1 : ℕ) : ℝ) = C.size + D.size + 1 := by push_cast; ring
      rw [hsz]
      have hE : (2 : ℝ) ^ (-((k : ℝ) / (20 * T ^ 2) * (S₁ ∪ S₂).card)) =
          (2 : ℝ) ^ (-((k : ℝ) / (20 * T ^ 2) * S₁.card)) *
            (2 : ℝ) ^ (-((k : ℝ) / (20 * T ^ 2) * S₂.card)) := by
        rw [Finset.card_union_of_disjoint hST, ← Real.rpow_add (by norm_num)]
        push_cast; ring_nf
      rw [hE]
      have hCs : (0 : ℝ) ≤ C.size := Nat.cast_nonneg _
      have hDs : (0 : ℝ) ≤ D.size := Nat.cast_nonneg _
      rcases le_max_iff.mp hC with h1 | h1
      · apply le_max_of_le_left
        calc relRank (wpos w) S₁ C.eval * relRank (wpos w) S₂ D.eval
            ≤ relRank (wpos w) S₁ C.eval * 1 := mul_le_mul_of_nonneg_left o2 r1
          _ ≤ C.size * B1 := by linarith
          _ ≤ _ := by nlinarith
      · rcases le_max_iff.mp hD with h2 | h2
        · apply le_max_of_le_left
          calc relRank (wpos w) S₁ C.eval * relRank (wpos w) S₂ D.eval
              ≤ 1 * relRank (wpos w) S₂ D.eval := mul_le_mul_of_nonneg_right o1 r2
            _ ≤ D.size * B1 := by linarith
            _ ≤ _ := by nlinarith
        · apply le_max_of_le_right
          exact mul_le_mul h1 h2 r2 (by positivity)

end chain

/-- Exponent arithmetic: with `a = 2^Δ − 1`, `A = 2^{Δ+1} − 1 = 2a + 1` and
`T = n^{a/A}`: `T ≥ 1`, `T² ≤ n`, `T^{1/a} = n^{1/A}` and `n/T² = n^{1/A}`. -/
lemma T_facts (Δ : ℕ) (hΔ : 1 ≤ Δ) {n : ℝ} (hn : 1 ≤ n) :
    let T := n ^ ((2 ^ Δ - 1 : ℝ) / (2 ^ (Δ + 1) - 1))
    1 ≤ T ∧ T ^ 2 ≤ n ∧ T ^ ex16 Δ = n ^ ex16 (Δ + 1) ∧ n / T ^ 2 = n ^ ex16 (Δ + 1) := by
  intro T
  have h2 : (2 : ℝ) ≤ 2 ^ Δ := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Δ := pow_le_pow_right₀ (by norm_num) hΔ
  set a : ℝ := 2 ^ Δ - 1 with ha
  have hA : (2 : ℝ) ^ (Δ + 1) - 1 = 2 * a + 1 := by rw [pow_succ, ha]; ring
  have ha1 : 1 ≤ a := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hT : T = n ^ (a / (2 * a + 1)) := by simp only [T]; rw [hA, ha]
  have hsq : T ^ 2 = n ^ (2 * a / (2 * a + 1)) := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT]; exact Real.one_le_rpow hn (by positivity)
  · rw [hsq]
    calc n ^ (2 * a / (2 * a + 1)) ≤ n ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn (by rw [div_le_one (by positivity)]; linarith)
      _ = n := Real.rpow_one n
  · rw [hT, ← Real.rpow_mul hn0]
    unfold ex16
    rw [hA, ← ha]
    congr 1
    field_simp
  · rw [hsq]
    unfold ex16
    rw [hA]
    have hnp : 0 < n := by linarith
    rw [div_eq_iff (Real.rpow_pos_of_pos hnp _).ne', ← Real.rpow_add hnp]
    conv_lhs => rw [← Real.rpow_one n]
    congr 1
    field_simp
    ring

/-- Product terms (leaves and `mul` chains, `pd2.2 ≤ Δ`) satisfy the depth-`Δ+1` bound. -/
lemma term_bound (hw : OnAlphabet k w) (hk : 10 * d ≤ k) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (IH : G16 F k w Δ) {S : Finset (Fin d)} (C : SMF (F := F) w S) (hC2 : C.pd2.2 ≤ Δ) :
    relRank (wpos w) S C.eval ≤
      (C.size : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ ex16 (Δ + 1)) / 20) := by
  set X : ℝ := (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ ex16 (Δ + 1)) / 20) with hX
  have hX0 : 0 ≤ X := by positivity
  have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast C.nonempty.card_pos
  obtain ⟨hT1, hT2, hT3, hT4⟩ := T_facts Δ hΔ hn
  set T := (S.card : ℝ) ^ ((2 ^ Δ - 1 : ℝ) / (2 ^ (Δ + 1) - 1))
  have hSd : (S.card : ℝ) ≤ d := by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hkT : 10 * T ^ 2 ≤ k := by
    have : (10 * d : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hch := chain_bound Δ T hw IH hΔ hT1 hkT C hC2
  have hs1 : (1 : ℝ) ≤ C.size := by exact_mod_cast C.size_pos
  refine hch.trans (max_le ?_ ?_)
  · rw [hT3]
  · have hTpos : 0 < T := by linarith
    have : (k : ℝ) / (20 * T ^ 2) * S.card = (k : ℝ) * (S.card / T ^ 2) / 20 := by
      field_simp
    rw [this, hT4, ← neg_div]
    calc (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ ex16 (Δ + 1)) / 20) = 1 * X := by rw [hX, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hs1 hX0

/-- Recursion over the additive structure (subadditivity, LST p. 26:15 last line). -/
theorem G16_succ_aux (hw : OnAlphabet k w) (hk : 10 * d ≤ k) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (IH : G16 F k w Δ) : {S : Finset (Fin d)} → (C : SMF (F := F) w S) →
    C.prodDepth ≤ Δ + 1 → relRank (wpos w) S C.eval ≤
      (C.size : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ ex16 (Δ + 1)) / 20)
  | _, .leaf i p hp, _ => term_bound hw hk Δ hΔ IH (SMF.leaf i p hp) (by simp [SMF.pd2])
  | _, .mul hST C D, h => term_bound hw hk Δ hΔ IH (SMF.mul hST C D)
      (by simp only [SMF.prodDepth, SMF.pd2] at h ⊢; omega)
  | S, .add C D, h => by
      have hC : C.prodDepth ≤ Δ + 1 := by
        simp only [SMF.prodDepth, SMF.pd2] at h ⊢; omega
      have hD : D.prodDepth ≤ Δ + 1 := by
        simp only [SMF.prodDepth, SMF.pd2] at h ⊢; omega
      have h1 := G16_succ_aux hw hk Δ hΔ IH C hC
      have h2 := G16_succ_aux hw hk Δ hΔ IH D hD
      have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k : ℝ) * (S.card : ℝ) ^ ex16 (Δ + 1)) / 20) := by
        positivity
      simp only [SMF.eval, SMF.size]
      calc relRank (wpos w) S (C.eval + D.eval)
          ≤ relRank (wpos w) S C.eval + relRank (wpos w) S D.eval := relRank_add_le _ _ _ _
        _ ≤ _ := add_le_add h1 h2
        _ ≤ _ := by push_cast; nlinarith

/-- **Induction step Δ → Δ+1 (LST pp. 26:14–15).** -/
theorem G16_succ (hw : OnAlphabet k w) (hk : 10 * d ≤ k) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (IH : G16 F k w Δ) : G16 F k w (Δ + 1) :=
  fun _ C hC => G16_succ_aux hw hk Δ hΔ IH C hC

/-- **LST Claim 16 (kernel-checked, all Δ ≥ 1).** -/
theorem claim16 {k d Δ : ℕ} (hk : 10 * d ≤ k) (hΔ : 1 ≤ Δ) : Claim16 F k d Δ := by
  intro w hw C hC
  have hG : ∀ Δ' : ℕ, 1 ≤ Δ' → G16 F k w Δ' := by
    intro Δ' hΔ'
    induction Δ', hΔ' using Nat.le_induction with
    | base => exact G16_one hw hk
    | succ n hn ih => exact G16_succ hw hk n hn ih
  have := hG Δ hΔ Finset.univ C hC
  simpa [ex16, Finset.card_univ, Fintype.card_fin] using this

/-- **Unconditional set-multilinear formula lower bound (kernel-checked; LST Lemma 15's proof,
p. 26:14, minus the IMM step).** For `k ≥ 10d`, `k ≥ 2`, `Δ ≥ 1`: there is a `k`-unbiased word
`w` over `{⌊k/√2⌋, −k}` and an explicit full-rank set-multilinear polynomial `P` with
`relrk_w(P) ≥ 2^{-k/2}` such that every set-multilinear formula of product-depth `≤ Δ`
computing `P` has size `≥ 2^{k·d^{1/(2^Δ−1)}/20 − k/2}`.
NOT yet: that `P` is a restriction of `IMM_{2^k,d}` (needs LST Lemma 22 = OPEN-1a and the
formula transport OPEN-1b). -/
theorem lst_setML_formula_lower_bound {k d Δ : ℕ} (hk : 10 * d ≤ k) (hk2 : 2 ≤ k)
    (hΔ : 1 ≤ Δ) :
    ∃ w : Fin d → ℤ, OnAlphabet k w ∧ Unbiased k w ∧
      ∃ P : MvPolynomial (Var (WX w)) F, IsSML Finset.univ P ∧
        (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ relRank (wpos w) Finset.univ P ∧
        ∀ C : SMF (F := F) w Finset.univ, C.prodDepth ≤ Δ → C.eval = P →
          (2 : ℝ) ^ ((k : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 ^ Δ - 1)) / 20 - (k : ℝ) / 2) ≤ C.size :=
  lst_lower_bound_of_claim16 hk2 (claim16 hk hΔ)

end LST.Word
