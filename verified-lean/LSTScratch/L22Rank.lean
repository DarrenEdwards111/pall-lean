/-
  LST Lemma 22, part 4: the ABP polynomial is full-rank, hence **LST Lemma 22**
  (J. ACM 72(4) Art. 26, pp. 26:20–21: "Clearly, the matrices M_w(P_w) are full-rank").
  Box-local. No `sorry`, no custom axioms.

  The coefficient matrix is `[V⁺(r) / 2^e = V⁻(c)]` (or the transposed form), where `V⁺`, `V⁻`
  read the positive/negative selections as bit strings; `V⁺` is a bijection onto `[0, 2^{P})`
  and `V⁻` is injective, so every column has a row selecting exactly it, and the rank is
  `#cols = min(#rows, #cols)` (symmetrically in the other case).
-/
import LSTScratch.L22ABP

open MvPolynomial

namespace LST.L22

open LST.Blocks LST.Word LST.IMM

variable {F : Type*} [Field F]

/-- A matrix in which every column `c` has a row equal to the indicator of `c` has rank
`#cols`. -/
theorem rank_of_selector {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n F) (h : ∀ c, ∃ r, ∀ c', M r c' = if c' = c then 1 else 0) :
    M.rank = Fintype.card n := by
  choose rs hrs using h
  set Q : Matrix n m F := Matrix.of fun c r => if r = rs c then 1 else 0
  have hQM : Q * M = 1 := by
    ext c c'
    simp only [Q, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hrs, Matrix.one_apply]
    by_cases hc : c = c'
    · subst hc; simp
    · rw [if_neg (Ne.symm hc), if_neg hc]
  apply le_antisymm (Matrix.rank_le_card_width M)
  calc Fintype.card n = (1 : Matrix n n F).rank := Matrix.rank_one.symm
    _ = (Q * M).rank := by rw [hQM]
    _ ≤ M.rank := Matrix.rank_mul_le_right Q M

/-- Transposed form. -/
theorem rank_of_selectorT {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n F) (h : ∀ r, ∃ c, ∀ r', M r' c = if r' = r then 1 else 0) :
    M.rank = Fintype.card m := by
  rw [← Matrix.rank_transpose]
  apply rank_of_selector
  intro r
  obtain ⟨c, hc⟩ := h r
  exact ⟨c, fun r' => by rw [Matrix.transpose_apply]; exact hc r'⟩

variable {d : ℕ} {w : Fin d → ℤ}

/-! ### Reading selections as bit strings -/

lemma wt_of_lt {t : ℕ} (h : t < d) : wt w t = w ⟨t, h⟩ := by simp [wt, h]

lemma lt_of_wt_ne {t : ℕ} (h : wt w t ≠ 0) : t < d := by
  by_contra h'; exact h (by simp [wt, h'])

lemma VP_congr {σ σ' : ∀ i, WX w i} (h : ∀ i, 0 < w i → σ i = σ' i) (t : ℕ) :
    VP σ t = VP σ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [VP, ih]
    split_ifs with hp
    · have ht := lt_of_wt_ne (w := w) (by omega : wt w t ≠ 0)
      rw [wt_of_lt ht] at hp
      simp only [xt, dif_pos ht, h _ hp]
    · rfl

lemma VN_congr {σ σ' : ∀ i, WX w i} (h : ∀ i, w i < 0 → σ i = σ' i) (t : ℕ) :
    VN σ t = VN σ' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [VN, ih]
    split_ifs with hp
    · have ht := lt_of_wt_ne (w := w) (by omega : wt w t ≠ 0)
      rw [wt_of_lt ht] at hp
      simp only [xt, dif_pos ht, h _ hp]
    · rfl

lemma VP_lt (σ : ∀ i, WX w i) (t : ℕ) : VP σ t < 2 ^ LP w t := by
  induction t with
  | zero => simp [VP, LP]
  | succ t ih =>
    simp only [VP, LP]
    split_ifs
    · have hx := xt_lt σ t
      have : (VP σ t + 1) * 2 ^ aa w t ≤ 2 ^ LP w t * 2 ^ aa w t := Nat.mul_le_mul_right _ ih
      rw [pow_add]; nlinarith
    · simpa using ih

lemma VN_lt (σ : ∀ i, WX w i) (t : ℕ) : VN σ t < 2 ^ LN w t := by
  induction t with
  | zero => simp [VN, LN]
  | succ t ih =>
    simp only [VN, LN]
    split_ifs
    · have hx := xt_lt σ t
      have : (VN σ t + 1) * 2 ^ aa w t ≤ 2 ^ LN w t * 2 ^ aa w t := Nat.mul_le_mul_right _ ih
      rw [pow_add]; nlinarith
    · simpa using ih

lemma eq_of_step {V V' x x' a : ℕ} (hx : x < 2 ^ a) (hx' : x' < 2 ^ a)
    (h : V * 2 ^ a + x = V' * 2 ^ a + x') : V = V' ∧ x = x' := by
  have h1 := (split_iff (u := V * 2 ^ a + x) (by positivity) hx).mp rfl
  have h2 := (split_iff (u := V * 2 ^ a + x) (by positivity) hx').mp h
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

lemma VP_inj {σ σ' : ∀ i, WX w i} (t : ℕ) (h : VP σ t = VP σ' t) :
    ∀ i : Fin d, (i : ℕ) < t → 0 < w i → σ i = σ' i := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    intro i hi hpos
    simp only [VP] at h
    by_cases hp : 0 < wt w t
    · rw [if_pos hp, if_pos hp] at h
      obtain ⟨h1, h2⟩ := eq_of_step (xt_lt σ t) (xt_lt σ' t) h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih h1 i hlt hpos
      · have ht : t < d := heq ▸ i.2
        have hi' : i = ⟨t, ht⟩ := Fin.ext heq
        subst hi'
        simp only [xt, dif_pos ht] at h2
        exact Fin.ext h2
    · rw [if_neg hp, if_neg hp] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih h i hlt hpos
      · have ht : t < d := heq ▸ i.2
        have hi' : i = ⟨t, ht⟩ := Fin.ext heq
        subst hi'
        rw [wt_of_lt ht] at hp; exact absurd hpos hp

lemma VN_inj {σ σ' : ∀ i, WX w i} (t : ℕ) (h : VN σ t = VN σ' t) :
    ∀ i : Fin d, (i : ℕ) < t → ¬ 0 < w i → σ i = σ' i := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    intro i hi hneg
    simp only [VN] at h
    by_cases hp : wt w t < 0
    · rw [if_pos hp, if_pos hp] at h
      obtain ⟨h1, h2⟩ := eq_of_step (xt_lt σ t) (xt_lt σ' t) h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih h1 i hlt hneg
      · have ht : t < d := heq ▸ i.2
        have hi' : i = ⟨t, ht⟩ := Fin.ext heq
        subst hi'
        simp only [xt, dif_pos ht] at h2
        exact Fin.ext h2
    · rw [if_neg hp, if_neg hp] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih h i hlt hneg
      · have ht : t < d := heq ▸ i.2
        have hi' : i = ⟨t, ht⟩ := Fin.ext heq
        subst hi'
        rw [wt_of_lt ht] at hp
        have h0 : w ⟨t, ht⟩ = 0 := by omega
        apply Fin.ext
        have a1 := (σ ⟨t, ht⟩).isLt
        have a2 := (σ' ⟨t, ht⟩).isLt
        simp only [h0, Int.natAbs_zero, pow_zero] at a1 a2
        omega

/-! ### Lengths are LST's `P`, `N` -/

lemma sum_succ (g : Fin d → ℕ) (t : ℕ) :
    (∑ i : Fin d, if (i : ℕ) < t + 1 then g i else 0) =
      (∑ i : Fin d, if (i : ℕ) < t then g i else 0) + (if h : t < d then g ⟨t, h⟩ else 0) := by
  have : ∀ i : Fin d, (if (i : ℕ) < t + 1 then g i else 0) =
      (if (i : ℕ) < t then g i else 0) + (if (i : ℕ) = t then g i else 0) := by
    intro i; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t, h⟩]
    · simp
    · intro i _ hi; rw [if_neg]; intro h'; exact hi (Fin.ext h')
    · simp
  · apply Finset.sum_eq_zero; intro i _; rw [if_neg]; have := i.2; omega

lemma LP_eq_sum (t : ℕ) :
    LP w t = ∑ i : Fin d, if (i : ℕ) < t then (if 0 < w i then (w i).natAbs else 0) else 0 := by
  induction t with
  | zero => simp [LP]
  | succ t ih =>
    rw [sum_succ, ← ih, LP]
    congr 1
    unfold aa wt
    split_ifs <;> simp_all

lemma LN_eq_sum (t : ℕ) :
    LN w t = ∑ i : Fin d, if (i : ℕ) < t then (if w i < 0 then (w i).natAbs else 0) else 0 := by
  induction t with
  | zero => simp [LN]
  | succ t ih =>
    rw [sum_succ, ← ih, LN]
    congr 1
    unfold aa wt
    split_ifs <;> simp_all

lemma LP_eq_Ppos : LP w d = Ppos w Finset.univ := by
  rw [LP_eq_sum, Ppos, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by simp [i.2]

lemma LN_eq_Nneg : LN w d = Nneg w Finset.univ := by
  rw [LN_eq_sum, Nneg, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.2, if_true]
  by_cases h1 : w i < 0
  · rw [if_pos h1, if_pos (by simp only [wpos]; omega)]
  · by_cases h2 : 0 < w i
    · rw [if_neg h1, if_neg (by simp only [wpos, not_not]; exact h2)]
    · have h0 : w i = 0 := by omega
      simp [h0]

/-! ### Full rank and LST Lemma 22 -/

/-- **LST Lemma 22 (kernel-checked).** For every `b`-unbiased word, LST's set-multilinear ABP
of width `2^b` computes a polynomial whose coefficient matrix has full rank
`min(#rows, #cols)`. (The hypothesis `w i ≠ 0` of `Lemma22` is not even needed.) -/
theorem lst_lemma22 (b : ℕ) : Lemma22 F b := by
  intro d w _ hU
  have hn : 2 ^ b ≤ 2 ^ b - 1 + 1 := by have := Nat.one_le_two_pow (n := b); omega
  refine ⟨lstABP (F := F) w (2 ^ b - 1), ?_⟩
  classical
  -- bit-string readings of rows and columns
  let r0 : Rows (X := WX w) (wpos w) Finset.univ := fun _ => ⟨0, Nat.two_pow_pos _⟩
  let c0 : Cols (X := WX w) (wpos w) Finset.univ := fun _ => ⟨0, Nat.two_pow_pos _⟩
  let fR : Rows (X := WX w) (wpos w) Finset.univ → ℕ := fun r => VP (glue (wpos w) _ r c0) d
  let fN : Cols (X := WX w) (wpos w) Finset.univ → ℕ := fun c => VN (glue (wpos w) _ r0 c) d
  have hpos_mem : ∀ i, 0 < w i → i ∈ (Finset.univ : Finset (Fin d)).filter (wpos w) := by
    intro i h; simp [wpos, h]
  have hneg_mem : ∀ i, ¬ 0 < w i → i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => ¬ wpos w i) := by
    intro i h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, wpos]; exact h
  have hfR : ∀ r c, VP (glue (wpos w) _ r c) d = fR r := fun r c =>
    VP_congr (fun i hi => by rw [glue_pos _ r c (hpos_mem i hi), glue_pos _ r c0 (hpos_mem i hi)]) d
  have hfN : ∀ r c, VN (glue (wpos w) _ r c) d = fN c := fun r c =>
    VN_congr (fun i hi => by
      rw [glue_neg _ r c (hneg_mem i (by omega)), glue_neg _ r0 c (hneg_mem i (by omega))]) d
  have fR_inj : Function.Injective fR := by
    intro r r' h
    funext ⟨i, hi⟩
    have hp : 0 < w i := (Finset.mem_filter.mp hi).2
    have := VP_inj d h i i.2 hp
    rwa [glue_pos _ r c0 hi, glue_pos _ r' c0 hi] at this
  have fN_inj : Function.Injective fN := by
    intro c c' h
    funext ⟨i, hi⟩
    have hp : ¬ 0 < w i := (Finset.mem_filter.mp hi).2
    have := VN_inj d h i i.2 hp
    rwa [glue_neg _ r0 c hi, glue_neg _ r0 c' hi] at this
  have fR_lt : ∀ r, fR r < 2 ^ LP w d := fun r => VP_lt _ d
  have fN_lt : ∀ c, fN c < 2 ^ LN w d := fun c => VN_lt _ d
  -- surjectivity by counting
  have fR_surj : ∀ v, v < 2 ^ LP w d → ∃ r, fR r = v := by
    intro v hv
    let g : Rows (X := WX w) (wpos w) Finset.univ → Fin (2 ^ LP w d) := fun r => ⟨fR r, fR_lt r⟩
    have hg : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun r r' h => fR_inj (congrArg Fin.val h), ?_⟩
      rw [card_rows, Fintype.card_fin, LP_eq_Ppos]
    obtain ⟨r, hr⟩ := hg.2 ⟨v, hv⟩
    exact ⟨r, congrArg Fin.val hr⟩
  have fN_surj : ∀ v, v < 2 ^ LN w d → ∃ c, fN c = v := by
    intro v hv
    let g : Cols (X := WX w) (wpos w) Finset.univ → Fin (2 ^ LN w d) := fun c => ⟨fN c, fN_lt c⟩
    have hg : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun c c' h => fN_inj (congrArg Fin.val h), ?_⟩
      rw [card_cols, Fintype.card_fin, LN_eq_Nneg]
    obtain ⟨c, hc⟩ := hg.2 ⟨v, hv⟩
    exact ⟨c, congrArg Fin.val hc⟩
  -- the coefficient matrix
  have hM : ∀ r c, coeffMat (wpos w) Finset.univ (lstABP (F := F) w (2 ^ b - 1)).poly r c =
      if gC (fR r) (fN c) (LP w d) (LN w d) then 1 else 0 := by
    intro r c
    simp only [coeffMat, Matrix.of_apply]
    rw [coeff_lstABP hU hn, hfR, hfN]
  unfold rk
  rw [card_rows, card_cols, ← LP_eq_Ppos, ← LN_eq_Nneg]
  rcases le_total (LN w d) (LP w d) with hle | hle
  · -- every column is selected by some row
    set e := LP w d - LN w d
    have hC : ∀ r c, gC (fR r) (fN c) (LP w d) (LN w d) ↔ fR r / 2 ^ e = fN c := by
      intro r c; unfold gC; rw [Nat.sub_eq_zero_of_le hle, pow_zero, Nat.div_one]
    rw [min_eq_right (pow_le_pow_right₀ (by norm_num) hle)]
    have hcard : Fintype.card (Cols (X := WX w) (wpos w) Finset.univ) = 2 ^ LN w d := by
      rw [card_cols, LN_eq_Nneg]
    rw [← hcard]
    apply rank_of_selector
    intro c
    have hv : fN c * 2 ^ e < 2 ^ LP w d := by
      have := fN_lt c
      have h2 : 2 ^ LP w d = 2 ^ LN w d * 2 ^ e := by rw [← pow_add]; congr 1; omega
      rw [h2]; exact Nat.mul_lt_mul_of_pos_right this (by positivity)
    obtain ⟨r, hr⟩ := fR_surj _ hv
    refine ⟨r, fun c' => ?_⟩
    have hdiv : fN c * 2 ^ e / 2 ^ e = fN c := Nat.mul_div_cancel _ (by positivity)
    rw [hM]
    by_cases hcc : c' = c
    · subst hcc; rw [if_pos ((hC r c').mpr (by rw [hr, hdiv])), if_pos rfl]
    · rw [if_neg (fun h => hcc (fN_inj (by
        have h' := (hC r c').mp h; rw [hr, hdiv] at h'; exact h'.symm))), if_neg hcc]
  · set e := LN w d - LP w d
    have hC : ∀ r c, gC (fR r) (fN c) (LP w d) (LN w d) ↔ fR r = fN c / 2 ^ e := by
      intro r c; unfold gC; rw [Nat.sub_eq_zero_of_le hle, pow_zero, Nat.div_one]
    rw [min_eq_left (pow_le_pow_right₀ (by norm_num) hle)]
    have hcard : Fintype.card (Rows (X := WX w) (wpos w) Finset.univ) = 2 ^ LP w d := by
      rw [card_rows, LP_eq_Ppos]
    rw [← hcard]
    apply rank_of_selectorT
    intro r
    have hv : fR r * 2 ^ e < 2 ^ LN w d := by
      have := fR_lt r
      have h2 : 2 ^ LN w d = 2 ^ LP w d * 2 ^ e := by rw [← pow_add]; congr 1; omega
      rw [h2]; exact Nat.mul_lt_mul_of_pos_right this (by positivity)
    obtain ⟨c, hc⟩ := fN_surj _ hv
    refine ⟨c, fun r' => ?_⟩
    have hdiv : fR r * 2 ^ e / 2 ^ e = fR r := Nat.mul_div_cancel _ (by positivity)
    rw [hM]
    by_cases hrr : r' = r
    · subst hrr; rw [if_pos ((hC r' c).mpr (by rw [hc, hdiv])), if_pos rfl]
    · rw [if_neg (fun h => hrr (fR_inj (by
        have h' := (hC r' c).mp h; rw [hc, hdiv] at h'; exact h'))), if_neg hrr]

end LST.L22
