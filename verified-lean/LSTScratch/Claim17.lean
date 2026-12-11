/-
  LST scratch — OPEN-2 ingredient: **LST Claim 17** (J. ACM 72(4) Art. 26, p. 26:14):
  "α = 1/√2. Let a, b ∈ ℤ. Then |aα − b| ≥ 1/(4|aα| + 2)."
  Box-local. No `sorry`, no custom axioms.

  NOTE (statement gap in the paper, harmless): for `a = b = 0` the left side is `0` and the
  claim is false; the paper's proof uses `|a²/2 − b²| ≥ 1/2`, which needs `(a, b) ≠ (0, 0)`.
  In the paper it is only applied with `a = q ≥ 2` (p. 26:27), so we add the hypothesis
  `(a, b) ≠ (0, 0)`.
-/
import LSTScratch.Open1

namespace LST.Word

/-- `a² ≠ 2b²` unless `a = b = 0` (irrationality of `√2`). -/
lemma sq_ne_two_mul_sq {a b : ℤ} (hab : (a, b) ≠ (0, 0)) : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    have : a = 0 := by nlinarith [sq_nonneg a]
    exact hab (by simp [this])
  have hq : ((a : ℚ) / b) ^ 2 = 2 := by
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have : ((a : ℚ)) ^ 2 = 2 * (b : ℚ) ^ 2 := by exact_mod_cast (by linarith : a ^ 2 = 2 * b ^ 2)
    rw [div_pow, this]; field_simp
  have hirr := irrational_sqrt_two
  apply hirr
  refine ⟨|(a : ℚ) / b|, ?_⟩
  have h2 : ((a : ℝ) / b) ^ 2 = 2 := by exact_mod_cast hq
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  push_cast
  rw [h2]

/-- **LST Claim 17 (kernel-checked, with the `(a,b) ≠ (0,0)` side condition).** -/
theorem claim17 {a b : ℤ} (hab : (a, b) ≠ (0, 0)) :
    1 / (4 * |(a : ℝ) / Real.sqrt 2| + 2) ≤ |(a : ℝ) / Real.sqrt 2 - b| := by
  set x : ℝ := (a : ℝ) / Real.sqrt 2 with hx
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hden : 0 < 4 * |x| + 2 := by positivity
  -- |x − b|·|x + b| = |a² − 2b²| / 2 ≥ 1/2
  have hprod : 1 / 2 ≤ |x - b| * |x + b| := by
    rw [← abs_mul]
    have hxx : (x - b) * (x + b) = ((a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2) / 2 := by
      rw [hx]; field_simp; linear_combination (-(a : ℝ) ^ 2) * hs
    rw [hxx, abs_div, abs_two]
    have hne := sq_ne_two_mul_sq hab
    have h1 : (1 : ℝ) ≤ |(a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2| := by
      have : (1 : ℤ) ≤ |a ^ 2 - 2 * b ^ 2| := Int.one_le_abs hne
      exact_mod_cast this
    linarith
  rcases le_or_gt (|x| + 1) |(b : ℝ)| with h | h
  · have h1 : 1 ≤ |x - b| := by
      have := abs_sub_abs_le_abs_sub (b : ℝ) x
      rw [abs_sub_comm] at this; linarith
    calc 1 / (4 * |x| + 2) ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num); have := abs_nonneg x; linarith
      _ ≤ 1 := by norm_num
      _ ≤ _ := h1
  · have hplus : |x + b| ≤ 2 * |x| + 1 := by
      have := abs_add_le x (b : ℝ); linarith
    have hpos : 0 < |x + b| := by
      rcases (abs_nonneg (x + b)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hprod; norm_num at hprod
    rw [div_le_iff₀ hden]
    have : 1 / 2 ≤ |x - b| * (2 * |x| + 1) :=
      hprod.trans (mul_le_mul_of_nonneg_left hplus (abs_nonneg _))
    nlinarith

/-! ### The sub-word bound used in the type-2 case of Claim 16 (LST pp. 26:14–15)

"Let a_{ij} be the number of positive indices in w^{ij}. … |w^{ij}_{S_j}| ≥ k/(4a_{ij}α+2) − a_{ij}
≥ k/(5T_Δ) − T_Δ ≥ k/(10T_Δ). The last inequality follows from k ≥ 10d ≥ 10T_Δ²."
Here: any nonempty block set `S` with `|S| ≤ T` and `k ≥ 10 T²` has `|w_S| ≥ k/(10T)`. -/

/-- On LST's alphabet, `w_S = a·⌊k/√2⌋ − (|S| − a)·k` with `a` the number of positive letters. -/
lemma wsum_alphabet {k d : ℕ} {w : Fin d → ℤ} (hw : OnAlphabet k w) (S : Finset (Fin d)) :
    wsum w S = ((S.filter fun i => w i = ak k).card : ℤ) * ak k -
      ((S.filter fun i => ¬ w i = ak k).card : ℤ) * k := by
  unfold wsum
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => w i = ak k)]
  rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2),
    Finset.sum_congr rfl (fun i hi => ((hw i).resolve_left (Finset.mem_filter.mp hi).2))]
  simp [sub_eq_add_neg, mul_comm]

/-- **Sub-word bound (kernel-checked; LST p. 26:15, type-2 case of Claim 16).** -/
theorem subword_bound {k d : ℕ} {w : Fin d → ℤ} (hw : OnAlphabet k w) (S : Finset (Fin d))
    (hS : S.Nonempty) (T : ℝ) (hT : (S.card : ℝ) ≤ T) (hk : 10 * T ^ 2 ≤ k) :
    (k : ℝ) / (10 * T) ≤ |((wsum w S : ℤ) : ℝ)| := by
  set a := (S.filter fun i => w i = ak k).card with ha
  set b := (S.filter fun i => ¬ w i = ak k).card with hb
  have hab : a + b = S.card := Finset.card_filter_add_card_filter_not _
  have hT1 : (1 : ℝ) ≤ T := le_trans (by exact_mod_cast hS.card_pos) hT
  have haT : (a : ℝ) ≤ T := le_trans (by exact_mod_cast (by omega : a ≤ S.card)) hT
  have hs : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 2 := by linarith
  rw [wsum_alphabet hw S]
  push_cast
  -- floor error
  have hfl1 : (ak k : ℝ) ≤ (k : ℝ) / Real.sqrt 2 := by unfold ak; exact Int.floor_le _
  have hfl2 : (k : ℝ) / Real.sqrt 2 - 1 < (ak k : ℝ) := by unfold ak; exact Int.sub_one_lt_floor _
  -- Claim 17
  have hne : ((a : ℤ), (b : ℤ)) ≠ (0, 0) := by
    intro h; simp only [Prod.mk.injEq, Nat.cast_eq_zero] at h
    have := hS.card_pos; omega
  have h17 := claim17 hne
  push_cast at h17
  have hxa : |(a : ℝ) / Real.sqrt 2| = (a : ℝ) / Real.sqrt 2 := abs_of_nonneg (by positivity)
  rw [hxa] at h17
  have hden : (4 * ((a : ℝ) / Real.sqrt 2) + 2) ≤ 5 * T := by
    have : (a : ℝ) / Real.sqrt 2 ≤ (a : ℝ) / (7 / 5) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    nlinarith
  have hdpos : 0 < 4 * ((a : ℝ) / Real.sqrt 2) + 2 := by positivity
  have h1 : 1 / (5 * T) ≤ |(a : ℝ) / Real.sqrt 2 - b| :=
    le_trans (one_div_le_one_div_of_le hdpos hden) h17
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- |a·αk − b·k| = k·|aα − b| ≥ k/(5T)
  have hmain : (k : ℝ) / (5 * T) ≤ |(a : ℝ) * ((k : ℝ) / Real.sqrt 2) - b * k| := by
    have : (a : ℝ) * ((k : ℝ) / Real.sqrt 2) - b * k = k * ((a : ℝ) / Real.sqrt 2 - b) := by ring
    rw [this, abs_mul, abs_of_nonneg hk0]
    calc (k : ℝ) / (5 * T) = k * (1 / (5 * T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hk0
  -- floor perturbation costs at most a ≤ T
  have hpert : |(a : ℝ) * ((k : ℝ) / Real.sqrt 2) - b * k| ≤ |(a : ℝ) * ak k - b * k| + T := by
    have hdiff : |(a : ℝ) * ((k : ℝ) / Real.sqrt 2) - (a : ℝ) * ak k| ≤ a := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      have : |(k : ℝ) / Real.sqrt 2 - ak k| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have := abs_sub_le ((a : ℝ) * ((k : ℝ) / Real.sqrt 2) - b * k) ((a : ℝ) * ak k - b * k) 0
    have e1 : |(a : ℝ) * ((k : ℝ) / Real.sqrt 2) - b * k - ((a : ℝ) * ak k - b * k)| =
        |(a : ℝ) * ((k : ℝ) / Real.sqrt 2) - (a : ℝ) * ak k| := by ring_nf
    simp only [sub_zero] at this
    linarith
  -- k/(5T) − T ≥ k/(10T) since k ≥ 10T²
  have hTpos : 0 < T := by linarith
  have hfin : (k : ℝ) / (10 * T) + T ≤ (k : ℝ) / (5 * T) := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end LST.Word
