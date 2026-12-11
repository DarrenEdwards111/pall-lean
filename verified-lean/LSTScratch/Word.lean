/-
  LST scratch — words and the imbalance bound (Milestone 1, last item).
  Box-local, not part of any repository. No `sorry`, no custom axioms.

  LST set-up (§3): a *word* `w ∈ ℤ^d`; block `i` has `2^{|w_i|}` variables; blocks with
  `w_i > 0` are "positive" (index rows of `M_w`), the others index columns. For a block set
  `S`, `w_S := Σ_{i∈S} w_i`. LST's basic bound is
        relrk_w(f) ≤ 2^{-|w_S|/2}        for every f set-multilinear on S,
  which follows from `rank ≤ min(#rows, #cols)` because `#rows = 2^{P}`, `#cols = 2^{N}`
  with `P − N = w_S`.  We prove the exact squared form `relrk² ≤ 2^{-|w_S|}`, its square-root
  form, and the integer form `rk² · 2^{|w_S|} ≤ #rows · #cols`.
-/
import LSTScratch.Blocks

open MvPolynomial

namespace LST.Word

open LST.Blocks

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)

/-- Block `i` of the word has `2^{|w_i|}` variables (LST: `|X_i| = 2^{|w_i|}`). -/
abbrev WX (i : ι) := Fin (2 ^ (w i).natAbs)

instance instNonemptyWX (i : ι) : Nonempty (WX w i) := ⟨⟨0, Nat.two_pow_pos _⟩⟩

/-- Positive blocks: `w_i > 0`. -/
abbrev wpos (i : ι) : Prop := 0 < w i

/-- `w_S = Σ_{i∈S} w_i`. -/
def wsum (S : Finset ι) : ℤ := ∑ i ∈ S, w i

/-- `P_S = Σ_{i ∈ S, w_i > 0} |w_i|` (log₂ of the number of rows). -/
def Ppos (S : Finset ι) : ℕ := ∑ i ∈ S.filter (wpos w), (w i).natAbs
/-- `N_S = Σ_{i ∈ S, w_i ≤ 0} |w_i|` (log₂ of the number of columns). -/
def Nneg (S : Finset ι) : ℕ := ∑ i ∈ S.filter (fun i => ¬ wpos w i), (w i).natAbs

/-- `w_S = P_S − N_S`. -/
lemma wsum_eq (S : Finset ι) : wsum w S = (Ppos w S : ℤ) - (Nneg w S : ℤ) := by
  unfold wsum Ppos Nneg
  rw [← Finset.sum_filter_add_sum_filter_not S (wpos w), Nat.cast_sum, Nat.cast_sum]
  have h1 : ∑ i ∈ S.filter (wpos w), ((w i).natAbs : ℤ) = ∑ i ∈ S.filter (wpos w), w i :=
    Finset.sum_congr rfl fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      exact Int.natAbs_of_nonneg (le_of_lt this)
  have h2 : ∑ i ∈ S.filter (fun i => ¬ wpos w i), ((w i).natAbs : ℤ) =
      - ∑ i ∈ S.filter (fun i => ¬ wpos w i), w i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      simp only [wpos, not_lt] at this
      rw [Int.ofNat_natAbs_of_nonpos this]
  rw [h1, h2]; ring

/-- `#rows = 2^{P_S}`. -/
lemma card_rows (S : Finset ι) :
    Fintype.card (Rows (X := WX w) (wpos w) S) = 2 ^ Ppos w S := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (S.filter (wpos w)) (fun i => 2 ^ (w i).natAbs),
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- `#cols = 2^{N_S}`. -/
lemma card_cols (S : Finset ι) :
    Fintype.card (Cols (X := WX w) (wpos w) S) = 2 ^ Nneg w S := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (S.filter fun i => ¬ wpos w i) (fun i => 2 ^ (w i).natAbs),
    Finset.prod_pow_eq_pow_sum]
  rfl

/-- **Imbalance bound, integer form:** `rk(f)² · 2^{|w_S|} ≤ #rows · #cols`. -/
theorem rk_sq_mul_le (S : Finset ι) (f : MvPolynomial (Var (WX w)) F) :
    rk (wpos w) S f ^ 2 * 2 ^ (wsum w S).natAbs ≤
      Fintype.card (Rows (X := WX w) (wpos w) S) * Fintype.card (Cols (X := WX w) (wpos w) S) := by
  have hR : rk (wpos w) S f ≤ 2 ^ Ppos w S := by
    rw [← card_rows]; exact Matrix.rank_le_card_height _
  have hC : rk (wpos w) S f ≤ 2 ^ Nneg w S := by
    rw [← card_cols]; exact Matrix.rank_le_card_width _
  rw [card_rows, card_cols, wsum_eq]
  rcases le_total (Ppos w S) (Nneg w S) with h | h
  · have hk : ((Ppos w S : ℤ) - (Nneg w S : ℤ)).natAbs = Nneg w S - Ppos w S := by omega
    rw [hk]
    calc rk (wpos w) S f ^ 2 * 2 ^ (Nneg w S - Ppos w S)
        ≤ (2 ^ Ppos w S) ^ 2 * 2 ^ (Nneg w S - Ppos w S) := by gcongr
      _ = 2 ^ Ppos w S * 2 ^ Nneg w S := by
        rw [sq, mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  · have hk : ((Ppos w S : ℤ) - (Nneg w S : ℤ)).natAbs = Ppos w S - Nneg w S := by omega
    rw [hk]
    calc rk (wpos w) S f ^ 2 * 2 ^ (Ppos w S - Nneg w S)
        ≤ (2 ^ Nneg w S) ^ 2 * 2 ^ (Ppos w S - Nneg w S) := by gcongr
      _ = 2 ^ Ppos w S * 2 ^ Nneg w S := by
        rw [sq, mul_assoc, ← pow_add, Nat.add_sub_cancel' h, mul_comm]

/-- **LST imbalance bound, squared form:** `relrk_w(f)² ≤ 2^{-|w_S|}`. -/
theorem relRank_sq_le (S : Finset ι) (f : MvPolynomial (Var (WX w)) F) :
    relRank (wpos w) S f ^ 2 ≤ (1 / 2 : ℝ) ^ (wsum w S).natAbs := by
  have key := rk_sq_mul_le w S f
  set R := Fintype.card (Rows (X := WX w) (wpos w) S)
  set C := Fintype.card (Cols (X := WX w) (wpos w) S)
  set k := (wsum w S).natAbs
  have hRC : (0 : ℝ) < (R : ℝ) * (C : ℝ) := by
    have : 0 < R * C := Nat.mul_pos Fintype.card_pos Fintype.card_pos
    exact_mod_cast this
  unfold relRank
  rw [div_pow, Real.sq_sqrt hRC.le, div_le_iff₀ hRC]
  have key' : ((rk (wpos w) S f : ℝ) ^ 2) * (2 : ℝ) ^ k ≤ (R : ℝ) * (C : ℝ) := by
    exact_mod_cast key
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc (rk (wpos w) S f : ℝ) ^ 2 = ((rk (wpos w) S f : ℝ) ^ 2 * 2 ^ k) * (1 / 2) ^ k := by
        rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ ((R : ℝ) * (C : ℝ)) * (1 / 2) ^ k := by gcongr
    _ = (1 / 2) ^ k * ((R : ℝ) * (C : ℝ)) := mul_comm _ _

/-- **LST imbalance bound** `relrk_w(f) ≤ 2^{-|w_S|/2}`, written as `≤ √(2^{-|w_S|})`. -/
theorem relRank_le (S : Finset ι) (f : MvPolynomial (Var (WX w)) F) :
    relRank (wpos w) S f ≤ Real.sqrt ((1 / 2 : ℝ) ^ (wsum w S).natAbs) := by
  have h0 : 0 ≤ relRank (wpos w) S f := by
    unfold relRank; positivity
  exact Real.le_sqrt_of_sq_le (relRank_sq_le w S f)

/-- Same bound with an explicit real power: `relrk_w(f) ≤ 2^{-|w_S|/2}`. -/
theorem relRank_le_rpow (S : Finset ι) (f : MvPolynomial (Var (WX w)) F) :
    relRank (wpos w) S f ≤ (2 : ℝ) ^ (-((wsum w S).natAbs : ℝ) / 2) := by
  refine (relRank_le w S f).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  ring_nf

end LST.Word
