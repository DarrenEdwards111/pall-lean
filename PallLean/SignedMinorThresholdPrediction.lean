import PallLean.SignedMinorPACPrediction

/-!
# Unit-vector scores for the support of the signed minor

Two unit vector embeddings of k-subsets in b+1 real dimensions realize the
support decisions by the sign of a rational score. At logarithmic order the
margin is inverse logarithmic, including on the same targets used in the
squared-error bound.
-/

namespace SignedMinorThresholdPrediction

open PallLean.SignedTranslatedSheetMinor SignedTseitinRankCriterion
open scoped RealInnerProductSpace Matrix

variable {b k : ℕ}

private noncomputable def feature (a : ℝ) (S : KSets b k) : EuclideanSpace ℝ (Option (Fin b)) :=
  WithLp.toLp 2 fun j => j.elim a (fun i => if i ∈ S.val then Real.sqrt 2 else 0)

private theorem inner_feature (a c : ℝ) (S T : KSets b k) :
    ⟪feature a S, feature c T⟫ = a*c + 2 * ((S.val ∩ T.val).card : ℝ) := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  have entry (i : Fin b) :
      ⟪feature a S (some i), feature c T (some i)⟫ =
        2 * (if i ∈ S.val ∩ T.val then (1 : ℝ) else 0) := by
    by_cases hs : i ∈ S.val <;> by_cases ht : i ∈ T.val <;>
      simp [feature, hs, ht]
  simp_rw [entry]
  rw [← Finset.mul_sum, Finset.sum_boole]
  have hf : Finset.univ.filter (fun i => i ∈ S.val ∩ T.val) = S.val ∩ T.val := by
    ext i
    simp
  rw [hf]
  simp [feature, mul_comm]

def denominator (k : ℕ) : ℝ := 4 * (k : ℝ) - 1

private theorem denominator_pos (hk : 0 < k) : 0 < denominator k := by
  have : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  unfold denominator
  linarith

/-- Row and column observers use opposite signs for the same bias coordinate. -/
noncomputable def embedding (row : Bool) (S : KSets b k) : EuclideanSpace ℝ (Option (Fin b)) :=
  (Real.sqrt (denominator k))⁻¹ •
    feature (if row then Real.sqrt (2 * (k : ℝ) - 1) else -Real.sqrt (2 * (k : ℝ) - 1)) S

private theorem bias_sq (hk : 0 < k) : Real.sqrt (2 * (k : ℝ) - 1) ^ 2 = 2 * (k : ℝ) - 1 := by
  have : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  exact Real.sq_sqrt (by linarith)

/-- The coefficient and bias scaling gives Euclidean norm one on both sides. -/
theorem embedding_norm (hk : 0 < k) (row : Bool) (S : KSets b k) : ‖embedding row S‖ = 1 := by
  have raw (a : ℝ) (ha : a ^ 2 = 2 * (k : ℝ) - 1) :
      ‖feature a S‖ = Real.sqrt (denominator k) := by
    calc
      _ = Real.sqrt ⟪feature a S, feature a S⟫ := by
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      _ = _ := by
        rw [inner_feature, Finset.inter_self, S.property]
        congr 1
        unfold denominator
        nlinarith
  have hr : Real.sqrt (denominator k) ≠ 0 := (Real.sqrt_pos.2 (denominator_pos hk)).ne'
  cases row <;> simp [embedding, norm_smul, raw, bias_sq hk, abs_of_nonneg (Real.sqrt_nonneg _), hr]

/-- The shared linear score before thresholding. -/
noncomputable def score (b k : ℕ) : Matrix (KSets b k) (KSets b k) ℝ :=
  fun S T => ⟪embedding true S, embedding false T⟫

/-- The scores are rational and determined by one integer intersection count. -/
theorem score_eq (hk : 0 < k) (S T : KSets b k) :
    score b k S T = (2 * ((S.val ∩ T.val).card : ℝ) - 2 * k + 1) / denominator k := by
  unfold score embedding
  rw [real_inner_smul_left, real_inner_smul_right, inner_feature]
  have hsq := Real.sq_sqrt (denominator_pos hk).le
  have hr := Real.sqrt_pos.2 (denominator_pos hk)
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [← mul_assoc, ← mul_inv, ← sq, hsq, inv_mul_eq_div]
  congr 1
  nlinarith [bias_sq hk]

/-- Linear scores factor through the b membership coordinates and one bias. -/
theorem score_rank (b k : ℕ) : (score b k).rank ≤ b + 1 := by
  let X : Matrix (KSets b k) (Option (Fin b)) ℝ := fun S j => embedding true S j
  let Y : Matrix (Option (Fin b)) (KSets b k) ℝ := fun j T => embedding false T j
  have factor : score b k = X * Y := by
    ext S T
    simp [score, Matrix.mul_apply, X, Y, PiLp.inner_apply, mul_comm]
  rw [factor]
  simpa using (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width

private theorem inter_lt {S T : KSets b k} (h : S ≠ T) : (S.val ∩ T.val).card < k := by
  by_contra! hcard
  have hs := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := S.val) (s₂ := T.val))
    (S.property.le.trans hcard)
  have ht := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := S.val) (s₂ := T.val))
    (T.property.le.trans hcard)
  exact h (Subtype.ext (hs.symm.trans ht))

/-- Every positive and negative decision is separated with inverse-order margin. -/
theorem score_margin (hk : 0 < k) (S T : KSets b k) :
    1 / denominator k ≤ (if S = T then 1 else -1) * score b k S T := by
  rw [score_eq hk]
  by_cases h : S = T
  · subst T
    simp [S.property]
  · rw [if_neg h, neg_one_mul, ← neg_div]
    apply (div_le_div_iff_of_pos_right (denominator_pos hk)).2
    have hreal : ((S.val ∩ T.val).card : ℝ) + 1 ≤ k := by exact_mod_cast inter_lt h
    linarith

/-- Interpret the sign of the score as a binary prediction. -/
noncomputable def threshold (b k : ℕ) : Matrix (KSets b k) (KSets b k) ℝ :=
  fun S T => if 0 < score b k S T then 1 else 0

private theorem score_pos_iff (hk : 0 < k) (S T : KSets b k) : 0 < score b k S T ↔ S = T := by
  have positive := lt_of_lt_of_le (div_pos zero_lt_one (denominator_pos hk)) (score_margin hk S T)
  by_cases h : S = T <;> simp_all [le_of_lt]

/-- Whole-row squared loss after the nonlinear threshold is zero. Its output
matrix realizes every normalized coordinate target exactly. -/
theorem threshold_eq_one (hk : 0 < k) : threshold b k = 1 := by
  ext S T
  simp [threshold, score_pos_iff hk, Matrix.one_apply]

/-- On the actual common signed minor, the polynomial-dimensional unit-vector
scores classify its nonzero coefficients with margin 1/(4k−1). Taking signs
then restores the full rank of the minor. -/
theorem common_minor_threshold (n : ℕ) (hn : 100 ≤ n) (heven : 2 ∣ n) :
    let b := n / 30
    let k := Nat.log 2 n
    (score b k).rank ≤ b + 1 ∧ (threshold b k).rank = (commonMinor n hn heven).rank ∧
      ∀ S T, 1 / denominator k ≤
        (if commonMinor n hn heven S T ≠ 0 then 1 else -1) * score b k S T := by
  dsimp only
  have hk : 0 < Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using (show 2 ≤ n by omega))
  refine ⟨score_rank _ _, ?_, ?_⟩
  · rw [threshold_eq_one hk, Matrix.rank_one, commonMinor_rank]
    simp [KSets]
  · intro S T
    have support : commonMinor n hn heven S T ≠ 0 ↔ S = T := by
      simpa only [Subtype.ext_iff] using
        projected_entry_ne_zero_iff _ _ (commonPacking_disjoint n hn heven)
          S.val T.val (S.property.trans T.property.symm)
    simpa only [support] using score_margin hk S T

end SignedMinorThresholdPrediction

#print axioms SignedMinorThresholdPrediction.embedding_norm
#print axioms SignedMinorThresholdPrediction.common_minor_threshold
