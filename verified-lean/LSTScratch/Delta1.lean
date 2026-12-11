/-
  LST scratch — OPEN-2 begun: **Claim 16 for Δ = 1** (LST J. ACM 72(4) Art. 26, p. 26:14,
  base case of the induction: "If Δ = 1, then C = C₁ + … + C_t where each C_i is a product of
  linear forms. So for all i, relrk_w(C_i) = ∏_j 2^{-|w_j|/2} ≤ 2^{-kd/4}. By subadditivity,
  relrk_w(C) ≤ s·2^{-kd/4} ≤ s·2^{-kd/20}.").
  Box-local, not part of any repository. No `sorry`, no custom axioms.

  In our binary-gate model: a formula of product-depth 0 lives on a single block (so it is a
  linear form); a product chain of such pieces over block set S has
  `relrk ≤ ∏_{i∈S} 2^{-|w_i|/2}` (Claim 7 multiplicativity + imbalance on each block);
  a formula of product-depth ≤ 1 has `relrk ≤ size · ∏_{i∈S} 2^{-|w_i|/2}`.
-/
import LSTScratch.IMM

open MvPolynomial

namespace LST.Word

open LST.Blocks

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℤ}

/-- `B(S) = √(2^{-Σ_{i∈S}|w_i|}) = ∏_{i∈S} 2^{-|w_i|/2}` (no cancellation between signs). -/
noncomputable def absBound (w : ι → ℤ) (S : Finset ι) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) ^ (∑ i ∈ S, (w i).natAbs))

lemma absBound_union {S T : Finset ι} (hST : Disjoint S T) :
    absBound w (S ∪ T) = absBound w S * absBound w T := by
  unfold absBound
  rw [Finset.sum_union hST, pow_add, Real.sqrt_mul (by positivity)]

lemma absBound_nonneg (S : Finset ι) : 0 ≤ absBound w S := Real.sqrt_nonneg _

/-- Every formula lives on a nonempty block set. -/
lemma SMF.nonempty : {S : Finset ι} → SMF (F := F) w S → S.Nonempty
  | _, .leaf i _ _ => Finset.singleton_nonempty i
  | _, .add C _ => C.nonempty
  | _, .mul _ C _ => C.nonempty.mono Finset.subset_union_left

/-- A formula of product-depth `0` lives on a single block. -/
lemma SMF.singleton_of_pd_zero : {S : Finset ι} → (C : SMF (F := F) w S) → C.pd2.1 = 0 →
    ∃ i, S = {i}
  | _, .leaf i _ _, _ => ⟨i, rfl⟩
  | _, .add C D, h => by
      simp only [SMF.pd2] at h
      exact C.singleton_of_pd_zero (by omega)
  | _, .mul _ C D, h => by simp [SMF.pd2] at h

/-- Imbalance on a single block, in `absBound` form. -/
lemma relRank_singleton_le (i : ι) (f : MvPolynomial (Var (WX w)) F) :
    relRank (wpos w) {i} f ≤ absBound w {i} := by
  have := relRank_le w {i} f
  simpa [absBound, wsum] using this

/-- (A) Product chains of depth-0 pieces: if `pdInChain C = 0` then `relrk ≤ B(S)`. -/
theorem SMF.relRank_le_absBound_chain : {S : Finset ι} → (C : SMF (F := F) w S) →
    C.pd2.2 = 0 → relRank (wpos w) S C.eval ≤ absBound w S
  | _, .leaf i p _, _ => relRank_singleton_le i p
  | _, .add C D, h => by
      have h0 : (SMF.add C D).pd2.1 = 0 := by simpa [SMF.pd2] using h
      obtain ⟨i, hi⟩ := (SMF.add C D).singleton_of_pd_zero h0
      subst hi
      exact relRank_singleton_le i _
  | _, .mul hST C D, h => by
      simp only [SMF.pd2] at h
      have hC : C.pd2.2 = 0 := by omega
      have hD : D.pd2.2 = 0 := by omega
      simp only [SMF.eval]
      rw [absBound_union hST]
      exact (relRank_mul_le w hST C.eval_isSML D.eval_isSML).trans
        (mul_le_mul (C.relRank_le_absBound_chain hC) (D.relRank_le_absBound_chain hD)
          (relRank_nonneg w _ _) (absBound_nonneg _))

lemma SMF.size_pos : {S : Finset ι} → (C : SMF (F := F) w S) → 1 ≤ C.size
  | _, .leaf _ _ _ => le_rfl
  | _, .add _ _ => by simp [SMF.size]
  | _, .mul _ _ _ => by simp [SMF.size]

/-- (B) **Product-depth ≤ 1:** `relrk_w(C) ≤ size(C) · ∏_{i∈S} 2^{-|w_i|/2}`
(LST p. 26:14, Δ = 1 case, before plugging in the alphabet). -/
theorem SMF.relRank_le_pd_one : {S : Finset ι} → (C : SMF (F := F) w S) →
    C.prodDepth ≤ 1 → relRank (wpos w) S C.eval ≤ C.size * absBound w S
  | _, .leaf i p _, _ => by
      simp only [SMF.size, Nat.cast_one, one_mul, SMF.eval]
      exact relRank_singleton_le i p
  | _, .add C D, h => by
      simp only [SMF.prodDepth, SMF.pd2] at h
      have hC : C.prodDepth ≤ 1 := by unfold SMF.prodDepth; omega
      have hD : D.prodDepth ≤ 1 := by unfold SMF.prodDepth; omega
      simp only [SMF.eval, SMF.size]
      push_cast
      calc relRank (wpos w) _ (C.eval + D.eval)
          ≤ relRank (wpos w) _ C.eval + relRank (wpos w) _ D.eval := relRank_add_le _ _ _ _
        _ ≤ C.size * absBound w _ + D.size * absBound w _ :=
            add_le_add (C.relRank_le_pd_one hC) (D.relRank_le_pd_one hD)
        _ ≤ ((C.size : ℝ) + D.size + 1) * absBound w _ := by
            have := absBound_nonneg (w := w) ‹Finset ι›
            nlinarith
  | _, .mul hST C D, h => by
      have h2 : (SMF.mul hST C D).pd2.2 = 0 := by
        simp only [SMF.prodDepth, SMF.pd2] at h ⊢; omega
      have hA := (SMF.mul hST C D).relRank_le_absBound_chain h2
      have hs : (1 : ℝ) ≤ (SMF.mul hST C D).size := by exact_mod_cast (SMF.mul hST C D).size_pos
      calc relRank (wpos w) _ (SMF.mul hST C D).eval ≤ absBound w _ := hA
        _ = 1 * absBound w _ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (absBound_nonneg _)

/-! ### Plugging in LST's alphabet -/

lemma two_ak_ge {k : ℕ} (hk : 5 ≤ k) : (k : ℤ) ≤ 2 * ak k := by
  have hs : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 2 := by linarith
  have hfl : (k : ℝ) / Real.sqrt 2 - 1 < (ak k : ℝ) := by
    unfold ak; exact Int.sub_one_lt_floor _
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  -- k/√2 ≥ 2k/3
  have h1 : 2 * (k : ℝ) / 3 ≤ (k : ℝ) / Real.sqrt 2 := by
    rw [le_div_iff₀ hpos]; nlinarith
  have : (k : ℝ) < 2 * (ak k : ℝ) + 1 := by nlinarith
  have : (k : ℤ) < 2 * ak k + 1 := by exact_mod_cast this
  omega

/-- **LST Claim 16, case Δ = 1 (kernel-checked).** For `k ≥ 10d`, every word over
`{⌊k/√2⌋, −k}` and every set-multilinear formula of product-depth `≤ 1`:
`relrk_w(C) ≤ size(C) · 2^{-k·d/20}` (the paper's bound with `d^{1/(2^1-1)} = d`). -/
theorem claim16_delta_one {k d : ℕ} (hk : 10 * d ≤ k) : Claim16 F k d 1 := by
  intro w hw C hC
  have hd : 0 < d := by
    rcases C.nonempty with ⟨i, _⟩
    exact Fin.pos i
  have hk5 : 5 ≤ k := by omega
  refine (C.relRank_le_pd_one hC).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  -- absBound ≤ 2^{-kd/20}
  have hN : d * k ≤ 2 * ∑ i : Fin d, (w i).natAbs := by
    rw [Finset.mul_sum]
    have : ∀ i : Fin d, k ≤ 2 * (w i).natAbs := by
      intro i
      rcases hw i with h | h
      · have := two_ak_ge hk5
        have hpos : 0 ≤ ak k := by omega
        rw [h]; omega
      · rw [h]; omega
    calc d * k = ∑ _i : Fin d, k := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  unfold absBound
  rw [Real.sqrt_eq_rpow, one_div, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hN' : ((d : ℝ) * k) ≤ 2 * ((∑ i : Fin d, (w i).natAbs : ℕ) : ℝ) := by exact_mod_cast hN
  have hpow : (d : ℝ) ^ ((1 : ℝ) / (2 ^ 1 - 1)) = d := by norm_num
  rw [hpow]
  have : (0 : ℝ) ≤ (d : ℝ) * k := by positivity
  nlinarith

end LST.Word
