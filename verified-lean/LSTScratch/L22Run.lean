/-
  LST Lemma 22, part 2: the bit-queue automaton of LST's ABP (J. ACM 72(4) Art. 26,
  pp. 26:20–21) and its invariant. Box-local. No `sorry`, no custom axioms.

  For a selection `σ` (one variable per block), `VP t` / `VN t` is the bit string `σ(m⁺)` /
  `σ(m⁻)` of the first `t` blocks read as a number (lengths `LP t`, `LN t`). LST's vertex
  `v_τ` on layer `t` is reached iff the shorter string is a prefix of the longer one (`gC`),
  and `τ` is the unmatched suffix (`gR`). `runN` runs LST's transition rules; `runN_spec`
  says it computes exactly that (LST: "the polynomial P_{v_τ} computed from the source node to
  v_τ is the sum over all monomials m … such that σ(m⁺) = σ(m⁻)τ (resp. σ(m⁻)τ = σ(m⁺))").
-/
import LSTScratch.L22Arith

namespace LST.L22

open LST.Word

/-! ### Generic side-symmetric form -/

/-- Prefix compatibility of strings `V1` (length `L1`) and `V2` (length `L2`). -/
def gC (V1 V2 L1 L2 : ℕ) : Prop := V1 / 2 ^ (L1 - L2) = V2 / 2 ^ (L2 - L1)

instance (V1 V2 L1 L2 : ℕ) : Decidable (gC V1 V2 L1 L2) := by unfold gC; infer_instance

/-- The unmatched suffix (only one of the two summands is nonzero). -/
def gR (V1 V2 L1 L2 : ℕ) : ℕ := V1 % 2 ^ (L1 - L2) + V2 % 2 ^ (L2 - L1)

lemma gC_comm (V1 V2 L1 L2 : ℕ) : gC V1 V2 L1 L2 ↔ gC V2 V1 L2 L1 := by
  unfold gC; exact eq_comm

lemma gR_comm (V1 V2 L1 L2 : ℕ) : gR V1 V2 L1 L2 = gR V2 V1 L2 L1 := by
  unfold gR; ring

lemma gR_lt (V1 V2 L1 L2 : ℕ) : gR V1 V2 L1 L2 < 2 ^ ((L1 - L2) + (L2 - L1)) := by
  unfold gR
  rcases le_total L2 L1 with h | h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, Nat.mod_one, add_zero, add_zero]
    exact Nat.mod_lt _ (by positivity)
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, Nat.mod_one, zero_add, zero_add]
    exact Nat.mod_lt _ (by positivity)

/-- LST's edge rule (p. 26:21) when block `t` (size `2^a`) extends side 1:
same side (or empty queue) → append; opposite side, `a ≤ e` → the block must equal the first
`a` queued bits; opposite side, `a > e` → the block's first `e` bits must equal the queue. -/
def gStep (L1 L2 a q x : ℕ) : Option ℕ :=
  if L2 ≤ L1 then some (q * 2 ^ a + x)
  else if a ≤ L2 - L1 then
    (if x = q / 2 ^ (L2 - L1 - a) then some (q % 2 ^ (L2 - L1 - a)) else none)
  else (if x / 2 ^ (a - (L2 - L1)) = q then some (x % 2 ^ (a - (L2 - L1))) else none)

/-- **Correctness of one layer.** -/
theorem gStep_spec (V1 V2 L1 L2 a x : ℕ) (hx : x < 2 ^ a) :
    (if gC V1 V2 L1 L2 then some (gR V1 V2 L1 L2) else none).bind (fun q => gStep L1 L2 a q x) =
      if gC (V1 * 2 ^ a + x) V2 (L1 + a) L2 then some (gR (V1 * 2 ^ a + x) V2 (L1 + a) L2)
      else none := by
  by_cases hL : L2 ≤ L1
  · have h0 : L2 - L1 = 0 := Nat.sub_eq_zero_of_le hL
    have h0' : L2 - (L1 + a) = 0 := by omega
    have h1 : L1 + a - L2 = (L1 - L2) + a := by omega
    have hC : gC (V1 * 2 ^ a + x) V2 (L1 + a) L2 ↔ gC V1 V2 L1 L2 := by
      unfold gC; rw [h0, h0', h1, ext_div _ _ _ _ hx]
    have hR : gR (V1 * 2 ^ a + x) V2 (L1 + a) L2 = gR V1 V2 L1 L2 * 2 ^ a + x := by
      unfold gR; rw [h0, h0', h1, ext_mod _ _ _ _ hx]; simp [Nat.mod_one]
    by_cases hc : gC V1 V2 L1 L2
    · rw [if_pos hc, if_pos (hC.mpr hc), Option.bind_some, hR]; unfold gStep; rw [if_pos hL]
    · rw [if_neg hc, if_neg (fun h => hc (hC.mp h))]; rfl
  · push_neg at hL
    set e := L2 - L1 with he
    have hold : gC V1 V2 L1 L2 ↔ V1 = V2 / 2 ^ e := by
      unfold gC; rw [Nat.sub_eq_zero_of_le hL.le, pow_zero, Nat.div_one]
    have hRold : gR V1 V2 L1 L2 = V2 % 2 ^ e := by
      unfold gR; rw [Nat.sub_eq_zero_of_le hL.le, pow_zero, Nat.mod_one, zero_add]
    by_cases ha : a ≤ e
    · set f := e - a with hf
      have hfa : f + a = e := by omega
      have h0 : L1 + a - L2 = 0 := by omega
      have h1 : L2 - (L1 + a) = f := by omega
      have hC : gC (V1 * 2 ^ a + x) V2 (L1 + a) L2 ↔ V2 / 2 ^ e = V1 ∧ x = V2 % 2 ^ e / 2 ^ f := by
        unfold gC; rw [h0, h1, pow_zero, Nat.div_one, eq_comm, cons_iff _ _ _ _ _ hx, hfa]
      have hR : gR (V1 * 2 ^ a + x) V2 (L1 + a) L2 = V2 % 2 ^ e % 2 ^ f := by
        unfold gR; rw [h0, h1, pow_zero, Nat.mod_one, zero_add, ← hfa, ← cons_mod]
      have hstep : ∀ q, gStep L1 L2 a q x =
          if x = q / 2 ^ f then some (q % 2 ^ f) else none := by
        intro q; unfold gStep; rw [if_neg (by omega), if_pos ha]
      by_cases hc : gC V1 V2 L1 L2
      · have hc' := hold.mp hc
        rw [if_pos hc, Option.bind_some, hstep, hRold]
        by_cases hx2 : x = V2 % 2 ^ e / 2 ^ f
        · rw [if_pos hx2, if_pos (hC.mpr ⟨hc'.symm, hx2⟩), hR]
        · rw [if_neg hx2, if_neg (fun h => hx2 (hC.mp h).2)]
      · rw [if_neg hc, if_neg (fun h => hc (hold.mpr (hC.mp h).1.symm))]; rfl
    · push_neg at ha
      set g := a - e with hg
      have heg : e + g = a := by omega
      have h0 : L1 + a - L2 = g := by omega
      have h1 : L2 - (L1 + a) = 0 := by omega
      have hx' : x < 2 ^ (e + g) := by rw [heg]; exact hx
      have hC : gC (V1 * 2 ^ a + x) V2 (L1 + a) L2 ↔ V2 / 2 ^ e = V1 ∧ V2 % 2 ^ e = x / 2 ^ g := by
        unfold gC; rw [h0, h1, pow_zero, Nat.div_one, ← heg, flip_iff _ _ _ _ _ hx']
      have hR : gR (V1 * 2 ^ a + x) V2 (L1 + a) L2 = x % 2 ^ g := by
        unfold gR; rw [h0, h1, pow_zero, Nat.mod_one, add_zero, ← heg, flip_mod]
      have hstep : ∀ q, gStep L1 L2 a q x =
          if x / 2 ^ g = q then some (x % 2 ^ g) else none := by
        intro q; unfold gStep; rw [if_neg (by omega), if_neg (by omega)]
      by_cases hc : gC V1 V2 L1 L2
      · have hc' := hold.mp hc
        rw [if_pos hc, Option.bind_some, hstep, hRold]
        by_cases hx2 : x / 2 ^ g = V2 % 2 ^ e
        · rw [if_pos hx2, if_pos (hC.mpr ⟨hc'.symm, hx2.symm⟩), hR]
        · rw [if_neg hx2, if_neg (fun h => hx2 (hC.mp h).2.symm)]
      · rw [if_neg hc, if_neg (fun h => hc (hold.mpr (hC.mp h).1.symm))]; rfl

/-! ### The word-level automaton -/

variable {d : ℕ} (w : Fin d → ℤ)

/-- Letter `t` (0 past the end). -/
def wt (t : ℕ) : ℤ := if h : t < d then w ⟨t, h⟩ else 0
/-- `|w_t|`. -/
def aa (t : ℕ) : ℕ := (wt w t).natAbs

/-- Length of `σ(m⁺)` after `t` blocks. -/
def LP : ℕ → ℕ
  | 0 => 0
  | t + 1 => LP t + if 0 < wt w t then aa w t else 0
/-- Length of `σ(m⁻)` after `t` blocks. -/
def LN : ℕ → ℕ
  | 0 => 0
  | t + 1 => LN t + if wt w t < 0 then aa w t else 0

variable {w}

/-- The chosen variable of block `t`, as a number `< 2^{|w_t|}`. -/
def xt (σ : ∀ i, WX w i) (t : ℕ) : ℕ := if h : t < d then (σ ⟨t, h⟩ : ℕ) else 0

lemma xt_lt (σ : ∀ i, WX w i) (t : ℕ) : xt σ t < 2 ^ aa w t := by
  unfold xt aa wt
  split_ifs with h
  · exact (σ ⟨t, h⟩).isLt
  · simp

/-- `σ(m⁺)` of the first `t` blocks as a number. -/
def VP (σ : ∀ i, WX w i) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if 0 < wt w t then VP σ t * 2 ^ aa w t + xt σ t else VP σ t
/-- `σ(m⁻)` of the first `t` blocks as a number. -/
def VN (σ : ∀ i, WX w i) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if wt w t < 0 then VN σ t * 2 ^ aa w t + xt σ t else VN σ t

variable (w)

/-- LST's transition at layer `t` (depends only on the word). -/
def stepN (t q x : ℕ) : Option ℕ :=
  if 0 < wt w t then gStep (LP w t) (LN w t) (aa w t) q x
  else if wt w t < 0 then gStep (LN w t) (LP w t) (aa w t) q x
  else some q

variable {w}

/-- Running the automaton on a selection. -/
def runN (σ : ∀ i, WX w i) : ℕ → Option ℕ
  | 0 => some 0
  | t + 1 => (runN σ t).bind fun q => stepN w t q (xt σ t)

/-- **Invariant (LST p. 26:20–21).** -/
theorem runN_spec (σ : ∀ i, WX w i) (t : ℕ) :
    runN σ t = if gC (VP σ t) (VN σ t) (LP w t) (LN w t)
      then some (gR (VP σ t) (VN σ t) (LP w t) (LN w t)) else none := by
  induction t with
  | zero => simp [runN, VP, VN, LP, LN, gC, gR]
  | succ t ih =>
    have hx := xt_lt σ t
    simp only [runN, ih]
    by_cases hp : 0 < wt w t
    · have hn : ¬ wt w t < 0 := by omega
      simp only [VP, VN, LP, LN, if_pos hp, if_neg hn, add_zero]
      have : (fun q => stepN w t q (xt σ t)) = fun q => gStep (LP w t) (LN w t) (aa w t) q (xt σ t) := by
        funext q; unfold stepN; rw [if_pos hp]
      rw [this, gStep_spec _ _ _ _ _ _ hx]
    · by_cases hn : wt w t < 0
      · simp only [VP, VN, LP, LN, if_pos hn, if_neg hp, add_zero]
        have : (fun q => stepN w t q (xt σ t)) = fun q => gStep (LN w t) (LP w t) (aa w t) q (xt σ t) := by
          funext q; unfold stepN; rw [if_neg hp, if_pos hn]
        rw [this]
        have e1 := gC_comm (VP σ t) (VN σ t) (LP w t) (LN w t)
        have e2 := gR_comm (VP σ t) (VN σ t) (LP w t) (LN w t)
        have e3 := gC_comm (VP σ t) (VN σ t * 2 ^ aa w t + xt σ t) (LP w t) (LN w t + aa w t)
        have e4 := gR_comm (VP σ t) (VN σ t * 2 ^ aa w t + xt σ t) (LP w t) (LN w t + aa w t)
        simp only [e1, e2, e3, e4]
        exact gStep_spec _ _ _ _ _ _ hx
      · have h0 : wt w t = 0 := by omega
        have ha : aa w t = 0 := by simp [aa, h0]
        have hx0 : xt σ t = 0 := by rw [ha] at hx; omega
        simp only [VP, VN, LP, LN, if_neg hp, if_neg hn, add_zero]
        have : (fun q => stepN w t q (xt σ t)) = fun q => some q := by
          funext q; unfold stepN; rw [if_neg hp, if_neg hn]
        rw [this]
        split_ifs <;> rfl

end LST.L22
