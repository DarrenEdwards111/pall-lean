/-
  Averaging over worlds and the time–space trade-off.
  This file records the arithmetic skeleton of the main theorem.
  The unrestricted P versus NP problem remains open.
-/
import LSTScratch.ObserverGrid.Weights

namespace LSTScratch.ObserverGrid

/-- `s = w + ⌊log₂ L⌋ + 3`. -/
def spaceParam (w L : ℕ) : ℕ := w + Nat.log 2 L + 3

lemma spaceParam_ge_three (w L : ℕ) : 3 ≤ spaceParam w L := by
  simp [spaceParam]

/-- `4 L ≤ 2^{⌊log₂ L⌋ + 3}` for `L ≥ 1`. -/
lemma four_mul_le_pow_log (L : ℕ) (_hL : 1 ≤ L) :
    4 * L ≤ 2 ^ (Nat.log 2 L + 3) := by
  have hlog : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hlt : 4 * L < 4 * 2 ^ (Nat.log 2 L + 1) :=
    Nat.mul_lt_mul_of_pos_left hlog (by decide)
  have heq : 4 * 2 ^ (Nat.log 2 L + 1) = 2 ^ (Nat.log 2 L + 3) := by
    simp [pow_add]
    ring
  have : 4 * L < 2 ^ (Nat.log 2 L + 3) := by rwa [heq] at hlt
  exact Nat.le_of_lt this

lemma four_K_le_pow_s (w L : ℕ) (hL : 1 ≤ L) :
    4 * (L * 2 ^ w) ≤ 2 ^ spaceParam w L := by
  have h' : 4 * L ≤ 2 ^ (Nat.log 2 L + 3) := four_mul_le_pow_log L hL
  have hmul : 4 * (L * 2 ^ w) = (4 * L) * 2 ^ w := by ring
  rw [hmul, spaceParam]
  have := Nat.mul_le_mul_right (2 ^ w) h'
  have hpow : 2 ^ (Nat.log 2 L + 3) * 2 ^ w = 2 ^ (w + Nat.log 2 L + 3) := by
    rw [← pow_add]
    ring_nf
  rwa [hpow] at this

lemma threshold_gap (t : ℕ) : 4 * (t + 1) ^ 2 = 4 * t ^ 2 + (8 * t + 4) := by
  ring

lemma six_s_sq (s : ℕ) (hs : 3 ≤ s) : 4 * s ^ 2 + 4 * s + 6 ≤ 6 * s ^ 2 := by
  nlinarith

lemma block_div_mono (m : ℕ) : m ^ 3 / 8 ≤ m ^ 3 / 4 :=
  Nat.div_le_div_left (by decide : 4 ≤ 8) (by decide)

/-- Large-space case: the depth bound `T ≥ 2 m^4` yields `96 s T > m^5` when `m < 4 s`. -/
lemma tradeoff_of_depth {m s T : ℕ} (hm : 6 ≤ m) (_hs : 1 ≤ s)
    (hdepth : 2 * m ^ 4 ≤ T) (hbig : m < 4 * s) :
    m ^ 5 < 96 * s * T := by
  have h1 : 96 * s * (2 * m ^ 4) ≤ 96 * s * T := Nat.mul_le_mul_left _ hdepth
  have h2 : 96 * s * (2 * m ^ 4) = 192 * s * m ^ 4 := by ring
  have hlt : m ^ 5 < 4 * s * m ^ 4 := by
    have hpow : m ^ 5 = m * m ^ 4 := by ring
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right hbig (pow_pos (by omega) _)
  have hle : 4 * s * m ^ 4 ≤ 192 * s * m ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 192))
  have : m ^ 5 < 192 * s * m ^ 4 := hlt.trans_le hle
  have hT : 192 * s * m ^ 4 ≤ 96 * s * T := by
    rw [← h2]; exact h1
  exact this.trans_le hT

lemma single_writer_s (w : ℕ) : spaceParam w 1 = w + 3 := by
  simp [spaceParam]

end LSTScratch.ObserverGrid
