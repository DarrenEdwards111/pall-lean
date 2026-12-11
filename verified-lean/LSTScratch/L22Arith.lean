/-
  LST Lemma 22, part 1: natural-number arithmetic for the FIFO bit-queue of LST's ABP
  (J. ACM 72(4) Art. 26, pp. 26:20–21). A bit string of length `L` is stored as a number `< 2^L`,
  most significant bit = oldest bit. "The shorter string is a prefix of the longer" becomes
  `V_long / 2^e = V_short` (`e` = length difference) and the unmatched suffix `τ` is
  `V_long % 2^e`. The three edge cases of LST's ABP (p. 26:21: extend `τ = ρρ'`, consume
  `ρ = ττ'`, sign change `x_{ρτ}`) are `ext_*`, `cons_*`, `flip_*`.
  Box-local. No `sorry`, no custom axioms.
-/
import LSTScratch.Transport

namespace LST.L22

/-- Division/remainder uniqueness. -/
lemma split_iff {u V x m : ℕ} (hm : 0 < m) (hx : x < m) :
    u = V * m + x ↔ u / m = V ∧ u % m = x := by
  constructor
  · rintro rfl
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2]; exact (Nat.div_add_mod' u m).symm

/-- Extend (same side): the prefix test is unchanged. -/
lemma ext_div (Vl x e a : ℕ) (hx : x < 2 ^ a) : (Vl * 2 ^ a + x) / 2 ^ (e + a) = Vl / 2 ^ e := by
  rw [pow_add, mul_comm (2 ^ e), ← Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]

/-- Extend: the new unmatched suffix is `τ·x` (`τ' = ρρ'`). -/
lemma ext_mod (Vl x e a : ℕ) (hx : x < 2 ^ a) :
    (Vl * 2 ^ a + x) % 2 ^ (e + a) = Vl % 2 ^ e * 2 ^ a + x := by
  have he : 0 < 2 ^ e := by positivity
  have hr := Nat.mod_lt Vl he
  have hb : Vl % 2 ^ e * 2 ^ a + x < 2 ^ (e + a) := by
    have : (Vl % 2 ^ e + 1) * 2 ^ a ≤ 2 ^ e * 2 ^ a := Nat.mul_le_mul_right _ hr
    rw [pow_add]; nlinarith
  have heq : Vl * 2 ^ a + x = Vl / 2 ^ e * 2 ^ (e + a) + (Vl % 2 ^ e * 2 ^ a + x) := by
    conv_lhs => rw [← Nat.div_add_mod' Vl (2 ^ e)]
    rw [pow_add]; ring
  exact ((split_iff (by positivity) hb).mp heq).2

/-- Consume (opposite side, `a ≤ e`, `e = f + a`): the new block must equal the first `a`
bits of `τ`. -/
lemma cons_iff (Vl Vs x f a : ℕ) (hx : x < 2 ^ a) :
    Vl / 2 ^ f = Vs * 2 ^ a + x ↔ Vl / 2 ^ (f + a) = Vs ∧ x = Vl % 2 ^ (f + a) / 2 ^ f := by
  rw [split_iff (by positivity) hx, Nat.div_div_eq_div_mul, ← pow_add, pow_add,
    Nat.mod_mul_right_div_self, ← pow_add, eq_comm (a := x)]

lemma cons_mod (Vl f a : ℕ) : Vl % 2 ^ f = Vl % 2 ^ (f + a) % 2 ^ f :=
  (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right f a))).symm

/-- Sign change (`e < a`, `a = e + g`): the first `e` bits of the new block must equal `τ`. -/
lemma flip_iff (Vl Vs x e g : ℕ) (hx : x < 2 ^ (e + g)) :
    (Vs * 2 ^ (e + g) + x) / 2 ^ g = Vl ↔ Vl / 2 ^ e = Vs ∧ Vl % 2 ^ e = x / 2 ^ g := by
  have h1 : (Vs * 2 ^ (e + g) + x) / 2 ^ g = Vs * 2 ^ e + x / 2 ^ g := by
    rw [pow_add, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.add_comm]
  have hq : x / 2 ^ g < 2 ^ e := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hx
  rw [h1, eq_comm, split_iff (by positivity) hq]

lemma flip_mod (Vs x e g : ℕ) : (Vs * 2 ^ (e + g) + x) % 2 ^ g = x % 2 ^ g := by
  rw [pow_add, ← mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]

end LST.L22
